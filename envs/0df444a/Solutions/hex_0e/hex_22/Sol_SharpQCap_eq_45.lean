-- Prove2me | solution 1 for SharpQCap.eq_45
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:33:20.080487+00:00
-- url     : https://prove2.me/submissions/526c490e-4b7a-4436-aef5-d3be2ee51485

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_91.hex_87.Def_SharpQCap_AntidegradableWeight

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix
open scoped Kronecker ComplexOrder

namespace SharpQCap
namespace E45

open WildeQIT

section Generic

variable {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]

lemma apply_entry (N : QChannel A' B) (X : Matrix A' A' ℂ) (b b' : B) :
    N.apply X b b' = ∑ i, ∑ a, ∑ a', N.K i b a * X a a' * star (N.K i b' a') := by
  simp only [QChannel.apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]

lemma choi_entry (N : QChannel A' B) (a a' : A') (b b' : B) :
    choi N (a, b) (a', b') = ∑ i, N.K i b a * star (N.K i b' a') := by
  simp only [choi, Matrix.of_apply, apply_entry]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single a']
    · simp [Matrix.single_apply]
    · intro c _ hc
      simp [Matrix.single_apply, Ne.symm hc]
    · simp
  · intro c _ hc
    apply Finset.sum_eq_zero
    intro c' _
    simp [Matrix.single_apply, Ne.symm hc]
  · simp

/-- a channel is determined by its Choi matrix -/
lemma apply_eq_choi (N : QChannel A' B) (X : Matrix A' A' ℂ) :
    N.apply X = Matrix.of (fun b b' => ∑ a, ∑ a', X a a' * choi N (a, b) (a', b')) := by
  ext b b'
  rw [apply_entry, Matrix.of_apply]
  simp only [choi_entry, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

lemma choi_ptrace (N : QChannel A' B) (a a' : A') :
    ∑ b, choi N (a, b) (a', b) = if a' = a then 1 else 0 := by
  simp only [choi_entry]
  rw [Finset.sum_comm]
  have h := congrFun (congrFun N.complete a') a
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

lemma trace_apply (N : QChannel A' B) (X : Matrix A' A' ℂ) : (N.apply X).trace = X.trace := by
  rw [apply_eq_choi]
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
  rw [Finset.sum_comm]
  rw [show ∑ a, ∑ b, ∑ a', X a a' * choi N (a, b) (a', b) =
      ∑ a, ∑ a', X a a' * ∑ b, choi N (a, b) (a', b) by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]]
  simp only [choi_ptrace, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

lemma compl_trace (N : QChannel A' B) (X : Matrix A' A' ℂ) :
    (compl N X).trace = X.trace := by
  have h := trace_apply N X
  rw [← h]
  simp only [compl, Matrix.trace, Matrix.diag, Matrix.of_apply, QChannel.apply, Matrix.sum_apply]
  rw [Finset.sum_comm]

end Generic

section Construct

variable {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]

lemma rot3 {α β γ M : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm]

/-- Choi's theorem in the direction needed: a positive semidefinite operator with
`Tr_B J = I` is the Choi matrix of a channel. -/
lemma exists_chan_of_choi (Jm : Matrix (A' × B) (A' × B) ℂ) (hpsd : Jm.PosSemidef)
    (htp : ∀ a a', ∑ b, Jm (a, b) (a', b) = if a' = a then 1 else 0) :
    ∃ S : QChannel A' B, ∀ X : Matrix A' A' ℂ,
      S.apply X = Matrix.of (fun b b' => ∑ a, ∑ a', X a a' * Jm (a, b) (a', b')) := by
  obtain ⟨m, u, hu⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hpsd
  have hJ : ∀ x y, Jm x y = ∑ k, u k x * star (u k y) := by
    intro x y
    rw [hu]
    simp [Matrix.sum_apply, vecMulVec_apply]
  let K : Fin m → Matrix B A' ℂ := fun k => Matrix.of (fun b a => u k (a, b))
  have hcomp : ∑ k, (K k)ᴴ * K k = 1 := by
    ext a1 a2
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, K,
      Matrix.of_apply]
    rw [← htp a2 a1]
    simp only [hJ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun k _ => ?_))
    ring
  refine ⟨⟨Fin m, K, hcomp⟩, fun X => ?_⟩
  ext b b'
  rw [apply_entry, Matrix.of_apply]
  simp only [hJ, Finset.mul_sum, K, Matrix.of_apply]
  rw [rot3 (fun k a a' => u k (a, b) * X a a' * star (u k (a', b')))]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ =>
    Finset.sum_congr rfl (fun k _ => ?_)))
  ring

lemma exists_repl (a : Type) [Fintype a] [DecidableEq a] (τ : Matrix B B ℂ)
    (hτ : τ.PosSemidef) (htr : τ.trace = 1) :
    ∃ A : QChannel a B, ∀ X : Matrix a a ℂ, A.apply X = X.trace • τ := by
  have htp : ∀ x x' : a, ∑ b, ((1 : Matrix a a ℂ) ⊗ₖ τ) (x, b) (x', b) =
      if x' = x then 1 else 0 := by
    intro x x'
    have h1 : ∀ b, ((1 : Matrix a a ℂ) ⊗ₖ τ) (x, b) (x', b) = (1 : Matrix a a ℂ) x x' * τ b b :=
      fun b => rfl
    simp only [h1]
    rw [← Finset.mul_sum, show ∑ b, τ b b = 1 from htr, mul_one, Matrix.one_apply]
    split_ifs with h2 h3 h3
    · rfl
    · exact absurd h2.symm h3
    · exact absurd h3.symm h2
    · rfl
  obtain ⟨S, hS⟩ := exists_chan_of_choi ((1 : Matrix a a ℂ) ⊗ₖ τ)
    (Matrix.PosSemidef.one.kronecker hτ) htp
  refine ⟨S, fun X => ?_⟩
  rw [hS X]
  ext b b'
  have h2 : ∀ x x', ((1 : Matrix a a ℂ) ⊗ₖ τ) (x, b) (x', b') = (1 : Matrix a a ℂ) x x' * τ b b' :=
    fun x x' => rfl
  simp only [Matrix.of_apply, h2, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul, one_mul]

end Construct

section Topo

variable {n : Type} [Fintype n] [DecidableEq n]

lemma isClosed_psd : IsClosed {M : Matrix n n ℂ | M.PosSemidef} := by
  have h : {M : Matrix n n ℂ | M.PosSemidef} =
      {M | Mᴴ = M} ∩ ⋂ x : n → ℂ, {M | 0 ≤ star x ⬝ᵥ (M *ᵥ x)} := by
    ext M
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    rfl
  rw [h]
  apply IsClosed.inter
  · exact isClosed_eq (by fun_prop) continuous_id
  · apply isClosed_iInter
    intro x
    exact isClosed_le continuous_const (by fun_prop)

end Topo

section Empty

/-- a channel with no Kraus operators out of an empty input space -/
def emptyChan (a b : Type) [Fintype a] [Fintype b] [DecidableEq a] (h : IsEmpty a) :
    QChannel a b where
  ι := Empty
  K := Empty.elim
  complete := by
    ext i
    exact isEmptyElim i

end Empty

section Bound

variable {n : Type} [Fintype n] [DecidableEq n]

lemma psd_entry_le (W : Matrix n n ℂ) (hW : W.PosSemidef) (i j : n) :
    ‖W i j‖ ≤ (W.trace).re := by
  obtain ⟨m, u, hu⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hW
  have hJ : ∀ x y, W x y = ∑ k, u k x * star (u k y) := by
    intro x y
    rw [hu]
    simp [Matrix.sum_apply, vecMulVec_apply]
  have htr : (W.trace).re = ∑ k, ∑ l, ‖u k l‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, hJ]
    rw [Complex.re_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [htr, hJ]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
  rw [norm_mul, norm_star]
  have h1 : ‖u k i‖ ^ 2 ≤ ∑ l, ‖u k l‖ ^ 2 :=
    Finset.single_le_sum (f := fun l => ‖u k l‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  have h2 : ‖u k j‖ ^ 2 ≤ ∑ l, ‖u k l‖ ^ 2 :=
    Finset.single_le_sum (f := fun l => ‖u k l‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)
  nlinarith [sq_nonneg (‖u k i‖ - ‖u k j‖), norm_nonneg (u k i), norm_nonneg (u k j)]

lemma continuous_trace' : Continuous (fun M : Matrix n n ℂ => M.trace) := by
  unfold Matrix.trace Matrix.diag
  fun_prop

lemma isCompact_psd_tr (t : ℝ) :
    IsCompact {W : Matrix n n ℂ | W.PosSemidef ∧ W.trace = (t : ℂ)} := by
  have hcl : IsClosed {W : Matrix n n ℂ | W.PosSemidef ∧ W.trace = (t : ℂ)} :=
    isClosed_psd.inter (isClosed_eq continuous_trace' continuous_const)
  have hK : IsCompact (Set.pi Set.univ (fun _ : n => Set.pi Set.univ
      (fun _ : n => Metric.closedBall (0 : ℂ) t)) : Set (n → n → ℂ)) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_closedBall _ _))
  have hK' : IsCompact ((Matrix.of '' (Set.pi Set.univ (fun _ : n => Set.pi Set.univ
      (fun _ : n => Metric.closedBall (0 : ℂ) t)))) : Set (Matrix n n ℂ)) :=
    hK.image (by fun_prop)
  apply hK'.of_isClosed_subset hcl
  intro W hW
  obtain ⟨hpsd, htr⟩ := hW
  refine ⟨fun i j => W i j, ?_, rfl⟩
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
  intro i j
  have := psd_entry_le W hpsd i j
  rw [htr, Complex.ofReal_re] at this
  exact this

end Bound

section Wsec

lemma swap4 {α β γ δ M : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d := by
  rw [show (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d from
    Finset.sum_congr rfl (fun a _ => rot3 (fun b c d => f a b c d))]
  rw [rot3 (fun a c d => ∑ b, f a b c d), Finset.sum_comm]

lemma rot4 {α β γ δ M : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b _ => rot3 (fun a c d => f a b c d))

variable {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]

/-- `Tr_B` of the middle factor of an operator on `A ⊗ B ⊗ B′` -/
def ptraceMid (X : Matrix (A' × (B × B)) (A' × (B × B)) ℂ) : Matrix (A' × B) (A' × B) ℂ :=
  Matrix.of fun p q => ∑ c, X (p.1, (c, p.2)) (q.1, (c, q.2))

/-- the vectors of the joint operator `Γ = (id ⊗ D) ∘ V` -/
def vv (A : QChannel A' B) [inst : DecidableEq A.ι] (D : QChannel A.ι B) (l : D.ι)
    (p : A' × (B × B)) : ℂ :=
  ∑ i, A.K i p.2.1 p.1 * D.K l p.2.2 i

/-- the Choi matrix of `Γ = (id ⊗ D) ∘ V` -/
def Wm (A : QChannel A' B) [inst : DecidableEq A.ι] (D : QChannel A.ι B) :
    Matrix (A' × (B × B)) (A' × (B × B)) ℂ :=
  Matrix.of fun p q => ∑ l, vv A D l p * star (vv A D l q)

lemma Wm_psd (A : QChannel A' B) [inst : DecidableEq A.ι] (D : QChannel A.ι B) : (Wm A D).PosSemidef := by
  have h : Wm A D = ∑ l, vecMulVec (vv A D l) (star (vv A D l)) := by
    ext p q
    simp [Wm, Matrix.sum_apply, vecMulVec_apply]
  rw [h]
  exact Matrix.posSemidef_sum _ (fun l _ => Matrix.posSemidef_vecMulVec_self_star _)

lemma Wm_last (A : QChannel A' B) [inst : DecidableEq A.ι] (D : QChannel A.ι B) :
    ptraceLast (Wm A D) = choi A := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [ptraceLast, Wm, vv, Matrix.of_apply, choi_entry, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  have hc : ∀ i j : A.ι, ∑ c : B, ∑ l : D.ι, D.K l c i * star (D.K l c j) =
      if j = i then 1 else 0 := by
    intro i j
    have h := congrFun (congrFun D.complete j) i
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h
    rw [← h, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun c _ => ?_))
    ring
  calc ∑ c : B, ∑ l : D.ι, ∑ j, ∑ i, A.K i b a * D.K l c i * (star (A.K j b' a') * star (D.K l c j))
      = ∑ i, ∑ j, A.K i b a * star (A.K j b' a') *
          ∑ c : B, ∑ l : D.ι, D.K l c i * star (D.K l c j) := by
        rw [swap4]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        ring
    _ = ∑ i, A.K i b a * star (A.K i b' a') := by
        simp only [hc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma compl_single (A : QChannel A' B) [DecidableEq A.ι] (a a' : A') (i j : A.ι) :
    compl A (Matrix.single a a' 1) i j = ∑ b, A.K i b a * star (A.K j b a') := by
  simp only [compl, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.single_apply]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_eq_single a']
  · rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

lemma Wm_mid (A : QChannel A' B) [inst : DecidableEq A.ι] (D : QChannel A.ι B)
    (hD : ∀ X, A.apply X = D.apply (compl A X)) :
    ptraceMid (Wm A D) = choi A := by
  ext ⟨a, c⟩ ⟨a', c'⟩
  have h1 : choi A (a, c) (a', c') = ∑ l, ∑ i, ∑ j,
      D.K l c i * (∑ b1, A.K i b1 a * star (A.K j b1 a')) * star (D.K l c' j) := by
    rw [show choi A (a, c) (a', c') = A.apply (Matrix.single a a' 1) c c' from rfl, hD,
      apply_entry]
    simp only [compl_single]
  rw [h1]
  simp only [ptraceMid, Wm, vv, Matrix.of_apply, star_sum, star_mul', Finset.sum_mul,
    Finset.mul_sum]
  rw [rot4]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun b1 _ => ?_)))
  ring

end Wsec

section Limit

variable {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]

lemma choi_of_spec {B2 : Type} [Fintype B2] [DecidableEq B2] (Γ : QChannel A' B2)
    (W : Matrix (A' × B2) (A' × B2) ℂ)
    (hΓ : ∀ X : Matrix A' A' ℂ, Γ.apply X = Matrix.of (fun b b' => ∑ a, ∑ a', X a a' * W (a, b) (a', b'))) :
    choi Γ = W := by
  ext ⟨a, q⟩ ⟨a', q'⟩
  simp only [choi, Matrix.of_apply, hΓ, Matrix.single_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single a']
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro y _
    simp [Ne.symm hx]
  · simp

/-- the partial trace over the first factor, as a channel `ι × C → C` -/
def trD (ι C : Type) [Fintype ι] [Fintype C] [DecidableEq (ι × C)] : QChannel (ι × C) C where
  ι := ι
  K k := Matrix.of fun b kb => if kb = (k, b) then 1 else 0
  complete := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl, Finset.sum_eq_single x.1, Finset.sum_eq_single x.2]
      · simp
      · intro b _ hb
        have : ¬ x = (x.1, b) := fun h => hb (by rw [h])
        simp [this]
      · simp
      · intro k _ hk
        apply Finset.sum_eq_zero
        intro b _
        have : ¬ x = (k, b) := fun h => hk (by rw [h])
        simp [this]
      · simp
    · rw [if_neg hxy]
      apply Finset.sum_eq_zero
      intro k _
      apply Finset.sum_eq_zero
      intro b _
      by_cases h1 : x = (k, b)
      · have h2 : ¬ y = (k, b) := fun h2 => hxy (h1.trans h2.symm)
        simp [h2]
      · simp [h1]

lemma trD_apply (ι C : Type) [Fintype ι] [Fintype C] [DecidableEq C] [DecidableEq (ι × C)]
    (Y : Matrix (ι × C) (ι × C) ℂ) (c c' : C) :
    (trD ι C).apply Y c c' = ∑ k, Y (k, c) (k, c') := by
  rw [apply_entry]
  refine Finset.sum_congr rfl (fun (k : ι) _ => ?_)
  show ∑ a : ι × C, ∑ a' : ι × C, (if a = (k, c) then (1 : ℂ) else 0) * Y a a' *
      star (if a' = (k, c') then (1 : ℂ) else 0) = Y (k, c) (k, c')
  rw [Finset.sum_eq_single (k, c)]
  · rw [Finset.sum_eq_single (k, c')]
    · simp
    · intro y _ hy
      simp [hy]
    · simp
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro y _
    simp [hx]
  · simp

lemma compl_entry (N : QChannel A' B) (X : Matrix A' A' ℂ) (i j : N.ι) :
    compl N X i j = ∑ b, ∑ x, ∑ x', N.K i b x * X x x' * star (N.K j b x') := by
  simp only [compl, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm]

lemma ad_of_ext (W : Matrix (A' × (B × B)) (A' × (B × B)) ℂ) (hW : W.PosSemidef)
    (htp : ∀ a a', ∑ q : B × B, W (a, q) (a', q) = if a' = a then 1 else 0)
    (hsym : ptraceLast W = ptraceMid W) :
    ∃ A : QChannel A' B, IsAntidegradable A ∧ choi A = ptraceLast W := by
  obtain ⟨Γ, hΓ⟩ := exists_chan_of_choi (B := B × B) W hW htp
  have hWΓ : choi Γ = W := choi_of_spec Γ W hΓ
  let K : Γ.ι × B → Matrix B A' ℂ := fun kb => Matrix.of fun b a => Γ.K kb.1 (b, kb.2) a
  have hcomp : ∑ kb, (K kb)ᴴ * K kb = 1 := by
    have hc := Γ.complete
    ext a a'
    have h := congrFun (congrFun hc a) a'
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type] at h
    rw [← h]
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, K,
      Matrix.of_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_comm]
  let Ast : QChannel A' B := ⟨Γ.ι × B, K, hcomp⟩
  have hchoi : choi Ast = ptraceLast W := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    rw [choi_entry, ← hWΓ]
    simp only [ptraceLast, Matrix.of_apply, choi_entry]
    show ∑ kb : Γ.ι × B, Γ.K kb.1 (b, kb.2) a * star (Γ.K kb.1 (b', kb.2) a') = _
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine ⟨Ast, ?_, hchoi⟩
  unfold IsAntidegradable
  refine ⟨@trD Γ.ι B _ _ (Classical.decEq _), fun X => ?_⟩
  ext c c'
  rw [@trD_apply Γ.ι B _ _ _ (Classical.decEq _), apply_eq_choi Ast X, hchoi, hsym]
  simp only [Matrix.of_apply, ptraceMid, ← hWΓ, choi_entry]
  rw [Finset.sum_congr rfl (fun k _ => compl_entry Ast X (k, c) (k, c'))]
  simp only [Finset.mul_sum]
  rw [swap4]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))))
  show X x x' * (Γ.K k (b, c) x * star (Γ.K k (b, c') x')) =
    Γ.K k (b, c) x * X x x' * star (Γ.K k (b, c') x')
  ring

end Limit

section Main

variable {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]

lemma choi_psd (N : QChannel A' B) : (choi N).PosSemidef := by
  have h : choi N = ∑ i, vecMulVec (fun p : A' × B => N.K i p.2 p.1)
      (star (fun p : A' × B => N.K i p.2 p.1)) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    rw [choi_entry]
    simp [Matrix.sum_apply, vecMulVec_apply]
  rw [h]
  exact Matrix.posSemidef_sum _ (fun i _ => Matrix.posSemidef_vecMulVec_self_star _)

lemma trace_choi (N : QChannel A' B) : (choi N).trace = (Fintype.card A' : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  simp only [choi_ptrace, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

lemma trace_ptraceLast (X : Matrix (A' × (B × B)) (A' × (B × B)) ℂ) :
    X.trace = (ptraceLast X).trace := by
  simp only [Matrix.trace, Matrix.diag, ptraceLast, Matrix.of_apply, Fintype.sum_prod_type]

lemma continuous_ptraceLast :
    Continuous (fun X : Matrix (A' × (B × B)) (A' × (B × B)) ℂ => ptraceLast X) := by
  unfold ptraceLast
  fun_prop

lemma continuous_ptraceMid :
    Continuous (fun X : Matrix (A' × (B × B)) (A' × (B × B)) ℂ => ptraceMid X) := by
  unfold ptraceMid
  fun_prop

lemma exists_ad : ∀ N : QChannel A' B, ∃ A : QChannel A' B, IsAntidegradable A := by
  intro N
  by_cases hB : Nonempty B
  · obtain ⟨b0⟩ := hB
    set e : B → ℂ := Pi.single b0 1 with he
    set τ : Matrix B B ℂ := vecMulVec e (star e) with hτ
    have hτpsd : τ.PosSemidef := Matrix.posSemidef_vecMulVec_self_star e
    have hτtr : τ.trace = 1 := by
      simp only [hτ, he, Matrix.trace, Matrix.diag, vecMulVec_apply]
      rw [Finset.sum_eq_single b0]
      · simp
      · intro b _ hb
        simp [Pi.single_apply, hb]
      · simp
    obtain ⟨A, hA⟩ := exists_repl A' τ hτpsd hτtr
    refine ⟨A, ?_⟩
    unfold IsAntidegradable
    obtain ⟨D, hD⟩ := @exists_repl B _ _ A.ι _ (Classical.decEq _) τ hτpsd hτtr
    exact ⟨D, fun X => by rw [hA X, hD, compl_trace]⟩
  · have hBe : IsEmpty B := not_nonempty_iff.mp hB
    have hAe : IsEmpty A' := by
      rw [isEmpty_iff]
      intro a
      have h := congrFun (congrFun N.complete a) a
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, if_true] at h
      simp [Finset.univ_eq_empty] at h
    refine ⟨emptyChan A' B hAe, ?_⟩
    unfold IsAntidegradable
    refine ⟨@emptyChan _ B _ _ (Classical.decEq _) (by
      show IsEmpty Empty
      infer_instance), fun X => ?_⟩
    ext b
    exact isEmptyElim b

theorem main41 (N : QChannel A' B) : 0 ∈ adWeightSet N ∧ IsGreatest (adWeightSet N) (wAD N) := by
  have h0 : 0 ∈ adWeightSet N := by
    obtain ⟨A, hA⟩ := exists_ad N
    refine ⟨le_refl _, zero_le_one, A, N, hA, fun X => ?_⟩
    simp
  refine ⟨h0, ?_⟩
  set T := adWeightSet N with hT
  have hbdd : BddAbove T := ⟨1, fun w hw => hw.2.1⟩
  have hne : T.Nonempty := ⟨0, h0⟩
  refine ⟨?_, fun w hw => le_csSup hbdd hw⟩
  show sSup T ∈ T
  obtain ⟨u, -, hu_tend, hu_mem⟩ := exists_seq_tendsto_sSup hne hbdd
  have hdata : ∀ k, ∃ A S : QChannel A' B, IsAntidegradable A ∧ ∀ X : Matrix A' A' ℂ,
      N.apply X = (u k : ℂ) • A.apply X + ((1 - u k : ℝ) : ℂ) • S.apply X :=
    fun k => (hu_mem k).2.2
  choose A S hA hdec using hdata
  simp only [IsAntidegradable] at hA
  choose D hDk using hA
  let Wk : ℕ → Matrix (A' × (B × B)) (A' × (B × B)) ℂ :=
    fun k => Wm (A k) (D k) (inst := Classical.decEq _)
  have hWpsd : ∀ k, (Wk k).PosSemidef :=
    fun k => Wm_psd (A k) (D k) (inst := Classical.decEq _)
  have hWlast : ∀ k, ptraceLast (Wk k) = choi (A k) :=
    fun k => Wm_last (A k) (D k) (inst := Classical.decEq _)
  have hWmid : ∀ k, ptraceMid (Wk k) = choi (A k) :=
    fun k => Wm_mid (A k) (D k) (hDk k) (inst := Classical.decEq _)
  set K1 := {W : Matrix (A' × (B × B)) (A' × (B × B)) ℂ |
    W.PosSemidef ∧ W.trace = ((Fintype.card A' : ℝ) : ℂ)} with hK1
  set K2 := {J : Matrix (A' × B) (A' × B) ℂ |
    J.PosSemidef ∧ J.trace = ((Fintype.card A' : ℝ) : ℂ)} with hK2
  have hseqW : ∀ k, Wk k ∈ K1 := by
    intro k
    refine ⟨hWpsd k, ?_⟩
    rw [trace_ptraceLast, hWlast, trace_choi]
    push_cast
    rfl
  have hseqJ : ∀ k, choi (S k) ∈ K2 := by
    intro k
    refine ⟨choi_psd _, ?_⟩
    rw [trace_choi]
    push_cast
    rfl
  haveI : FirstCountableTopology (Matrix (A' × (B × B)) (A' × (B × B)) ℂ) :=
    inferInstanceAs (FirstCountableTopology ((A' × (B × B)) → (A' × (B × B)) → ℂ))
  haveI : FirstCountableTopology (Matrix (A' × B) (A' × B) ℂ) :=
    inferInstanceAs (FirstCountableTopology ((A' × B) → (A' × B) → ℂ))
  obtain ⟨Ws, ⟨hWs_psd, -⟩, φ1, hφ1, hlim1⟩ := (isCompact_psd_tr _).tendsto_subseq hseqW
  obtain ⟨Js, ⟨hJs_psd, -⟩, φ2, hφ2, hlim2⟩ :=
    (isCompact_psd_tr _).tendsto_subseq (fun k => hseqJ (φ1 k))
  set φ := φ1 ∘ φ2 with hφdef
  have hφ : StrictMono φ := hφ1.comp hφ2
  have hWlim : Filter.Tendsto (fun k => Wk (φ k)) Filter.atTop (nhds Ws) :=
    hlim1.comp hφ2.tendsto_atTop
  have hJlim : Filter.Tendsto (fun k => choi (S (φ k))) Filter.atTop (nhds Js) := hlim2
  have hulim : Filter.Tendsto (fun k => u (φ k)) Filter.atTop (nhds (sSup T)) :=
    hu_tend.comp hφ.tendsto_atTop
  have hsym : ptraceLast Ws = ptraceMid Ws := by
    have h1 : Filter.Tendsto (fun k => ptraceLast (Wk (φ k))) Filter.atTop (nhds (ptraceLast Ws)) :=
      (continuous_ptraceLast.tendsto _).comp hWlim
    have h2 : Filter.Tendsto (fun k => ptraceMid (Wk (φ k))) Filter.atTop (nhds (ptraceMid Ws)) :=
      (continuous_ptraceMid.tendsto _).comp hWlim
    have heq : (fun k => ptraceLast (Wk (φ k))) = (fun k => ptraceMid (Wk (φ k))) :=
      funext (fun k => (hWlast _).trans (hWmid _).symm)
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have htp : ∀ a a', ∑ q : B × B, Ws (a, q) (a', q) = if a' = a then 1 else 0 := by
    intro a a'
    have hc : Continuous (fun W : Matrix (A' × (B × B)) (A' × (B × B)) ℂ =>
        ∑ q : B × B, W (a, q) (a', q)) := by fun_prop
    have h1 := (hc.tendsto _).comp hWlim
    have heq : ∀ k, ∑ q : B × B, Wk (φ k) (a, q) (a', q) = if a' = a then 1 else 0 := by
      intro k
      rw [← choi_ptrace (A (φ k)) a a', ← hWlast (φ k)]
      simp only [ptraceLast, Matrix.of_apply, Fintype.sum_prod_type]
    simp only [Function.comp_def, heq] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hJtp : ∀ a a', ∑ b, Js (a, b) (a', b) = if a' = a then 1 else 0 := by
    intro a a'
    have hc : Continuous (fun J : Matrix (A' × B) (A' × B) ℂ => ∑ b, J (a, b) (a', b)) := by
      fun_prop
    have h1 := (hc.tendsto _).comp hJlim
    have heq : ∀ k, ∑ b, choi (S (φ k)) (a, b) (a', b) = if a' = a then 1 else 0 :=
      fun k => choi_ptrace _ a a'
    simp only [Function.comp_def, heq] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hdecJ : ∀ k, choi N = (u k : ℂ) • choi (A k) + ((1 - u k : ℝ) : ℂ) • choi (S k) := by
    intro k
    ext p q
    simp only [choi, Matrix.of_apply, hdec k, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hdecLim : choi N = ((sSup T : ℝ) : ℂ) • ptraceLast Ws + ((1 - sSup T : ℝ) : ℂ) • Js := by
    have hcl := continuous_ptraceLast (A' := A') (B := B)
    have hc : Continuous (fun t : ℝ × Matrix (A' × (B × B)) (A' × (B × B)) ℂ ×
        Matrix (A' × B) (A' × B) ℂ => ((t.1 : ℂ)) • ptraceLast t.2.1 + ((1 - t.1 : ℝ) : ℂ) • t.2.2) := by
      fun_prop
    have h3 : Filter.Tendsto (fun k => (u (φ k), Wk (φ k), choi (S (φ k)))) Filter.atTop
        (nhds (sSup T, Ws, Js)) := hulim.prodMk_nhds (hWlim.prodMk_nhds hJlim)
    have h4 := (hc.tendsto _).comp h3
    have heq : ∀ k, ((u (φ k) : ℂ)) • ptraceLast (Wk (φ k)) + ((1 - u (φ k) : ℝ) : ℂ) •
        choi (S (φ k)) = choi N := by
      intro k
      rw [hWlast]
      exact (hdecJ _).symm
    simp only [Function.comp_def, heq] at h4
    exact tendsto_nhds_unique tendsto_const_nhds h4
  obtain ⟨Ast, hAst_ad, hAst_choi⟩ := ad_of_ext Ws hWs_psd htp hsym
  obtain ⟨Sst, hSst⟩ := exists_chan_of_choi Js hJs_psd hJtp
  have hw0 : 0 ≤ sSup T := le_csSup hbdd h0
  have hw1 : sSup T ≤ 1 := csSup_le hne (fun w hw => hw.2.1)
  refine ⟨hw0, hw1, Ast, Sst, hAst_ad, fun X => ?_⟩
  rw [apply_eq_choi N X, apply_eq_choi Ast X, hSst X, hAst_choi, hdecLim]
  ext b b'
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
    ring
  · refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
    ring

end Main

section SDP

variable {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]

lemma swapConj_eq (W : Matrix (A' × (B × B)) (A' × (B × B)) ℂ) :
    swapConj W = W.submatrix (fun p => (p.1, (p.2.2, p.2.1))) (fun p => (p.1, (p.2.2, p.2.1))) := by
  ext p q
  rfl

lemma swapConj_psd (W : Matrix (A' × (B × B)) (A' × (B × B)) ℂ) (hW : W.PosSemidef) :
    (swapConj W).PosSemidef := by
  rw [swapConj_eq]
  exact hW.submatrix _

lemma ptraceLast_swap (W : Matrix (A' × (B × B)) (A' × (B × B)) ℂ) :
    ptraceLast (swapConj W) = ptraceMid W := by
  ext p q
  rfl

lemma swapConj_add (W V : Matrix (A' × (B × B)) (A' × (B × B)) ℂ) :
    swapConj (W + V) = swapConj W + swapConj V := by
  ext p q
  rfl

lemma swapConj_smul (c : ℂ) (W : Matrix (A' × (B × B)) (A' × (B × B)) ℂ) :
    swapConj (c • W) = c • swapConj W := by
  ext p q
  rfl

lemma swapConj_swapConj (W : Matrix (A' × (B × B)) (A' × (B × B)) ℂ) :
    swapConj (swapConj W) = W := by
  ext p q
  rfl

lemma ptraceLast_add (W V : Matrix (A' × (B × B)) (A' × (B × B)) ℂ) :
    ptraceLast (W + V) = ptraceLast W + ptraceLast V := by
  ext p q
  simp [ptraceLast, Finset.sum_add_distrib]

lemma ptraceLast_smul (c : ℂ) (W : Matrix (A' × (B × B)) (A' × (B × B)) ℂ) :
    ptraceLast (c • W) = c • ptraceLast W := by
  ext p q
  simp [ptraceLast, Finset.mul_sum]

lemma dec_of_choi (N A S : QChannel A' B) (w : ℝ)
    (h : choi N = (w : ℂ) • choi A + ((1 - w : ℝ) : ℂ) • choi S) (X : Matrix A' A' ℂ) :
    N.apply X = (w : ℂ) • A.apply X + ((1 - w : ℝ) : ℂ) • S.apply X := by
  rw [apply_eq_choi N X, apply_eq_choi A X, apply_eq_choi S X, h]
  ext b b'
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
    ring
  · refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
    ring

lemma choi_dec (N A S : QChannel A' B) (w : ℝ)
    (h : ∀ X : Matrix A' A' ℂ, N.apply X = (w : ℂ) • A.apply X + ((1 - w : ℝ) : ℂ) • S.apply X) :
    choi N = (w : ℂ) • choi A + ((1 - w : ℝ) : ℂ) • choi S := by
  ext p q
  simp only [choi, Matrix.of_apply, h, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

lemma ptr_choi (N : QChannel A' B) : partialTraceRight (choi N) = 1 := by
  ext a a'
  simp only [partialTraceRight, Matrix.of_apply, choi_ptrace, Matrix.one_apply]
  by_cases h : a = a'
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (fun h' => h h'.symm), if_neg h]

lemma ad_to_sdp (N : QChannel A' B) (w : ℝ) (hw : w ∈ adWeightSet N) : w ∈ sdpSet N := by
  obtain ⟨hw0, hw1, A, S, hA, hdec⟩ := hw
  simp only [IsAntidegradable] at hA
  obtain ⟨D, hD⟩ := hA
  set W := Wm A D (inst := Classical.decEq _) with hWdef
  have hWpsd : W.PosSemidef := Wm_psd A D (inst := Classical.decEq _)
  have hWlast : ptraceLast W = choi A := Wm_last A D (inst := Classical.decEq _)
  have hWmid : ptraceMid W = choi A := Wm_mid A D hD (inst := Classical.decEq _)
  have hdecJ := choi_dec N A S w hdec
  have hw0' : (0 : ℂ) ≤ (w : ℂ) := Complex.zero_le_real.mpr hw0
  refine ⟨hw0, hw1, (w : ℂ) • choi A, ((w / 2 : ℝ) : ℂ) • (W + swapConj W), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (choi_psd A).smul hw0'
  · rw [hdecJ, add_sub_cancel_left]
    exact (choi_psd S).smul (Complex.zero_le_real.mpr (by linarith))
  · rw [show partialTraceRight ((w : ℂ) • choi A) = (w : ℂ) • partialTraceRight (choi A) by
      ext a a'
      simp [partialTraceRight, Finset.mul_sum], ptr_choi]
  · exact (hWpsd.add (swapConj_psd W hWpsd)).smul (Complex.zero_le_real.mpr (by linarith))
  · rw [ptraceLast_smul, ptraceLast_add, ptraceLast_swap, hWlast, hWmid, ← two_smul ℂ (choi A),
      smul_smul]
    congr 1
    push_cast
    ring
  · rw [swapConj_smul, swapConj_add, swapConj_swapConj, add_comm]

lemma sdp_to_ad (N : QChannel A' B) (w : ℝ) (hw : w ∈ sdpSet N) : w ∈ adWeightSet N := by
  obtain ⟨hw0, hw1, Y, X, hY, hJY, hTr, hX, hXY, hXs⟩ := hw
  rcases eq_or_lt_of_le hw0 with h | hwpos
  · rw [← h]
    exact (main41 N).1
  set W' := ((w⁻¹ : ℝ) : ℂ) • X with hW'
  have hwinv : (0 : ℂ) ≤ ((w⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.mpr (inv_nonneg.mpr hw0)
  have hW'psd : W'.PosSemidef := hX.smul hwinv
  have hY_tr : ∀ a a', ∑ b, Y (a, b) (a', b) = (w : ℂ) * (if a' = a then 1 else 0) := by
    intro a a'
    have := congrFun (congrFun hTr a) a'
    simp only [partialTraceRight, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at this
    rw [this]
    by_cases h' : a = a'
    · rw [if_pos h', if_pos h'.symm]
    · rw [if_neg h', if_neg (fun h'' => h' h''.symm)]
  have hwne : ((w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hwpos.ne'
  have htp : ∀ a a', ∑ q : B × B, W' (a, q) (a', q) = if a' = a then 1 else 0 := by
    intro a a'
    simp only [hW', Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have h1 : ∑ q : B × B, X (a, q) (a', q) = ∑ b, Y (a, b) (a', b) := by
      rw [← hXY]
      simp only [ptraceLast, Matrix.of_apply, Fintype.sum_prod_type]
    rw [h1, hY_tr]
    push_cast
    field_simp
  have hsym : ptraceLast W' = ptraceMid W' := by
    rw [← ptraceLast_swap, hW', swapConj_smul, hXs]
  obtain ⟨A, hAad, hAchoi⟩ := ad_of_ext W' hW'psd htp hsym
  have hAY : (w : ℂ) • choi A = Y := by
    rw [hAchoi, hW', ptraceLast_smul, hXY, smul_smul]
    push_cast
    rw [mul_inv_cancel₀ hwne, one_smul]
  rcases eq_or_lt_of_le hw1 with h1 | hlt
  · -- `w = 1`
    have htrJ : (choi N - Y).trace = 0 := by
      rw [Matrix.trace_sub, trace_choi]
      have : Y.trace = ∑ a, ∑ b, Y (a, b) (a, b) := by
        simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
      rw [this]
      simp only [hY_tr, if_true, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h1]
      push_cast
      ring
    have hJeq : choi N = Y := sub_eq_zero.mp ((hJY.trace_eq_zero_iff).mp htrJ)
    refine ⟨hw0, hw1, A, N, hAad, dec_of_choi N A N w ?_⟩
    rw [hAY, ← hJeq, h1]
    simp
  · have hw1' : (0 : ℝ) < 1 - w := by linarith
    have hne : ((1 - w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw1'.ne'
    set Jm := (((1 - w : ℝ) : ℂ))⁻¹ • (choi N - Y) with hJm
    have hJmpsd : Jm.PosSemidef := by
      apply hJY.smul
      rw [← Complex.ofReal_inv]
      exact Complex.zero_le_real.mpr (inv_nonneg.mpr hw1'.le)
    have hJmtp : ∀ a a', ∑ b, Jm (a, b) (a', b) = if a' = a then 1 else 0 := by
      intro a a'
      simp only [hJm, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, choi_ptrace, hY_tr]
      by_cases h' : a' = a
      · rw [if_pos h']
        field_simp
        push_cast
        ring
      · rw [if_neg h']
        simp
    obtain ⟨S, hS⟩ := exists_chan_of_choi Jm hJmpsd hJmtp
    have hSc : choi S = Jm := choi_of_spec S Jm hS
    refine ⟨hw0, hw1, A, S, hAad, dec_of_choi N A S w ?_⟩
    rw [hAY, hSc, hJm, smul_smul, mul_inv_cancel₀ hne, one_smul]
    abel

theorem main45 (N : QChannel A' B) : IsGreatest (sdpSet N) (wAD N) :=
  ⟨ad_to_sdp N _ (main41 N).2.1, fun w hw => (main41 N).2.2 (sdp_to_ad N w hw)⟩

end SDP

end E45
end SharpQCap

open SharpQCap
open WildeQIT

/-- **Eq. (45)**: `w_AD(N)` is the optimum of the SDP (45): it is feasible and every feasible `w`
is at most `w_AD(N)`. -/
theorem solution {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]
    (N : QChannel A' B) : IsGreatest (sdpSet N) (wAD N) :=
  SharpQCap.E45.main45 N
