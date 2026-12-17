-- Prove2me | solution 1 for CatalyticLorenzRE.proposition_10
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T11:42:24.431479+00:00
-- url     : https://prove2.me/submissions/a2f25433-7b6a-409e-98c4-ab561d2c3def

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals
import Definitions.hex_1b.hex_36.Def_CatalyticLorenzRE_Curves

set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder

namespace CatalyticLorenzRE
namespace E35

lemma posPart_cfc' {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    cfc (fun x : ℝ => max x 0) M = M⁺ := by
  rw [CFC.posPart_def, cfcₙ_eq_cfc]
  rfl

lemma diag_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (h : ∀ i, 0 ≤ d i) :
    (0 : Matrix ι ι ℂ) ≤ diagonal (fun i => (d i : ℂ)) := by
  have : (diagonal (fun i => (d i : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    rw [Complex.nonneg_iff]; simp [h i]
  exact this.nonneg

lemma diag_posPart {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    (diagonal (fun i => (d i : ℂ)))⁺ = diagonal (fun i => ((max (d i) 0 : ℝ) : ℂ)) := by
  have h1 := CFC.posPart_negPart_unique (a := diagonal (fun i => (d i : ℂ)))
    (b := diagonal (fun i => ((max (d i) 0 : ℝ) : ℂ)))
    (c := diagonal (fun i => ((max (-d i) 0 : ℝ) : ℂ))) ?_ ?_
    (diag_nonneg _ (fun i => le_max_right _ _)) (diag_nonneg _ (fun i => le_max_right _ _))
  · exact h1.1
  · ext i j
    simp only [Matrix.sub_apply, diagonal_apply]
    split_ifs with hij
    · rcases le_total (d i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; push_cast; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; push_cast; ring
    · simp
  · have : (fun i => ((max (d i) 0 : ℝ) : ℂ) * ((max (-d i) 0 : ℝ) : ℂ)) = fun _ => 0 := by
      funext i
      rcases le_total (d i) 0 with h | h
      · rw [max_eq_right h]; simp
      · rw [max_eq_right (by linarith : -d i ≤ 0)]; simp
    rw [diagonal_mul_diagonal, this]; exact diagonal_zero

lemma hockey_diag_gen (n : ℕ) (p q : Fin n → ℝ) (γ : ℝ) :
    (cfc (fun x : ℝ => max x 0)
      ((diagonal (fun i => (p i : ℂ)) : Matrix (Fin n) (Fin n) ℂ) -
        (γ : ℂ) • diagonal (fun i => (q i : ℂ)))).trace.re = ∑ i, max (p i - γ * q i) 0 := by
  rw [posPart_cfc']
  have this : (diagonal (fun i => (p i : ℂ)) : Matrix (Fin n) (Fin n) ℂ) -
        (γ : ℂ) • diagonal (fun i => (q i : ℂ)) = diagonal (fun i => ((p i - γ * q i : ℝ) : ℂ)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply]
    split_ifs with h
    · simp
    · simp
  rw [this, diag_posPart, trace_diagonal, Complex.re_sum]
  simp

lemma hockey_toPair (X : CPair) (γ : ℝ) : X.toPair.hockey γ = X.curve γ :=
  hockey_diag_gen X.n X.p X.q γ

lemma hockey_unit (γ : ℝ) : unitPair.hockey γ = trivCurve γ := by
  unfold unitPair
  rw [hockey_toPair]
  change ∑ _i : Fin 1, max ((1:ℝ) - γ * 1) 0 = trivCurve γ
  simp [trivCurve]


end E35
end CatalyticLorenzRE

section E32file
set_option linter.unusedSectionVars false
open Matrix
open scoped ComplexOrder MatrixOrder

namespace CatalyticLorenzRE
namespace E32
section S1


variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

def blk (F : Fin n → Matrix ι ι ℂ) : Matrix (ι × Fin n) (ι × Fin n) ℂ :=
  Matrix.of fun a b => if a.2 = b.2 then F a.2 a.1 b.1 else 0

lemma blk_mul (F G : Fin n → Matrix ι ι ℂ) : blk F * blk G = blk (fun x => F x * G x) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [blk, mul_apply, of_apply, Fintype.sum_prod_type]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp [hxy]

lemma blk_sub (F G : Fin n → Matrix ι ι ℂ) : blk F - blk G = blk (fun x => F x - G x) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [blk, Matrix.sub_apply, of_apply]
  split_ifs <;> simp

lemma blk_star (F : Fin n → Matrix ι ι ℂ) : (blk F)ᴴ = blk (fun x => (F x)ᴴ) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [blk, conjTranspose_apply, of_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy, Ne.symm hxy]

lemma blk_zero : blk (fun _ : Fin n => (0 : Matrix ι ι ℂ)) = 0 := by
  ext ⟨i, x⟩ ⟨j, y⟩; simp [blk]

lemma blk_trace (F : Fin n → Matrix ι ι ℂ) : (blk F).trace = ∑ x, (F x).trace := by
  simp only [trace, diag, blk, of_apply, Fintype.sum_prod_type]
  simp
  exact Finset.sum_comm

lemma blk_nonneg (F : Fin n → Matrix ι ι ℂ) (h : ∀ x, 0 ≤ F x) : 0 ≤ blk F := by
  have : ∀ x, ∃ B : Matrix ι ι ℂ, F x = star B * B := fun x =>
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h x)
  choose B hB using this
  rw [CStarAlgebra.nonneg_iff_eq_star_mul_self]
  refine ⟨blk B, ?_⟩
  rw [star_eq_conjTranspose, blk_star, blk_mul]
  congr 1
  funext x
  rw [hB x]; rfl

lemma blk_smul (c : ℂ) (F : Fin n → Matrix ι ι ℂ) : c • blk F = blk (fun x => c • F x) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [blk, Matrix.smul_apply, of_apply]
  split_ifs <;> simp

lemma blk_posPart (F : Fin n → Matrix ι ι ℂ) (h : ∀ x, IsSelfAdjoint (F x)) :
    (blk F)⁺ = blk (fun x => (F x)⁺) := by
  have h1 := CFC.posPart_negPart_unique (a := blk F) (b := blk (fun x => (F x)⁺))
    (c := blk (fun x => (F x)⁻)) ?_ ?_ (blk_nonneg _ (fun x => CFC.posPart_nonneg _))
    (blk_nonneg _ (fun x => CFC.negPart_nonneg _))
  · exact h1.1
  · rw [blk_sub]
    congr 1
    funext x
    exact (CFC.posPart_sub_negPart (F x) (h x)).symm
  · rw [blk_mul]
    simp only [CFC.posPart_mul_negPart]
    exact blk_zero

lemma posPart_cfc (M : Matrix ι ι ℂ) : cfc (fun x : ℝ => max x 0) M = M⁺ := by
  rw [CFC.posPart_def, cfcₙ_eq_cfc]
  rfl


lemma sa_of (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (a b : ℝ) :
    IsSelfAdjoint (a • ρ - b • σ) := by
  have h1 : IsSelfAdjoint ρ := hρ.isHermitian
  have h2 : IsSelfAdjoint σ := hσ.isHermitian
  exact (IsSelfAdjoint.smul (star_trivial a) h1).sub (IsSelfAdjoint.smul (star_trivial b) h2)

lemma hockey_eq (A : Pair) (γ : ℝ) :
    A.hockey γ = ((A.ρ - (γ : ℂ) • A.σ)⁺).trace.re := by
  unfold Pair.hockey
  rw [posPart_cfc]

lemma trace_re_smul (r : ℝ) (N : Matrix ι ι ℂ) : (r • N).trace.re = r * N.trace.re := by
  rw [trace_smul]; simp

lemma tensor_hockey (A : Pair) (hA : A.IsState) (X : CPair) (hp : ∀ i, 0 ≤ X.p i)
    (hq : ∀ i, 0 ≤ X.q i) (γ : ℝ) (hγ : 0 ≤ γ) :
    (A.tensor X.toPair).hockey γ =
      ∑ x, if 0 < X.p x then X.p x * A.hockey (γ * X.q x / X.p x) else 0 := by
  have hρ : A.ρ.PosSemidef := hA.1.1
  have hσ : A.σ.PosSemidef := hA.2.1
  set F : Fin X.n → Matrix A.ι A.ι ℂ := fun x => X.p x • A.ρ - (γ * X.q x) • A.σ with hF
  have hM : kroneckerMap (· * ·) A.ρ (diagonal fun i => (X.p i : ℂ)) -
      (γ : ℂ) • kroneckerMap (· * ·) A.σ (diagonal fun i => (X.q i : ℂ)) = blk F := by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [blk, hF, Matrix.sub_apply, Matrix.smul_apply,
      kroneckerMap_apply, of_apply, diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; simp [Complex.real_smul]; ring
    · simp [hxy]
  have h0 : (A.tensor X.toPair).hockey γ = ((blk F)⁺).trace.re := by
    rw [hockey_eq]
    exact congrArg (fun M => (M⁺).trace.re) hM
  rw [h0, blk_posPart F (fun x => sa_of _ _ hρ hσ _ _), blk_trace, Complex.re_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  split_ifs with hpx
  · have : F x = X.p x • (A.ρ - ((γ * X.q x / X.p x : ℝ) : ℂ) • A.σ) := by
      simp only [hF]
      rw [smul_sub, Complex.coe_smul, smul_smul]
      congr 2
      field_simp
    rw [this, CFC.posPart_smul_of_nonneg (hp x), trace_re_smul, hockey_eq]
  · have hp0 : X.p x = 0 := le_antisymm (not_lt.1 hpx) (hp x)
    have hle : F x ≤ 0 := by
      simp only [hF, hp0, zero_smul, zero_sub, neg_nonpos]
      exact smul_nonneg (mul_nonneg hγ (hq x)) hσ.nonneg
    have := (CFC.posPart_eq_zero_iff (F x) (sa_of _ _ hρ hσ _ _)).2 hle
    rw [this]; simp


end S1


structure Adm (h : ℝ → ℝ) (R : ℝ) : Prop where
  hR : 0 < R
  h0 : h 0 = 1
  anti : AntitoneOn h (Set.Ici 0)
  conv : ConvexOn ℝ (Set.Ici 0) h
  lip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → h a - h b ≤ b - a
  van : ∀ s : ℝ, R ≤ s → h s = 0

section approx
variable {h : ℝ → ℝ} {R : ℝ} (hA : Adm h R) (n : ℕ)

noncomputable def Dl (R : ℝ) (n : ℕ) : ℝ := R / ((n : ℝ) + 1)
noncomputable def sk (R : ℝ) (n : ℕ) (k : ℕ) : ℝ := (k : ℝ) * Dl R n
noncomputable def Hk (h : ℝ → ℝ) (R : ℝ) (n : ℕ) (k : ℕ) : ℝ := h (sk R n k)
noncomputable def Bk (h : ℝ → ℝ) (R : ℝ) (n : ℕ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else (Hk h R n (k - 1) - Hk h R n k) / Dl R n
noncomputable def mk (h : ℝ → ℝ) (R : ℝ) (n : ℕ) (k : ℕ) : ℝ := Bk h R n k - Bk h R n (k + 1)

include hA

lemma Dl_pos : 0 < Dl R n := div_pos hA.hR (by positivity)

lemma sk_nonneg (k : ℕ) : 0 ≤ sk R n k := by
  have := Dl_pos hA n
  unfold sk; positivity

lemma sk_succ (k : ℕ) : sk R n (k + 1) = sk R n k + Dl R n := by
  unfold sk; push_cast; ring

lemma sk_top : sk R n (n + 1) = R := by
  unfold sk Dl
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

lemma sk_mono {j k : ℕ} (hjk : j ≤ k) : sk R n j ≤ sk R n k := by
  have := Dl_pos hA n
  unfold sk
  have : (j : ℝ) ≤ k := by exact_mod_cast hjk
  nlinarith

lemma Hk_zero_of {k : ℕ} (hk : n + 1 ≤ k) : Hk h R n k = 0 := by
  apply hA.van
  have := sk_mono hA n hk
  have t := sk_top hA n
  linarith

lemma Hk_anti {j k : ℕ} (hjk : j ≤ k) : Hk h R n k ≤ Hk h R n j :=
  hA.anti (Set.mem_Ici.2 (sk_nonneg hA n j)) (Set.mem_Ici.2 (sk_nonneg hA n k)) (sk_mono hA n hjk)

lemma Hk_nonneg (k : ℕ) : 0 ≤ Hk h R n k := by
  have := Hk_anti hA n (le_max_left k (n + 1))
  have h2 := Hk_zero_of hA n (le_max_right k (n + 1))
  linarith

lemma Bk_succ (k : ℕ) : Bk h R n (k + 1) * Dl R n = Hk h R n k - Hk h R n (k + 1) := by
  have := Dl_pos hA n
  unfold Bk
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
  field_simp

lemma Bk_nonneg (k : ℕ) : 0 ≤ Bk h R n k := by
  have := Dl_pos hA n
  cases k with
  | zero => simp [Bk]
  | succ k =>
    have h1 := Bk_succ hA n k
    have h2 := Hk_anti hA n (Nat.le_succ k)
    by_contra hneg
    push Not at hneg
    nlinarith

lemma Bk_zero_top : Bk h R n (n + 2) = 0 := by
  have h1 := Bk_succ hA n (n + 1)
  rw [Hk_zero_of hA n (le_refl _), Hk_zero_of hA n (Nat.le_succ _)] at h1
  have := Dl_pos hA n
  have : Bk h R n (n + 1 + 1) * Dl R n = 0 := by simpa using h1
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · linarith

lemma Bk_top : Bk h R n (n + 1) = (Hk h R n n - 0) / Dl R n := by
  unfold Bk
  simp [Hk_zero_of hA n (le_refl (n + 1))]

lemma Bk_one_le : Bk h R n 1 ≤ 1 := by
  have := Dl_pos hA n
  have h1 := Bk_succ hA n 0
  have h2 := hA.lip (sk R n 0) (sk R n 1) (sk_nonneg hA n 0) (sk_mono hA n (Nat.zero_le 1))
  have h3 : sk R n 1 - sk R n 0 = Dl R n := by rw [sk_succ hA n 0]; ring
  unfold Hk at h1
  by_contra hneg
  push Not at hneg
  nlinarith

lemma Bk_anti (k : ℕ) : Bk h R n (k + 1) ≤ Bk h R n k := by
  have hD := Dl_pos hA n
  cases k with
  | zero => simpa [Bk] using Bk_one_le hA n
  | succ k =>
    have e1 := Bk_succ hA n k
    have e2 := Bk_succ hA n (k + 1)
    -- convexity at s_k, s_{k+1}, s_{k+2}
    have hc := hA.conv.2 (Set.mem_Ici.2 (sk_nonneg hA n k)) (Set.mem_Ici.2 (sk_nonneg hA n (k + 2)))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have hs : (1/2 : ℝ) • sk R n k + (1/2 : ℝ) • sk R n (k + 2) = sk R n (k + 1) := by
      rw [sk_succ hA n (k + 1), sk_succ hA n k]; simp only [smul_eq_mul]; ring
    rw [hs] at hc
    simp only [smul_eq_mul] at hc
    unfold Hk at e1 e2
    by_contra hneg
    push Not at hneg
    have : (Bk h R n (k + 1 + 1) - Bk h R n (k + 1)) * Dl R n > 0 := by nlinarith
    nlinarith

lemma mk_nonneg (k : ℕ) : 0 ≤ mk h R n k := by
  unfold mk; linarith [Bk_anti hA n k]

-- the key telescoping identity
lemma T_identity (γ : ℝ) : ∀ d i : ℕ, i + d = n + 2 → 1 ≤ i →
    ∑ j ∈ Finset.Ico i (n + 2), mk h R n j * (sk R n j - γ) =
      Hk h R n i + Bk h R n i * (sk R n i - γ) := by
  intro d
  induction d with
  | zero =>
    intro i hi hi1
    have : i = n + 2 := by omega
    subst this
    simp [Hk_zero_of hA n (by omega : n + 1 ≤ n + 2), Bk_zero_top hA n]
  | succ d ih =>
    intro i hi hi1
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i < n + 2)]
    rw [ih (i + 1) (by omega) (by omega)]
    have e := Bk_succ hA n i
    have hs := sk_succ hA n i
    unfold mk
    rw [hs]
    linear_combination e

noncomputable def Xn (h : ℝ → ℝ) (R : ℝ) (n : ℕ) : CPair :=
  ⟨n + 2, fun j => mk h R n j * sk R n j, fun j => mk h R n j⟩

lemma sum_q : ∑ j : Fin (n + 2), mk h R n j = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => mk h R n j) (n + 2)]
  unfold mk
  rw [Finset.sum_range_sub' (fun k => Bk h R n k)]
  rw [Bk_zero_top hA n]
  simp [Bk]

lemma sum_p : ∑ j : Fin (n + 2), mk h R n j * sk R n j = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => mk h R n j * sk R n j) (n + 2)]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 2)]
  have h1 := T_identity hA n 0 (n + 1) 1 (by omega) le_rfl
  have e := Bk_succ hA n 0
  have hs1 : sk R n 1 = Dl R n := by rw [sk_succ hA n 0]; simp [sk]
  have hs0 : sk R n 0 = 0 := by simp [sk]
  simp only [sub_zero] at h1
  have hH0 : Hk h R n 0 = 1 := by simp only [Hk, hs0]; exact hA.h0
  have e' : Bk h R n 1 * Dl R n = Hk h R n 0 - Hk h R n 1 := e
  rw [hs0, mul_zero, zero_add, h1, hs1]
  linarith

lemma curve_eq (γ : ℝ) : (Xn h R n).curve γ = ∑ j ∈ Finset.range (n + 2),
    mk h R n j * max (sk R n j - γ) 0 := by
  unfold CPair.curve Xn
  simp only
  rw [Fin.sum_univ_eq_sum_range (fun j => max (mk h R n j * sk R n j - γ * mk h R n j) 0) (n + 2)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have := mk_nonneg hA n j
  rw [show mk h R n j * sk R n j - γ * mk h R n j = mk h R n j * (sk R n j - γ) by ring]
  rcases le_total (sk R n j - γ) 0 with h1 | h1
  · rw [max_eq_right h1, max_eq_right (by nlinarith)]; ring
  · rw [max_eq_left h1, max_eq_left (by positivity)]

lemma curve_close (γ : ℝ) (hγ : 0 ≤ γ) : |(Xn h R n).curve γ - h γ| ≤ Dl R n := by
  have hD := Dl_pos hA n
  rw [curve_eq hA]
  by_cases hR : R ≤ γ
  · rw [hA.van γ hR]
    have : ∑ j ∈ Finset.range (n + 2), mk h R n j * max (sk R n j - γ) 0 = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hj' : j ≤ n + 1 := by have := Finset.mem_range.1 hj; omega
      have := sk_mono hA n hj'
      have t := sk_top hA n
      rw [max_eq_right (by linarith)]; ring
    rw [this]; simpa using hD.le
  · push Not at hR
    set i := ⌊γ / Dl R n⌋₊ with hi
    have hq : 0 ≤ γ / Dl R n := div_nonneg hγ hD.le
    have hi1 : (i : ℝ) ≤ γ / Dl R n := Nat.floor_le hq
    have hi2 : γ / Dl R n < i + 1 := Nat.lt_floor_add_one _
    have hsi : sk R n i ≤ γ := by
      unfold sk; rwa [le_div_iff₀ hD] at hi1
    have hsi1 : γ < sk R n (i + 1) := by
      rw [sk_succ hA n i]; unfold sk; rw [div_lt_iff₀ hD] at hi2; linarith
    have hin : i ≤ n := by
      have : γ / Dl R n < (n : ℝ) + 1 := by
        rw [div_lt_iff₀ hD]; unfold Dl
        have : ((n:ℝ)+1) * (R/((n:ℝ)+1)) = R := by field_simp
        rw [this]; exact hR
      have : (i : ℝ) < n + 1 := lt_of_le_of_lt hi1 this
      have : i < n + 1 := by exact_mod_cast this
      omega
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun j => mk h R n j * max (sk R n j - γ) 0) (by omega : i + 1 ≤ n + 2)
    have hz : ∑ j ∈ Finset.range (i + 1), mk h R n j * max (sk R n j - γ) 0 = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hj' : j ≤ i := by have := Finset.mem_range.1 hj; omega
      have := sk_mono hA n hj'
      rw [max_eq_right (by linarith)]; ring
    have hT : ∑ j ∈ Finset.Ico (i + 1) (n + 2), mk h R n j * max (sk R n j - γ) 0 =
        Hk h R n (i + 1) + Bk h R n (i + 1) * (sk R n (i + 1) - γ) := by
      rw [← T_identity hA n γ (n + 2 - (i + 1)) (i + 1) (by omega) (by omega)]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj' : i + 1 ≤ j := (Finset.mem_Ico.1 hj).1
      have := sk_mono hA n hj'
      rw [max_eq_left (by linarith)]
    rw [hz, zero_add] at hsplit
    rw [← hsplit, hT]
    have e := Bk_succ hA n i
    have hl := hA.lip (sk R n i) (sk R n (i + 1)) (sk_nonneg hA n i) (sk_mono hA n (Nat.le_succ i))
    have hss := sk_succ hA n i
    have hb := Bk_nonneg hA n (i + 1)
    have h1 : h γ ≤ Hk h R n i := hA.anti (Set.mem_Ici.2 (sk_nonneg hA n i)) (Set.mem_Ici.2 hγ) hsi
    have h2 : Hk h R n (i + 1) ≤ h γ :=
      hA.anti (Set.mem_Ici.2 hγ) (Set.mem_Ici.2 (sk_nonneg hA n (i + 1))) hsi1.le
    have hp1 : 0 ≤ sk R n (i + 1) - γ := by linarith
    have hp2 : sk R n (i + 1) - γ ≤ Dl R n := by linarith
    have hp3 : Bk h R n (i + 1) * (sk R n (i + 1) - γ) ≤ Bk h R n (i + 1) * Dl R n :=
      mul_le_mul_of_nonneg_left hp2 hb
    have hp4 : 0 ≤ Bk h R n (i + 1) * (sk R n (i + 1) - γ) := mul_nonneg hb hp1
    unfold Hk at *
    rw [abs_le]; constructor <;> linarith

lemma exists_seq : ∃ Xs : ℕ → CPair, ApproxSeq h R Xs := by
  refine ⟨fun n => Xn h R n, fun n => ?_, ?_⟩
  · refine ⟨⟨fun j => mul_nonneg (mk_nonneg hA n j) (sk_nonneg hA n j), sum_p hA n⟩,
      ⟨fun j => mk_nonneg hA n j, sum_q hA n⟩, fun j => ?_⟩
    show mk h R n j * sk R n j ≤ R * mk h R n j
    have h1 := mk_nonneg hA n j
    have h2 : sk R n j ≤ R := by
      have := sk_mono hA n (by have hj : (j : ℕ) < n + 2 := j.2; omega : (j : ℕ) ≤ n + 1)
      have t := sk_top hA n
      linarith [this]
    nlinarith
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (R / ε)
    refine ⟨N, fun n hn γ hγ => ?_⟩
    refine (curve_close hA n γ hγ).trans ?_
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : R / ε < (n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hε] at h1
    unfold Dl
    rw [div_le_iff₀ (by positivity)]
    linarith

end approx

lemma cp_eq (X Y : CPair) (hYp : ∀ y, 0 ≤ Y.p y) (hYq : ∀ y, 0 ≤ Y.q y) (hXq : ∀ x, 0 ≤ X.q x)
    (γ : ℝ) (hγ : 0 ≤ γ) :
    cprodCl X.curve Y γ = ∑ y, ∑ x, max (X.p x * Y.p y - γ * (X.q x * Y.q y)) 0 := by
  unfold cprodCl
  refine Finset.sum_congr rfl (fun y _ => ?_)
  split_ifs with hy
  · unfold CPair.curve
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [mul_max_of_nonneg _ _ hy.le, mul_zero]
    congr 1
    field_simp
  · have : Y.p y = 0 := le_antisymm (not_lt.1 hy) (hYp y)
    refine (Finset.sum_eq_zero (fun x _ => ?_)).symm
    rw [this]
    exact max_eq_right (by nlinarith [mul_nonneg hγ (mul_nonneg (hXq x) (hYq y))])

lemma cp_symm (X Y : CPair) (hXp : ∀ y, 0 ≤ X.p y) (hXq : ∀ y, 0 ≤ X.q y)
    (hYp : ∀ y, 0 ≤ Y.p y) (hYq : ∀ y, 0 ≤ Y.q y) (γ : ℝ) (hγ : 0 ≤ γ) :
    cprodCl X.curve Y γ = cprodCl Y.curve X γ := by
  rw [cp_eq X Y hYp hYq hXq γ hγ, cp_eq Y X hXp hXq hYq γ hγ, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [mul_comm (X.p x), mul_comm (X.q x)]

lemma cp_bound (f g : ℝ → ℝ) (Y : CPair) (hYp : ∀ y, 0 ≤ Y.p y) (hYq : ∀ y, 0 ≤ Y.q y)
    (hs : ∑ y, Y.p y = 1) (γ : ℝ) (hγ : 0 ≤ γ) (δ : ℝ) (hfg : UnifClose f g δ) :
    |cprodCl f Y γ - cprodCl g Y γ| ≤ δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hfg 0 le_rfl)
  unfold cprodCl
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ x, |(if 0 < Y.p x then Y.p x * f (γ * Y.q x / Y.p x) else 0) -
        (if 0 < Y.p x then Y.p x * g (γ * Y.q x / Y.p x) else 0)|
      ≤ ∑ x, Y.p x * δ := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        split_ifs with hx
        · rw [← mul_sub, abs_mul, abs_of_nonneg hx.le]
          exact mul_le_mul_of_nonneg_left
            (hfg _ (div_nonneg (mul_nonneg hγ (hYq x)) hx.le)) hx.le
        · simpa using mul_nonneg (hYp x) hδ
    _ = δ := by rw [← Finset.sum_mul, hs, one_mul]

lemma prodLimit (h : ℝ → ℝ) (X : CPair) (hX : X.IsFin) (γ : ℝ) (hγ : 0 ≤ γ) :
    ProdLimit h X.curve γ (cprodCl h X γ) := by
  intro R S Xs Ys hXs hYs
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N1, hN1⟩ := hXs.2 (ε / 3) (by positivity)
  obtain ⟨N2, hN2⟩ := hYs.2 (ε / 3) (by positivity)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (le_trans (le_max_left _ _) hn)
  have h2 := hN2 n (le_trans (le_max_right _ _) hn)
  have xp := hXs.1 n
  have yp := hYs.1 n
  have a1 := cp_symm (Xs n) (Ys n) xp.1.1 xp.2.1.1 yp.1.1 yp.2.1.1 γ hγ
  have a2 := cp_bound (Ys n).curve X.curve (Xs n) xp.1.1 xp.2.1.1 xp.1.2 γ hγ _ h2
  have a3 := cp_symm X (Xs n) hX.1.1 hX.2.1.1 xp.1.1 xp.2.1.1 γ hγ
  have a4 := cp_bound (Xs n).curve h X hX.1.1 hX.2.1.1 hX.1.2 γ hγ _ h1
  rw [Real.dist_eq]
  rw [a3] at a2
  rw [a1]
  have := abs_sub_le (cprodCl (Ys n).curve (Xs n) γ) (cprodCl (Xs n).curve X γ) (cprodCl h X γ)
  linarith

lemma inLR_self (X : CPair) (hX : X.IsFin) : ∃ S : ℝ, X.InLR S := by
  refine ⟨∑ i, X.p i / X.q i, hX.1, hX.2.1, fun i => ?_⟩
  by_cases hq : X.q i = 0
  · simp [hq, hX.2.2 i hq]
  · have hqpos : 0 < X.q i := lt_of_le_of_ne (hX.2.1.1 i) (Ne.symm hq)
    have h1 : X.p i / X.q i ≤ ∑ j, X.p j / X.q j :=
      Finset.single_le_sum (f := fun j => X.p j / X.q j)
        (fun j _ => div_nonneg (hX.1.1 j) (hX.2.1.1 j)) (Finset.mem_univ i)
    rw [div_le_iff₀ hqpos] at h1
    linarith

lemma cprod_eq (h : ℝ → ℝ) (R : ℝ) (hA : Adm h R) (X : CPair) (hX : X.IsFin) (γ : ℝ)
    (hγ : 0 ≤ γ) : cprod h X.curve γ = cprodCl h X γ := by
  have hex : ∃ v, ProdLimit h X.curve γ v := ⟨_, prodLimit h X hX γ hγ⟩
  have hc : ProdLimit h X.curve γ hex.choose := hex.choose_spec
  have e : cprod h X.curve γ = hex.choose := by
    unfold cprod; exact dif_pos hex
  rw [e]
  obtain ⟨Xs, hXs⟩ := exists_seq hA
  obtain ⟨S, hS⟩ := inLR_self X hX
  have hY : ApproxSeq X.curve S (fun _ => X) :=
    ⟨fun _ => hS, fun ε hε => ⟨0, fun n _ γ _ => by simpa using hε.le⟩⟩
  exact tendsto_nhds_unique (hc R S Xs (fun _ => X) hXs hY)
    (prodLimit h X hX γ hγ R S Xs (fun _ => X) hXs hY)


section S3


variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma tr_re_nonneg (P Q : Matrix ι ι ℂ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) : 0 ≤ (P * Q).trace.re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ
  have h1 : (P * (star B * B)).trace = (B * P * Bᴴ).trace := by
    rw [star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have h2 : (B * P * Bᴴ).PosSemidef := (Matrix.nonneg_iff_posSemidef.1 hP).mul_mul_conjTranspose_same B
  rw [h1]
  exact (Complex.nonneg_iff.1 h2.trace_nonneg).1

/-- indicator projection -/
noncomputable def proj (N : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => if 0 < x then (1 : ℝ) else 0) N

lemma cont_fin (N : Matrix ι ι ℂ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ N) :=
  (Matrix.finite_real_spectrum (A := N)).continuousOn f

lemma proj_nonneg (N : Matrix ι ι ℂ) (hN : IsSelfAdjoint N) : 0 ≤ proj N := by
  unfold proj
  apply cfc_nonneg
  intro x _
  split_ifs <;> norm_num

lemma proj_le_one (N : Matrix ι ι ℂ) (hN : IsSelfAdjoint N) : proj N ≤ 1 := by
  unfold proj
  have := cfc_le_algebraMap (fun x : ℝ => if 0 < x then (1 : ℝ) else 0) 1 N
    (fun x _ => by split_ifs <;> norm_num) (cont_fin N _)
  simpa using this

lemma proj_mul (N : Matrix ι ι ℂ) (hN : IsSelfAdjoint N) : proj N * N = N⁺ := by
  unfold proj
  have hm := cfc_mul (fun x : ℝ => if 0 < x then (1 : ℝ) else 0) (id : ℝ → ℝ) N
    (cont_fin N _) (cont_fin N _)
  rw [cfc_id ℝ N] at hm
  rw [← hm, ← posPart_cfc]
  apply cfc_congr
  intro x _
  by_cases hx : 0 < x
  · simp [hx, hx.le]
  · simp [hx, le_of_not_gt hx]


end S3

section S4
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma var_le (N : Matrix ι ι ℂ) (hN : IsSelfAdjoint N) (Λ : Matrix ι ι ℂ) (h0 : 0 ≤ Λ)
    (h1 : Λ ≤ 1) : (Λ * N).trace.re ≤ (N⁺).trace.re := by
  have e : N = N⁺ - N⁻ := (CFC.posPart_sub_negPart N hN).symm
  have a1 := tr_re_nonneg (1 - Λ) (N⁺) (sub_nonneg.2 h1) (CFC.posPart_nonneg N)
  have a2 := tr_re_nonneg Λ (N⁻) h0 (CFC.negPart_nonneg N)
  have : (Λ * N).trace = (Λ * N⁺).trace - (Λ * N⁻).trace := by
    conv_lhs => rw [e]
    rw [Matrix.mul_sub, trace_sub]
  rw [this, Complex.sub_re]
  rw [Matrix.sub_mul, trace_sub, Matrix.one_mul, Complex.sub_re] at a1
  linarith

lemma var_eq (N : Matrix ι ι ℂ) (hN : IsSelfAdjoint N) :
    ((proj N) * N).trace.re = (N⁺).trace.re := by
  rw [proj_mul N hN]

def IsEff (Λ : Matrix ι ι ℂ) : Prop := 0 ≤ Λ ∧ Λ ≤ 1

lemma saN (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (s : ℝ) :
    IsSelfAdjoint (ρ - (s : ℂ) • σ) := by
  have h1 : IsSelfAdjoint ρ := hρ.isHermitian
  have h2 : IsSelfAdjoint σ := hσ.isHermitian
  exact h1.sub (IsSelfAdjoint.smul (by unfold IsSelfAdjoint; rw [Complex.star_def]; exact Complex.conj_ofReal s) h2)

lemma lin (ρ σ Λ : Matrix ι ι ℂ) (s : ℝ) :
    (Λ * (ρ - (s : ℂ) • σ)).trace.re = (Λ * ρ).trace.re - s * (Λ * σ).trace.re := by
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, Matrix.mul_smul, trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

structure QOK (A : Pair) : Prop where
  rho : A.ρ.PosSemidef
  sig : A.σ.PosSemidef
  trr : A.ρ.trace = 1
  trs : A.σ.trace = 1

lemma hockey_ge (A : Pair) (hA : QOK A) (s : ℝ) (Λ : Matrix A.ι A.ι ℂ) (hΛ : IsEff Λ) :
    (Λ * A.ρ).trace.re - s * (Λ * A.σ).trace.re ≤ A.hockey s := by
  rw [← lin, hockey_eq]
  exact var_le _ (saN _ _ hA.rho hA.sig s) Λ hΛ.1 hΛ.2

lemma hockey_ex (A : Pair) (hA : QOK A) (s : ℝ) :
    ∃ Λ : Matrix A.ι A.ι ℂ, IsEff Λ ∧
      (Λ * A.ρ).trace.re - s * (Λ * A.σ).trace.re = A.hockey s := by
  refine ⟨proj (A.ρ - (s : ℂ) • A.σ), ⟨proj_nonneg _ (saN _ _ hA.rho hA.sig s),
    proj_le_one _ (saN _ _ hA.rho hA.sig s)⟩, ?_⟩
  rw [← lin, hockey_eq]
  exact var_eq _ (saN _ _ hA.rho hA.sig s)

lemma tr_le_one (A : Pair) (hA : QOK A) (Λ : Matrix A.ι A.ι ℂ) (hΛ : IsEff Λ) :
    0 ≤ (Λ * A.σ).trace.re ∧ (Λ * A.σ).trace.re ≤ 1 := by
  refine ⟨tr_re_nonneg _ _ hΛ.1 (Matrix.nonneg_iff_posSemidef.2 hA.sig), ?_⟩
  have := tr_re_nonneg (1 - Λ) A.σ (sub_nonneg.2 hΛ.2) (Matrix.nonneg_iff_posSemidef.2 hA.sig)
  rw [Matrix.sub_mul, trace_sub, Matrix.one_mul, Complex.sub_re, hA.trs] at this
  simp at this
  linarith

lemma hockey_zero (A : Pair) (hA : QOK A) : A.hockey 0 = 1 := by
  rw [hockey_eq]
  simp only [Complex.ofReal_zero, zero_smul, sub_zero]
  rw [(CFC.posPart_eq_self A.ρ).2 (Matrix.nonneg_iff_posSemidef.2 hA.rho), hA.trr]
  simp

lemma hockey_van (A : Pair) (hA : QOK A) (R : ℝ) (hR : A.ρ ≤ (R : ℂ) • A.σ) (s : ℝ) (hs : R ≤ s) :
    A.hockey s = 0 := by
  rw [hockey_eq]
  have : (A.ρ - (s : ℂ) • A.σ)⁺ = 0 := by
    rw [CFC.posPart_eq_zero_iff _ (saN _ _ hA.rho hA.sig s)]
    have h1 : ((s : ℂ) - R) • A.σ ≥ 0 := by
      have : ((s : ℂ) - R) = ((s - R : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.coe_smul]
      exact smul_nonneg (by linarith) (Matrix.nonneg_iff_posSemidef.2 hA.sig)
    have : A.ρ - (s : ℂ) • A.σ = (A.ρ - (R : ℂ) • A.σ) - ((s : ℂ) - R) • A.σ := by
      rw [sub_smul]; abel
    rw [this]
    have h2 : A.ρ - (R : ℂ) • A.σ ≤ 0 := sub_nonpos.2 hR
    exact sub_nonpos.2 (h2.trans h1)
  rw [this]; simp

lemma adm_hockey (A : Pair) (hA : QOK A) (R : ℝ) (hR0 : 0 < R) (hR : A.ρ ≤ (R : ℂ) • A.σ) :
    Adm A.hockey R := by
  refine ⟨hR0, hockey_zero A hA, ?_, ?_, ?_, fun s hs => hockey_van A hA R hR s hs⟩
  · intro x hx y hy hxy
    obtain ⟨Λ, hΛ, hE⟩ := hockey_ex A hA y
    have h1 := hockey_ge A hA x Λ hΛ
    have h2 := tr_le_one A hA Λ hΛ
    have : 0 ≤ (y - x) * (Λ * A.σ).trace.re := mul_nonneg (by linarith) h2.1
    linarith
  · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    obtain ⟨Λ, hΛ, hE⟩ := hockey_ex A hA (a • x + b • y)
    have h1 := hockey_ge A hA x Λ hΛ
    have h2 := hockey_ge A hA y Λ hΛ
    simp only [smul_eq_mul] at hE ⊢
    have e : (Λ * A.ρ).trace.re - (a * x + b * y) * (Λ * A.σ).trace.re =
        a * ((Λ * A.ρ).trace.re - x * (Λ * A.σ).trace.re) +
        b * ((Λ * A.ρ).trace.re - y * (Λ * A.σ).trace.re) := by
      have : (Λ * A.ρ).trace.re = (a + b) * (Λ * A.ρ).trace.re := by rw [hab, one_mul]
      nlinarith [this]
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  · intro a b ha hab
    obtain ⟨Λ, hΛ, hE⟩ := hockey_ex A hA a
    have h1 := hockey_ge A hA b Λ hΛ
    have h2 := tr_le_one A hA Λ hΛ
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 h2.2)]

lemma proj_idem (N : Matrix ι ι ℂ) : proj N * proj N = proj N := by
  unfold proj
  rw [← cfc_mul _ _ N (cont_fin N _) (cont_fin N _)]
  apply cfc_congr
  intro x _
  by_cases hx : 0 < x <;> simp [hx]

lemma proj_sa (N : Matrix ι ι ℂ) : IsSelfAdjoint (proj N) := cfc_predicate _ _

lemma le_trace (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) : ρ ≤ (ρ.trace.re) • (1 : Matrix ι ι ℂ) := by
  have hH := hρ.isHermitian
  have h1 := cfc_le_algebraMap (fun x : ℝ => x) (ρ.trace.re) ρ ?_ (cont_fin ρ _)
  · rw [cfc_id' ℝ ρ] at h1
    simpa [Algebra.algebraMap_eq_smul_one] using h1
  · intro x hx
    rw [hH.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [hH.trace_eq_sum_eigenvalues]
    simp only [Complex.re_sum, RCLike.ofReal_re]
    exact Finset.single_le_sum (f := fun j => hH.eigenvalues j)
      (fun j _ => hρ.eigenvalues_nonneg j) (Finset.mem_univ i)

lemma proj_le_smul (σ : Matrix ι ι ℂ) (hσ : σ.PosSemidef) :
    ∃ r : ℝ, 0 ≤ r ∧ proj σ ≤ r • σ := by
  have hH := hσ.isHermitian
  refine ⟨∑ i, (hH.eigenvalues i)⁻¹, Finset.sum_nonneg (fun i _ => inv_nonneg.2 (hσ.eigenvalues_nonneg i)), ?_⟩
  set r := ∑ i, (hH.eigenvalues i)⁻¹ with hr
  have h0 : 0 ≤ cfc (fun x : ℝ => r * x - (if 0 < x then (1 : ℝ) else 0)) σ := by
    apply cfc_nonneg
    intro x hx
    rw [hH.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    have hi := hσ.eigenvalues_nonneg i
    by_cases hp : 0 < hH.eigenvalues i
    · have : (hH.eigenvalues i)⁻¹ ≤ r :=
        Finset.single_le_sum (f := fun j => (hH.eigenvalues j)⁻¹)
          (fun j _ => inv_nonneg.2 (hσ.eigenvalues_nonneg j)) (Finset.mem_univ i)
      rw [inv_le_iff_one_le_mul₀ hp] at this
      simp only [hp, if_true]; linarith
    · have : hH.eigenvalues i = 0 := le_antisymm (not_lt.1 hp) hi
      simp [this]
  have e : cfc (fun x : ℝ => r * x - (if 0 < x then (1 : ℝ) else 0)) σ = r • σ - proj σ := by
    unfold proj
    rw [cfc_sub _ _ σ (cont_fin σ _) (cont_fin σ _), cfc_const_mul r (fun x => x) σ (cont_fin σ _),
      cfc_id' ℝ σ]
  rw [e] at h0
  exact sub_nonneg.1 h0

lemma supp_bound (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hs : SuppLE ρ σ) : ∃ R : ℝ, 0 < R ∧ ρ ≤ (R : ℂ) • σ := by
  have hσs : IsSelfAdjoint σ := hσ.isHermitian
  have hσn : 0 ≤ σ := Matrix.nonneg_iff_posSemidef.2 hσ
  have hPσ : proj σ * σ = σ := by rw [proj_mul σ hσs]; exact (CFC.posPart_eq_self σ).2 hσn
  have hPρ : proj σ * ρ = ρ := by
    rw [Matrix.ext_iff_mulVec]
    intro v
    rw [← Matrix.mulVec_mulVec]
    obtain ⟨w, hw⟩ := hs ⟨v, rfl⟩
    have hw' : σ *ᵥ w = ρ *ᵥ v := hw
    rw [← hw', Matrix.mulVec_mulVec, hPσ]
  have hPh : (proj σ)ᴴ = proj σ := by
    have := (proj_sa σ).star_eq
    rwa [star_eq_conjTranspose] at this
  have hρP : ρ * proj σ = ρ := by
    have := congrArg Matrix.conjTranspose hPρ
    rwa [Matrix.conjTranspose_mul, hPh, hρ.isHermitian.eq] at this
  have hρPP : proj σ * ρ * (proj σ)ᴴ = ρ := by rw [hPh, hPρ, hρP]
  obtain ⟨r, hr0, hr⟩ := proj_le_smul σ hσ
  set c := ρ.trace.re with hc
  have hc0 : 0 ≤ c := (Complex.nonneg_iff.1 hρ.trace_nonneg).1
  have h1 : 0 ≤ c • (1 : Matrix ι ι ℂ) - ρ := sub_nonneg.2 (le_trace ρ hρ)
  have h2 := (Matrix.nonneg_iff_posSemidef.1 h1).mul_mul_conjTranspose_same (proj σ)
  rw [Matrix.mul_sub, Matrix.sub_mul, hρPP, hPh, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    proj_idem] at h2
  have h3 : ρ ≤ c • proj σ := sub_nonneg.1 (Matrix.nonneg_iff_posSemidef.2 h2)
  have h4 : c • proj σ ≤ c • (r • σ) := smul_le_smul_of_nonneg_left hr hc0
  have h5 : c • (r • σ) ≤ (c * r + 1) • σ := by
    rw [smul_smul]
    have : 0 ≤ (c * r + 1) • σ - (c * r) • σ := by
      rw [← sub_smul]; simpa using hσn
    exact sub_nonneg.1 this
  refine ⟨c * r + 1, by positivity, ?_⟩
  rw [Complex.coe_smul]
  exact h3.trans (h4.trans h5)

lemma main (A : Pair) (hA : A.IsQ) (X : CPair) (hX : X.IsFin) (γ : ℝ) (hγ : 0 ≤ γ) :
    (A.tensor X.toPair).hockey γ = cprodCl A.hockey X γ ∧
      cprod A.hockey X.curve γ = (A.tensor X.toPair).hockey γ := by
  have hQ : QOK A := ⟨hA.1.1.1, hA.1.2.1, hA.1.1.2, hA.1.2.2⟩
  obtain ⟨R, hR0, hR⟩ := supp_bound A.ρ A.σ hQ.rho hQ.sig hA.2
  have hadm := adm_hockey A hQ R hR0 hR
  have h1 : (A.tensor X.toPair).hockey γ = cprodCl A.hockey X γ :=
    tensor_hockey A hA.1 X hX.1.1 hX.2.1.1 γ hγ
  exact ⟨h1, by rw [cprod_eq A.hockey R hadm X hX γ hγ, h1]⟩

end S4

end E32
end CatalyticLorenzRE
end E32file

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

namespace CatalyticLorenzRE
namespace E35

lemma triv_nonneg (x : ℝ) : 0 ≤ trivCurve x := le_max_right _ _

lemma adm_low (h : ℝ → ℝ) (R : ℝ) (hA : E32.Adm h R) (γ : ℝ) (hγ : 0 ≤ γ) :
    trivCurve γ ≤ h γ := by
  have h0 : 0 ≤ h γ := by
    have := hA.anti (Set.mem_Ici.2 hγ)
      (Set.mem_Ici.2 (le_trans hγ (le_max_left γ R) : (0:ℝ) ≤ max γ R)) (le_max_left γ R)
    rw [hA.van _ (le_max_right γ R)] at this; exact this
  have h1 := hA.lip 0 γ le_rfl hγ
  rw [hA.h0] at h1
  unfold trivCurve
  exact max_le (by linarith) h0

lemma adm_up (h : ℝ → ℝ) (R : ℝ) (hA : E32.Adm h R) (γ : ℝ) (hγ : 0 ≤ γ) :
    h γ ≤ trivCurve (1 / R * γ) := by
  by_cases hR : R ≤ γ
  · rw [hA.van γ hR]; exact triv_nonneg _
  · push Not at hR
    have hR0 := hA.hR
    have hb : γ / R ≤ 1 := (div_le_one hR0).2 hR.le
    have hc := hA.conv.2 (Set.mem_Ici.2 (le_refl (0:ℝ))) (Set.mem_Ici.2 hR0.le)
      (show (0:ℝ) ≤ 1 - γ / R by linarith) (div_nonneg hγ hR0.le) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at hc
    rw [show γ / R * R = γ by field_simp, hA.h0, hA.van R le_rfl] at hc
    unfold trivCurve
    refine le_trans ?_ (le_max_left _ _)
    have : 1 / R * γ = γ / R := by ring
    rw [this]; linarith

lemma adm_of_Q (A : Pair) (hA : A.IsQ) : ∃ R : ℝ, E32.Adm A.hockey R := by
  have hQ : E32.QOK A := ⟨hA.1.1.1, hA.1.2.1, hA.1.1.2, hA.1.2.2⟩
  obtain ⟨R, hR0, hR⟩ := E32.supp_bound A.ρ A.σ hQ.rho hQ.sig hA.2
  exact ⟨R, E32.adm_hockey A hQ R hR0 hR⟩


lemma toPair_state (Z : CPair) (hZ : Z.IsFin) : Z.toPair.IsState := by
  have f : ∀ v : Fin Z.n → ℝ, (∀ i, 0 ≤ v i) → ∑ i, v i = 1 →
      IsDensity (diagonal (fun i => (v i : ℂ))) := by
    intro v h0 h1
    refine ⟨?_, ?_⟩
    · rw [Matrix.posSemidef_diagonal_iff]
      intro i
      rw [Complex.nonneg_iff]; simp [h0 i]
    · rw [Matrix.trace_diagonal]
      exact_mod_cast h1
  exact ⟨f _ hZ.1.1 hZ.1.2, f _ hZ.2.1.1 hZ.2.1.2⟩

lemma qok_of_state (A : Pair) (hA : A.IsState) : E32.QOK A :=
  ⟨hA.1.1, hA.2.1, hA.1.2, hA.2.2⟩

lemma isEff_iff {ι : Type} [Fintype ι] [DecidableEq ι] (Λ : Matrix ι ι ℂ) :
    Pair.IsEffect Λ ↔ E32.IsEff Λ := by
  unfold Pair.IsEffect E32.IsEff
  rw [← Matrix.nonneg_iff_posSemidef, ← Matrix.nonneg_iff_posSemidef, sub_nonneg]

lemma pguess_eq (A : Pair) (hQ : E32.QOK A) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    A.pguess t = (1 - t) + t * A.hockey ((1 - t) / t) := by
  set s := (1 - t) / t with hs
  have hts : t * s = 1 - t := by rw [hs]; field_simp
  have hval : ∀ Λ : Matrix A.ι A.ι ℂ,
      t * (Λ * A.ρ).trace.re + (1 - t) * ((1 - Λ) * A.σ).trace.re =
        (1 - t) + t * ((Λ * A.ρ).trace.re - s * (Λ * A.σ).trace.re) := by
    intro Λ
    have : ((1 - Λ) * A.σ).trace.re = 1 - (Λ * A.σ).trace.re := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hQ.trs]; simp
    rw [this]
    have : t * (s * (Λ * A.σ).trace.re) = (1 - t) * (Λ * A.σ).trace.re := by
      rw [← mul_assoc, hts]
    nlinarith [this]
  unfold Pair.pguess
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨Λ, hΛ, hE⟩ := E32.hockey_ex A hQ s
    refine ⟨Λ, (isEff_iff Λ).2 hΛ, ?_⟩
    rw [hval, hE]
  · rintro v ⟨Λ, hΛ, rfl⟩
    rw [hval]
    have := E32.hockey_ge A hQ s Λ ((isEff_iff Λ).1 hΛ)
    nlinarith [this]

lemma hockey_le_of_lorenz (A B : Pair) (hA : A.IsState) (hB : B.IsState) (h : LorenzGE A B)
    (γ : ℝ) (hγ : 0 ≤ γ) : B.hockey γ ≤ A.hockey γ := by
  set t : ℝ := 1 / (1 + γ) with ht
  have h1 : 0 < 1 + γ := by linarith
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one h1]; linarith
  have hs : (1 - t) / t = γ := by
    rw [ht]; field_simp; ring
  have := h t ⟨ht0.le, ht1⟩
  rw [pguess_eq A (qok_of_state A hA) t ht0 ht1, pguess_eq B (qok_of_state B hB) t ht0 ht1, hs] at this
  nlinarith [this]

lemma isFin_of_InLR (R : ℝ) (X : CPair) (hX : X.InLR R) : X.IsFin := by
  refine ⟨hX.1, hX.2.1, fun i hq => ?_⟩
  have h1 := hX.2.2 i
  rw [hq, mul_zero] at h1
  exact le_antisymm h1 (hX.1.1 i)

lemma adm_of_InLR (R : ℝ) (hR : 1 ≤ R) (X : CPair) (hX : X.InLR R) : E32.Adm X.curve R := by
  have hF := isFin_of_InLR R X hX
  have hQ := qok_of_state _ (toPair_state X hF)
  have hle : X.toPair.ρ ≤ (R : ℂ) • X.toPair.σ := by
    have h0 : (0 : Matrix (Fin X.n) (Fin X.n) ℂ) ≤ diagonal (fun i => ((R * X.q i - X.p i : ℝ) : ℂ)) :=
      diag_nonneg _ (fun i => by linarith [hX.2.2 i])
    have e : (diagonal (fun i => ((R * X.q i - X.p i : ℝ) : ℂ)) : Matrix (Fin X.n) (Fin X.n) ℂ) =
        (R : ℂ) • (diagonal (fun i => (X.q i : ℂ)) : Matrix (Fin X.n) (Fin X.n) ℂ) -
          diagonal (fun i => (X.p i : ℂ)) := by
      ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [diagonal_apply, h]
    rw [e] at h0
    exact sub_nonneg.1 h0
  have := E32.adm_hockey X.toPair hQ R (by linarith) hle
  have hc : X.toPair.hockey = X.curve := funext (hockey_toPair X)
  rwa [hc] at this

lemma adm_mono (h : ℝ → ℝ) (R R' : ℝ) (hA : E32.Adm h R) (hRR : R ≤ R') : E32.Adm h R' :=
  ⟨by linarith [hA.hR], hA.h0, hA.anti, hA.conv, hA.lip, fun s hs => hA.van s (hRR.trans hs)⟩

lemma adm_of_Q1 (A : Pair) (hA : A.IsQ) : ∃ R : ℝ, 1 ≤ R ∧ E32.Adm A.hockey R := by
  obtain ⟨R, hR⟩ := adm_of_Q A hA
  exact ⟨max R 1, le_max_right _ _, adm_mono _ R _ hR (le_max_left _ _)⟩

end E35
end CatalyticLorenzRE


namespace CatalyticLorenzRE
namespace E20

open E32

lemma xn_interp (h : ℝ → ℝ) (R : ℝ) (hA : Adm h R) (n : ℕ) (γ : ℝ) (hγ : 0 ≤ γ) (hR : γ < R) :
    ∃ i : ℕ, i ≤ n ∧ sk R n i ≤ γ ∧ γ < sk R n (i + 1) ∧
      (Xn h R n).curve γ = Hk h R n (i + 1) + Bk h R n (i + 1) * (sk R n (i + 1) - γ) := by
  have hD := Dl_pos hA n
  rw [curve_eq hA]
  set i := ⌊γ / Dl R n⌋₊ with hi
  have hq : 0 ≤ γ / Dl R n := div_nonneg hγ hD.le
  have hi1 : (i : ℝ) ≤ γ / Dl R n := Nat.floor_le hq
  have hi2 : γ / Dl R n < i + 1 := Nat.lt_floor_add_one _
  have hsi : sk R n i ≤ γ := by
    unfold sk; rwa [le_div_iff₀ hD] at hi1
  have hsi1 : γ < sk R n (i + 1) := by
    rw [sk_succ hA n i]; unfold sk; rw [div_lt_iff₀ hD] at hi2; linarith
  have hin : i ≤ n := by
    have : γ / Dl R n < (n : ℝ) + 1 := by
      rw [div_lt_iff₀ hD]; unfold Dl
      have : ((n:ℝ) + 1) * (R/((n:ℝ)+1)) = R := by field_simp
      rw [this]; exact hR
    have : (i : ℝ) < n + 1 := lt_of_le_of_lt hi1 this
    have : i < n + 1 := by exact_mod_cast this
    omega
  refine ⟨i, hin, hsi, hsi1, ?_⟩
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun j => mk h R n j * max (sk R n j - γ) 0) (by omega : i + 1 ≤ n + 2)
  have hz : ∑ j ∈ Finset.range (i + 1), mk h R n j * max (sk R n j - γ) 0 = 0 := by
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hj' : j ≤ i := by have := Finset.mem_range.1 hj; omega
    have := sk_mono hA n hj'
    rw [max_eq_right (by linarith)]; ring
  have hT : ∑ j ∈ Finset.Ico (i + 1) (n + 2), mk h R n j * max (sk R n j - γ) 0 =
      Hk h R n (i + 1) + Bk h R n (i + 1) * (sk R n (i + 1) - γ) := by
    rw [← T_identity hA n γ (n + 2 - (i + 1)) (i + 1) (by omega) (by omega)]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : i + 1 ≤ j := (Finset.mem_Ico.1 hj).1
    have := sk_mono hA n hj'
    rw [max_eq_left (by linarith)]
  rw [hz, zero_add] at hsplit
  rw [← hsplit, hT]

lemma xn_zero (h : ℝ → ℝ) (R : ℝ) (hA : Adm h R) (n : ℕ) (γ : ℝ) (hR : R ≤ γ) :
    (Xn h R n).curve γ = 0 := by
  have hD := Dl_pos hA n
  rw [curve_eq hA]
  refine Finset.sum_eq_zero (fun j hj => ?_)
  have hj' : j ≤ n + 1 := by have := Finset.mem_range.1 hj; omega
  have := sk_mono hA n hj'
  have t := sk_top hA n
  rw [max_eq_right (by linarith)]; ring

/-- the chord interpolant lies above a convex curve -/
lemma xn_ge (h : ℝ → ℝ) (R : ℝ) (hA : Adm h R) (n : ℕ) (γ : ℝ) (hγ : 0 ≤ γ) :
    h γ ≤ (Xn h R n).curve γ := by
  have hD := Dl_pos hA n
  by_cases hR : R ≤ γ
  · rw [xn_zero h R hA n γ hR, hA.van γ hR]
  · push Not at hR
    obtain ⟨i, hin, hsi, hsi1, hc⟩ := xn_interp h R hA n γ hγ hR
    rw [hc]
    have e := Bk_succ hA n i
    have hss := sk_succ hA n i
    have hB : Bk h R n (i + 1) = (Hk h R n i - Hk h R n (i + 1)) / Dl R n := by
      field_simp; linarith
    have hlam0 : 0 ≤ (sk R n (i + 1) - γ) / Dl R n := div_nonneg (by linarith) hD.le
    have hlam1 : (sk R n (i + 1) - γ) / Dl R n ≤ 1 := by
      rw [div_le_one hD]; linarith
    have hcv := hA.conv.2 (Set.mem_Ici.2 (sk_nonneg hA n i)) (Set.mem_Ici.2 (sk_nonneg hA n (i + 1)))
      hlam0 (show 0 ≤ 1 - (sk R n (i + 1) - γ) / Dl R n by linarith) (by ring)
    have hpt : ((sk R n (i + 1) - γ) / Dl R n) • sk R n i +
        (1 - (sk R n (i + 1) - γ) / Dl R n) • sk R n (i + 1) = γ := by
      simp only [smul_eq_mul]
      have hl : (sk R n (i + 1) - γ) / Dl R n * Dl R n = sk R n (i + 1) - γ := div_mul_cancel₀ _ hD.ne'
      linear_combination (-1) * hl + (-((sk R n (i + 1) - γ) / Dl R n)) * hss
    rw [hpt] at hcv
    simp only [smul_eq_mul] at hcv
    have : Bk h R n (i + 1) * (sk R n (i + 1) - γ) =
        (sk R n (i + 1) - γ) / Dl R n * (Hk h R n i - Hk h R n (i + 1)) := by
      rw [hB]; ring
    rw [this]
    unfold Hk at *
    nlinarith [hcv]

lemma xn_le (h : ℝ → ℝ) (R : ℝ) (hA : Adm h R) (n : ℕ) (γ : ℝ) (hγ : 0 ≤ γ) :
    (Xn h R n).curve γ ≤ h γ + Dl R n := by
  have := curve_close hA n γ hγ
  rw [abs_le] at this
  linarith

lemma xn_inLR (h : ℝ → ℝ) (R : ℝ) (hA : Adm h R) (n : ℕ) : (Xn h R n).InLR R := by
  refine ⟨⟨fun j => mul_nonneg (mk_nonneg hA n j) (sk_nonneg hA n j), sum_p hA n⟩,
      ⟨fun j => mk_nonneg hA n j, sum_q hA n⟩, fun j => ?_⟩
  show mk h R n j * sk R n j ≤ R * mk h R n j
  have h1 := mk_nonneg hA n j
  have h2 : sk R n j ≤ R := by
    have := sk_mono hA n (by have hj : (j : ℕ) < n + 2 := j.2; omega : (j : ℕ) ≤ n + 1)
    have t := sk_top hA n
    linarith [this]
  nlinarith

/-- upper classical approximation -/
lemma upper_approx (h : ℝ → ℝ) (R : ℝ) (hA : Adm h R) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y : CPair, Y.InLR R ∧ ∀ γ : ℝ, 0 ≤ γ → h γ ≤ Y.curve γ ∧ Y.curve γ ≤ h γ + ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (R / ε)
  refine ⟨Xn h R N, xn_inLR h R hA N, fun γ hγ => ⟨xn_ge h R hA N γ hγ, ?_⟩⟩
  refine (xn_le h R hA N γ hγ).trans ?_
  have h1 : R / ε < (N : ℝ) + 1 := by linarith
  rw [div_lt_iff₀ hε] at h1
  have : Dl R N ≤ ε := by
    unfold Dl
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

end E20
end CatalyticLorenzRE

namespace CatalyticLorenzRE
namespace E20

open E32

lemma triv_lip (a b : ℝ) (hab : a ≤ b) : trivCurve a - trivCurve b ≤ b - a := by
  unfold trivCurve
  rcases max_cases (1 - a) 0 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases max_cases (1 - b) 0 with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith

lemma triv_anti (a b : ℝ) (hab : a ≤ b) : trivCurve b ≤ trivCurve a := by
  unfold trivCurve
  exact max_le_max (by linarith) le_rfl

lemma triv_convex : ConvexOn ℝ (Set.Ici (0:ℝ)) trivCurve := by
  have h1 : ConvexOn ℝ (Set.Ici (0:ℝ)) (fun x : ℝ => 1 - x) := by
    refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this
    nlinarith
  have h2 : ConvexOn ℝ (Set.Ici (0:ℝ)) (fun _ : ℝ => (0:ℝ)) := convexOn_const 0 (convex_Ici 0)
  exact h1.sup h2

lemma adm_shift (y : ℝ → ℝ) (R : ℝ) (hA : Adm y R) (hR1 : 1 ≤ R) (c : ℝ) (hc : 0 ≤ c) :
    Adm (fun x => max (y x - c) (trivCurve x)) R where
  hR := hA.hR
  h0 := by
    simp only [hA.h0]
    have : trivCurve 0 = 1 := by simp [trivCurve]
    rw [this]; exact max_eq_right (by linarith)
  anti := by
    intro a ha b hb hab
    exact max_le_max (by linarith [hA.anti ha hb hab]) (triv_anti a b hab)
  conv := by
    have h1 : ConvexOn ℝ (Set.Ici (0:ℝ)) (fun x => y x - c) := by
      have e : (fun x => y x - c) = y + fun _ => -c := by
        funext x; simp [sub_eq_add_neg]
      rw [e]
      exact hA.conv.add (convexOn_const (-c) (convex_Ici (0:ℝ)))
    exact h1.sup triv_convex
  lip := by
    intro a b ha hab
    have h1 := hA.lip a b ha hab
    have h2 := triv_lip a b hab
    rcases max_cases (y a - c) (trivCurve a) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
      rcases max_cases (y b - c) (trivCurve b) with ⟨h4, _⟩ | ⟨h4, _⟩ <;> linarith
  van := by
    intro s hs
    have h1 := hA.van s hs
    have h2 : trivCurve s = 0 := by
      unfold trivCurve
      exact max_eq_right (by linarith)
    simp only [h1, h2]
    exact max_eq_right (by linarith)

lemma key_real (ya yb yg ea eb eg a b η γ l : ℝ) (hη : 0 < η) (hb : b = a + η)
    (hag : a ≤ γ) (hgb : γ ≤ b) (hl : l * η = b - γ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hyba : yb ≤ ya) (hlip : ya - yb ≤ η) (hygb : yb ≤ yg) (hyga : ya - (γ - a) ≤ yg)
    (heg : eg = l * ea + (1 - l) * eb) (hea : ea ≤ ya) (heb : eb ≤ yb) (hegy : eg ≤ yg) :
    l * max (ya - η) ea + (1 - l) * max (yb - η) eb ≤ yg := by
  have hga : γ - a = (1 - l) * η := by nlinarith
  have p1 : 0 ≤ l * (η - (ya - yb)) := mul_nonneg hl0 (by linarith)
  have p2 : 0 ≤ (1 - l) * (ya - yb) := mul_nonneg (by linarith) (by linarith)
  have p3 : 0 ≤ l * (ya - ea) := mul_nonneg hl0 (by linarith)
  have p4 : 0 ≤ (1 - l) * (yb - eb) := mul_nonneg (by linarith) (by linarith)
  have p5 : 0 ≤ l * (yb - (ya - η)) := mul_nonneg hl0 (by linarith)
  have p6 : 0 ≤ (1 - l) * η := mul_nonneg (by linarith) hη.le
  have p7 : 0 ≤ (1 - l) * (ya - yb) := p2
  have p8 : 0 ≤ l * η := mul_nonneg hl0 hη.le
  rcases max_cases (ya - η) ea with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
    rcases max_cases (yb - η) eb with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
    rw [h3, h4] <;> nlinarith

end E20
end CatalyticLorenzRE

namespace CatalyticLorenzRE
namespace E20

open E32

/-- chord interpolant of `max (y - η) e` on a grid containing the node `1` lies below `y`. -/
lemma lower_le (y : ℝ → ℝ) (M : ℕ) (hA : Adm y (M : ℝ)) (hM : 1 ≤ M) (N : ℕ) (hN : 1 ≤ N)
    (n : ℕ) (hn : (n : ℝ) + 1 = (M : ℝ) * N)
    (hh : Adm (fun x => max (y x - 1 / (N : ℝ)) (trivCurve x)) (M : ℝ)) (γ : ℝ) (hγ : 0 ≤ γ) :
    (Xn (fun x => max (y x - 1 / (N : ℝ)) (trivCurve x)) (M : ℝ) n).curve γ ≤ y γ := by
  set h' : ℝ → ℝ := fun x => max (y x - 1 / (N : ℝ)) (trivCurve x) with hh'
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hDl : Dl (M : ℝ) n = 1 / (N : ℝ) := by
    unfold Dl; rw [hn]; field_simp
  by_cases hR : (M : ℝ) ≤ γ
  · rw [xn_zero h' _ hh n γ hR, hA.van γ hR]
  · push Not at hR
    obtain ⟨i, hin, hsi, hsi1, hc⟩ := xn_interp h' _ hh n γ hγ hR
    rw [hc]
    have hD := Dl_pos hh n
    have e := Bk_succ hh n i
    have hss := sk_succ hh n i
    set l : ℝ := (sk (M : ℝ) n (i + 1) - γ) / Dl (M : ℝ) n with hl
    have hl' : l * Dl (M : ℝ) n = sk (M : ℝ) n (i + 1) - γ := div_mul_cancel₀ _ hD.ne'
    have hl0 : 0 ≤ l := div_nonneg (by linarith) hD.le
    have hl1 : l ≤ 1 := by rw [hl, div_le_one hD]; linarith
    have hcur : Hk h' (M : ℝ) n (i + 1) + Bk h' (M : ℝ) n (i + 1) * (sk (M : ℝ) n (i + 1) - γ) =
        l * Hk h' (M : ℝ) n i + (1 - l) * Hk h' (M : ℝ) n (i + 1) := by
      rw [← hl']
      linear_combination l * e
    rw [hcur]
    -- grid facts
    have hsk : ∀ j : ℕ, sk (M : ℝ) n j = (j : ℝ) / N := by
      intro j; unfold sk; rw [hDl]; ring
    have hlin : trivCurve γ = l * trivCurve (sk (M : ℝ) n i) + (1 - l) * trivCurve (sk (M : ℝ) n (i + 1)) := by
      rcases le_or_gt (i + 1) N with h1 | h1
      · have hb : sk (M : ℝ) n (i + 1) ≤ 1 := by
          rw [hsk, div_le_one hNpos]; exact_mod_cast h1
        have ha : sk (M : ℝ) n i ≤ 1 := by linarith
        have hg : γ ≤ 1 := by linarith
        unfold trivCurve
        rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
        have : γ = sk (M : ℝ) n (i + 1) - l * Dl (M : ℝ) n := by linarith
        rw [this, hss]; ring
      · have ha : 1 ≤ sk (M : ℝ) n i := by
          rw [hsk, le_div_iff₀ hNpos]; simp only [one_mul]; exact_mod_cast Nat.lt_succ_iff.1 h1
        unfold trivCurve
        rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
        ring
    have hyA := hA.anti
    have hk := key_real (y (sk (M : ℝ) n i)) (y (sk (M : ℝ) n (i + 1))) (y γ)
      (trivCurve (sk (M : ℝ) n i)) (trivCurve (sk (M : ℝ) n (i + 1))) (trivCurve γ)
      (sk (M : ℝ) n i) (sk (M : ℝ) n (i + 1)) (1 / (N : ℝ)) γ l
      (by positivity) (by rw [hss, hDl]) hsi hsi1.le (by rw [← hDl]; exact hl')
      hl0 hl1
      (hA.anti (Set.mem_Ici.2 (sk_nonneg hh n i)) (Set.mem_Ici.2 (sk_nonneg hh n (i + 1))) (sk_mono hh n (Nat.le_succ i)))
      (by
        have := hA.lip (sk (M : ℝ) n i) (sk (M : ℝ) n (i + 1)) (sk_nonneg hh n i) (sk_mono hh n (Nat.le_succ i))
        rw [hss, hDl] at this ⊢; linarith)
      (hA.anti (Set.mem_Ici.2 hγ) (Set.mem_Ici.2 (sk_nonneg hh n (i + 1))) hsi1.le)
      (by
        have := hA.lip (sk (M : ℝ) n i) γ (sk_nonneg hh n i) hsi
        linarith)
      hlin
      (E35.adm_low y _ hA _ (sk_nonneg hh n i))
      (E35.adm_low y _ hA _ (sk_nonneg hh n (i + 1)))
      (E35.adm_low y _ hA _ hγ)
    simpa [Hk, hh'] using hk

/-- lower classical approximation of an admissible curve -/
lemma lower_approx (y : ℝ → ℝ) (R : ℝ) (hA : Adm y R) (hR1 : 1 ≤ R) (ε : ℝ) (hε : 0 < ε) :
    ∃ Z : CPair, Z.InLR (⌈R⌉₊ : ℝ) ∧ ∀ γ : ℝ, 0 ≤ γ → y γ - ε ≤ Z.curve γ ∧ Z.curve γ ≤ y γ := by
  set M : ℕ := ⌈R⌉₊ with hM
  have hMR : R ≤ (M : ℝ) := Nat.le_ceil R
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := le_trans hR1 hMR
    exact_mod_cast this
  have hAM : Adm y (M : ℝ) := E35.adm_mono y R _ hA hMR
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / ε)
  set N : ℕ := N0 + 1 with hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hηε : 1 / (N : ℝ) ≤ ε := by
    rw [div_le_iff₀ hNpos]
    have h1 : 1 / ε < N := by
      have : (N0 : ℝ) < N := by rw [hN]; push_cast; linarith
      linarith
    rw [div_lt_iff₀ hε] at h1
    linarith
  have hMN : 1 ≤ M * N := Nat.mul_pos hM1 hN1 |> fun h => h
  set n : ℕ := M * N - 1 with hn
  have hnr : (n : ℝ) + 1 = (M : ℝ) * N := by
    have : n + 1 = M * N := by omega
    exact_mod_cast this
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hη : 0 ≤ 1 / (N : ℝ) := by positivity
  have hh := adm_shift y (M : ℝ) hAM hM1' (1 / (N : ℝ)) hη
  refine ⟨Xn (fun x => max (y x - 1 / (N : ℝ)) (trivCurve x)) (M : ℝ) n, xn_inLR _ _ hh n, fun γ hγ => ⟨?_, lower_le y M hAM hM1 N hN1 n hnr hh γ hγ⟩⟩
  have := xn_ge _ _ hh n γ hγ
  have h2 : y γ - 1 / (N : ℝ) ≤ max (y γ - 1 / (N : ℝ)) (trivCurve γ) := le_max_left _ _
  linarith

end E20
end CatalyticLorenzRE

namespace CatalyticLorenzRE
namespace E20

open E32

lemma toPair_isQ (X : CPair) (hX : X.IsFin) : X.toPair.IsQ := by
  refine ⟨E35.toPair_state X hX, ?_⟩
  show LinearMap.range (Matrix.diagonal (fun i => (X.p i : ℂ))).mulVecLin ≤
    LinearMap.range (Matrix.diagonal (fun i => (X.q i : ℂ))).mulVecLin
  rintro v ⟨w, rfl⟩
  refine ⟨fun i => if X.q i = 0 then 0 else ((X.p i / X.q i : ℝ) : ℂ) * w i, ?_⟩
  ext i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
  by_cases hq : X.q i = 0
  · have hp := hX.2.2 i hq
    simp [hq, hp]
  · simp only [hq, if_false]
    have : (X.q i : ℂ) ≠ 0 := by exact_mod_cast hq
    push_cast
    field_simp

lemma pguess_zero (A : Pair) (hQ : E32.QOK A) : A.pguess 0 = 1 := by
  unfold Pair.pguess
  refine IsGreatest.csSup_eq ⟨⟨0, ?_, ?_⟩, ?_⟩
  · exact ⟨Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one⟩
  · simp [hQ.trs]
  · rintro v ⟨Λ, hΛ, rfl⟩
    have h1 := E32.tr_le_one A hQ Λ ((E35.isEff_iff Λ).1 hΛ)
    have : ((1 - Λ) * A.σ).trace.re = 1 - (Λ * A.σ).trace.re := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hQ.trs]; simp
    rw [this]
    nlinarith [h1.1]

lemma lorenz_of_curve (A B : Pair) (hA : A.IsState) (hB : B.IsState)
    (h : ∀ γ : ℝ, 0 ≤ γ → B.hockey γ ≤ A.hockey γ) : LorenzGE A B := by
  intro t ht
  rcases ht.1.eq_or_lt with h0 | h0
  · subst h0
    rw [pguess_zero A (E35.qok_of_state A hA), pguess_zero B (E35.qok_of_state B hB)]
  · rw [E35.pguess_eq A (E35.qok_of_state A hA) t h0 ht.2, E35.pguess_eq B (E35.qok_of_state B hB) t h0 ht.2]
    have hs : 0 ≤ (1 - t) / t := div_nonneg (by linarith [ht.2]) h0.le
    have := h _ hs
    nlinarith

lemma adm_of_isAdmissible (h : ℝ → ℝ) (hh : IsAdmissible h) : ∃ R : ℝ, 1 ≤ R ∧ Adm h R := by
  obtain ⟨hr, hc, ha, hl, h0, R, hR1, hv⟩ := hh
  refine ⟨R, hR1, ⟨by linarith, h0, ha, hc, ?_, fun s hs => hv s hs⟩⟩
  intro a b ha0 hab
  have := hl.dist_le_mul a (Set.mem_Ici.2 ha0) b (Set.mem_Ici.2 (ha0.trans hab))
  rw [Real.dist_eq, Real.dist_eq] at this
  have h2 := (abs_le.1 this).2
  simp only [NNReal.coe_one, one_mul] at h2
  rw [abs_of_nonpos (by linarith)] at h2
  linarith

lemma binary_curve (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (γ : ℝ) (hγ : 0 ≤ γ) :
    (CPair.binary τ).curve γ = trivCurve (τ * γ) := by
  unfold CPair.curve CPair.binary trivCurve
  simp only [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have : max (0 - γ * (1 - τ)) 0 = 0 := max_eq_right (by nlinarith)
  rw [this]
  simp [mul_comm]

lemma binary_fin (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) : (CPair.binary τ).IsFin := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> simp [CPair.binary]
  · show ∑ i : Fin 2, (![1, 0] : Fin 2 → ℝ) i = 1
    simp [Fin.sum_univ_two]
  · intro i; fin_cases i <;> simp [CPair.binary] <;> linarith
  · show ∑ i : Fin 2, (![τ, 1 - τ] : Fin 2 → ℝ) i = 1
    simp [Fin.sum_univ_two]
  · intro i hi; fin_cases i <;> simp [CPair.binary] at hi ⊢ <;> linarith

end E20
end CatalyticLorenzRE

namespace CatalyticLorenzRE
namespace E20

open E32

def SS (D : Pair → ℝ) (h : ℝ → ℝ) : Set ℝ :=
  {v | ∃ A : Pair, A.IsQ ∧ (∀ γ : ℝ, 0 ≤ γ → A.hockey γ ≤ h γ) ∧ v = D A}

noncomputable def Gf (D : Pair → ℝ) (h : ℝ → ℝ) : ℝ := sSup (SS D h)

lemma lorenz_Q {D : Pair → ℝ} (hD : IsQLD D) (A B : Pair) (hA : A.IsQ) (hB : B.IsQ)
    (h : ∀ γ : ℝ, 0 ≤ γ → B.hockey γ ≤ A.hockey γ) : D B ≤ D A :=
  hD A B hA hB (lorenz_of_curve A B hA.1 hB.1 h)

lemma SS_bdd {D : Pair → ℝ} {Dcl : CPair → ℝ} (hD : IsQLD D) (hext : Extends D Dcl)
    (h : ℝ → ℝ) (R : ℝ) (hR1 : 1 ≤ R) (hA : Adm h R) : BddAbove (SS D h) := by
  have hτ0 : 0 < 1 / R := by positivity
  have hτ1 : 1 / R ≤ 1 := by rw [div_le_one (by linarith)]; exact hR1
  refine ⟨D (CPair.binary (1 / R)).toPair, ?_⟩
  rintro v ⟨A, hAQ, hAh, rfl⟩
  refine lorenz_Q hD _ A (toPair_isQ _ (binary_fin _ hτ0 hτ1)) hAQ (fun γ hγ => ?_)
  rw [E35.hockey_toPair, binary_curve _ hτ0 hτ1 γ hγ]
  exact (hAh γ hγ).trans (E35.adm_up h R hA γ hγ)

lemma one_fin : CPair.one.IsFin := by
  refine ⟨⟨fun i => ?_, ?_⟩, ⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
  · show (0:ℝ) ≤ 1; norm_num
  · show ∑ i : Fin 1, (1:ℝ) = 1
    simp
  · show (0:ℝ) ≤ 1; norm_num
  · show ∑ i : Fin 1, (1:ℝ) = 1
    simp
  · exact absurd hi (by show (1:ℝ) ≠ 0; norm_num)

lemma SS_ne {D : Pair → ℝ} (h : ℝ → ℝ) (R : ℝ) (hA : Adm h R) : (SS D h).Nonempty := by
  refine ⟨D unitPair, unitPair, toPair_isQ _ one_fin, fun γ hγ => ?_, rfl⟩
  rw [E35.hockey_unit]
  exact E35.adm_low h R hA γ hγ

lemma adm_with (h : ℝ → ℝ) (hh : IsAdmissible h) (R : ℝ) (hR0 : 0 < R) (hv : VanishesFrom h R) :
    Adm h R := by
  obtain ⟨R', _, hA⟩ := adm_of_isAdmissible h hh
  exact ⟨hR0, hA.h0, hA.anti, hA.conv, hA.lip, hv⟩

lemma inLR_mono (R M : ℝ) (hRM : R ≤ M) (X : CPair) (hX : X.InLR R) : X.InLR M := by
  refine ⟨hX.1, hX.2.1, fun i => ?_⟩
  have := hX.2.2 i
  have h2 := hX.2.1.1 i
  nlinarith

lemma one_side {D : Pair → ℝ} {Dcl : CPair → ℝ} (hD : IsQLD D) (hext : Extends D Dcl)
    (R : ℝ) (hR1 : 1 ≤ R) (ε δ0 : ℝ) (hδ0 : 0 < δ0)
    (hc : ∀ X Y : CPair, X.InLR (⌈R⌉₊ : ℝ) → Y.InLR (⌈R⌉₊ : ℝ) →
      (∀ γ : ℝ, 0 ≤ γ → |X.curve γ - Y.curve γ| ≤ δ0) → |Dcl X - Dcl Y| ≤ ε)
    (h k : ℝ → ℝ) (hh : Adm h R) (hk : Adm k R)
    (hhk : ∀ γ : ℝ, 0 ≤ γ → |h γ - k γ| ≤ δ0 / 3) : Gf D h ≤ Gf D k + ε := by
  have hbk := SS_bdd hD hext k R hR1 hk
  refine csSup_le (SS_ne h R hh) ?_
  rintro v ⟨A, hAQ, hAh, rfl⟩
  obtain ⟨RA, _, hAdm0⟩ := E35.adm_of_Q1 A hAQ
  have hAR : Adm A.hockey R := by
    refine ⟨hh.hR, hAdm0.h0, hAdm0.anti, hAdm0.conv, hAdm0.lip, fun s hs => ?_⟩
    have h1 := hAh s (by linarith)
    have h2 := E35.adm_low A.hockey RA hAdm0 s (by linarith)
    have h3 := E35.triv_nonneg s
    rw [hh.van s hs] at h1
    linarith
  have hd3 : 0 < δ0 / 3 := by positivity
  obtain ⟨Y, hYR, hY⟩ := upper_approx A.hockey R hAR (δ0 / 3) hd3
  have hYfin := E35.isFin_of_InLR R Y hYR
  have hYadm : Adm Y.curve R := E35.adm_of_InLR R hR1 Y hYR
  set c : ℝ := δ0 / 3 + δ0 / 3 with hcdef
  have hy' := adm_shift Y.curve R hYadm hR1 c (by positivity)
  obtain ⟨Z, hZR, hZ⟩ := lower_approx _ R hy' hR1 (δ0 / 3) hd3
  have hZfin := E35.isFin_of_InLR _ Z hZR
  have hy'k : ∀ γ : ℝ, 0 ≤ γ → max (Y.curve γ - c) (trivCurve γ) ≤ k γ := by
    intro γ hγ
    refine max_le ?_ (E35.adm_low k R hk γ hγ)
    have h1 := (hY γ hγ).2
    have h2 := hAh γ hγ
    have h3 := (abs_le.1 (hhk γ hγ)).2
    linarith
  have hy'Y : ∀ γ : ℝ, 0 ≤ γ → max (Y.curve γ - c) (trivCurve γ) ≤ Y.curve γ := by
    intro γ hγ
    refine max_le (by linarith) (E35.adm_low _ R hYadm γ hγ)
  have hZk : D Z.toPair ≤ Gf D k := by
    refine le_csSup hbk ⟨Z.toPair, toPair_isQ _ hZfin, fun γ hγ => ?_, rfl⟩
    rw [E35.hockey_toPair]
    exact (hZ γ hγ).2.trans (hy'k γ hγ)
  have hDZ : D Z.toPair = Dcl Z := hext Z hZfin
  have hDY : D Y.toPair = Dcl Y := hext Y hYfin
  have hAY : D A ≤ D Y.toPair := by
    refine lorenz_Q hD _ A (toPair_isQ _ hYfin) hAQ (fun γ hγ => ?_)
    rw [E35.hockey_toPair]
    exact (hY γ hγ).1
  have hcl := hc Y Z (inLR_mono R _ (Nat.le_ceil R) Y hYR) hZR (fun γ hγ => by
    have h1 := (hZ γ hγ).1
    have h2 := (hZ γ hγ).2
    have h3 := hy'Y γ hγ
    have h4 : Y.curve γ - c ≤ max (Y.curve γ - c) (trivCurve γ) := le_max_left _ _
    rw [abs_le]; constructor <;> linarith)
  have := (abs_le.1 hcl).2
  linarith

end E20
end CatalyticLorenzRE

namespace CatalyticLorenzRE
namespace E20

open E32

theorem main (Dcl : CPair → ℝ) (hcont : LorenzCont Dcl)
    (D : Pair → ℝ) (hD : IsQLD D) (hext : Extends D Dcl) :
    ∃ G : (ℝ → ℝ) → ℝ, IsRegularCurveFun G ∧ Represents D G := by
  refine ⟨Gf D, ⟨?_, ?_⟩, ?_⟩
  · intro h k hh hk hle
    obtain ⟨R, hR1, hA⟩ := adm_of_isAdmissible h hh
    obtain ⟨R', _, hA'⟩ := adm_of_isAdmissible k hk
    refine csSup_le_csSup (SS_bdd hD hext h R hR1 hA) (SS_ne k R' hA') ?_
    rintro v ⟨A, hQ, hl, rfl⟩
    exact ⟨A, hQ, fun γ hγ => (hl γ hγ).trans (hle γ hγ), rfl⟩
  · intro R hR1 ε hε
    have hM : (1 : ℝ) ≤ (⌈R⌉₊ : ℝ) := le_trans hR1 (Nat.le_ceil R)
    obtain ⟨δ0, hδ0, hc⟩ := hcont (⌈R⌉₊ : ℝ) hM ε hε
    refine ⟨δ0 / 3, by positivity, fun h k hh hk hvh hvk hu => ?_⟩
    have hR0 : 0 < R := by linarith
    have hAh := adm_with h hh R hR0 hvh
    have hAk := adm_with k hk R hR0 hvk
    have e1 := one_side hD hext R hR1 ε δ0 hδ0 (fun X Y hX hY hU => hc X Y hX hY hU) h k hAh hAk hu
    have e2 := one_side hD hext R hR1 ε δ0 hδ0 (fun X Y hX hY hU => hc X Y hX hY hU) k h hAk hAh
      (fun γ hγ => by rw [abs_sub_comm]; exact hu γ hγ)
    rw [abs_le]; constructor <;> linarith
  · intro A hA
    have hg : IsGreatest (SS D A.hockey) (D A) := ⟨⟨A, hA, fun _ _ => le_rfl, rfl⟩, by
      rintro v ⟨B, hB, hBh, rfl⟩
      exact lorenz_Q hD A B hA hB hBh⟩
    exact hg.csSup_eq.symm

end E20
end CatalyticLorenzRE

open scoped Kronecker
namespace CatalyticLorenzRE
namespace P10

open E20 E35 E32

lemma density_kron {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (ρ : Matrix ι ι ℂ) (τ : Matrix κ κ ℂ) (hρ : IsDensity ρ) (hτ : IsDensity τ) :
    IsDensity (kroneckerMap (· * ·) ρ τ) := by
  refine ⟨hρ.1.kronecker hτ.1, ?_⟩
  show (ρ ⊗ₖ τ).trace = 1
  rw [Matrix.trace_kronecker, hρ.2, hτ.2]; simp

lemma suppLE_tensor (A : Pair) (hs : SuppLE A.ρ A.σ) (Z : CPair) (hZ : ∀ i, Z.q i = 0 → Z.p i = 0) :
    SuppLE (kroneckerMap (· * ·) A.ρ (diagonal fun i => (Z.p i : ℂ)))
      (kroneckerMap (· * ·) A.σ (diagonal fun i => (Z.q i : ℂ))) := by
  rintro v ⟨w, rfl⟩
  have key : ∀ x, ∃ u : A.ι → ℂ, A.σ *ᵥ u = A.ρ *ᵥ (fun j => w (j, x)) := fun x =>
    hs (LinearMap.mem_range_self A.ρ.mulVecLin (fun j => w (j, x)))
  choose u hu using key
  refine ⟨fun ix => if Z.q ix.2 = 0 then 0 else ((Z.p ix.2 / Z.q ix.2 : ℝ) : ℂ) * u ix.2 ix.1, ?_⟩
  ext ⟨i, x⟩
  have h1 := congrFun (hu x) i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    kroneckerMap_apply, diagonal_apply, Matrix.of_apply] at h1 ⊢
  have e1 : ∀ (f : Fin Z.n → ℂ) (g : Fin Z.n → ℂ) , (∑ y, (if x = y then (Z.q x : ℂ) else 0) * f y) = (Z.q x : ℂ) * f x := by
    intro f g
    simp [Finset.sum_ite_eq]
  by_cases hq : Z.q x = 0
  · have hp := hZ x hq
    have : ∀ (j : A.ι) (y : Fin Z.n), (A.σ i j * if x = y then (Z.q x : ℂ) else 0) * (if Z.q y = 0 then 0 else ((Z.p y / Z.q y : ℝ) : ℂ) * u y j) = 0 := by
      intro j y
      by_cases hxy : x = y
      · subst hxy; simp [hq]
      · simp [hxy]
    have h2 : ∀ (j : A.ι) (y : Fin Z.n), (A.ρ i j * if x = y then (Z.p x : ℂ) else 0) * w (j, y) = 0 := by
      intro j y
      by_cases hxy : x = y
      · subst hxy; simp [hp]
      · simp [hxy]
    simp only [this, h2, Finset.sum_const_zero]
  · have hqc : (Z.q x : ℂ) ≠ 0 := by exact_mod_cast hq
    have L : ∀ j : A.ι, (∑ y, (A.σ i j * if x = y then (Z.q x : ℂ) else 0) * (if Z.q y = 0 then 0 else ((Z.p y / Z.q y : ℝ) : ℂ) * u y j)) = (Z.p x : ℂ) * (A.σ i j * u x j) := by
      intro j
      rw [Finset.sum_eq_single x]
      · simp only [if_true, hq, if_false]
        push_cast
        field_simp
      · intro y _ hy
        simp [Ne.symm hy]
      · simp
    have R : ∀ j : A.ι, (∑ y, (A.ρ i j * if x = y then (Z.p x : ℂ) else 0) * w (j, y)) = (Z.p x : ℂ) * (A.ρ i j * w (j, x)) := by
      intro j
      rw [Finset.sum_eq_single x]
      · simp only [if_true]; ring
      · intro y _ hy
        simp [Ne.symm hy]
      · simp
    simp only [L, R, ← Finset.mul_sum, h1]


lemma tensor_isQ (A : Pair) (hA : A.IsQ) (Z : CPair) (hZ : Z.IsFin) : (A.tensor Z.toPair).IsQ :=
  ⟨⟨density_kron A.ρ _ hA.1.1 (E35.toPair_state Z hZ).1,
    density_kron A.σ _ hA.1.2 (E35.toPair_state Z hZ).2⟩,
    suppLE_tensor A hA.2 Z hZ.2.2⟩

lemma tensor_isState (A : Pair) (hA : A.IsState) (Z : CPair) (hZ : Z.IsFin) :
    (A.tensor Z.toPair).IsState :=
  ⟨density_kron A.ρ _ hA.1 (E35.toPair_state Z hZ).1,
    density_kron A.σ _ hA.2 (E35.toPair_state Z hZ).2⟩

lemma tensor_curve_mono (A A' : Pair) (hA : A.IsState) (hA' : A'.IsState)
    (h : ∀ γ : ℝ, 0 ≤ γ → A'.hockey γ ≤ A.hockey γ) (Z : CPair) (hZ : Z.IsFin) :
    ∀ γ : ℝ, 0 ≤ γ → (A'.tensor Z.toPair).hockey γ ≤ (A.tensor Z.toPair).hockey γ := by
  intro γ hγ
  rw [E32.tensor_hockey A' hA' Z hZ.1.1 hZ.2.1.1 γ hγ, E32.tensor_hockey A hA Z hZ.1.1 hZ.2.1.1 γ hγ]
  refine Finset.sum_le_sum (fun x _ => ?_)
  split_ifs with hp
  · exact mul_le_mul_of_nonneg_left (h _ (div_nonneg (mul_nonneg hγ (hZ.2.1.1 x)) hp.le)) hp.le
  · exact le_rfl

lemma D_eq_curve {D : Pair → ℝ} (hD : IsQLD D) (P Q : Pair) (hP : P.IsQ) (hQ : Q.IsQ)
    (h : ∀ γ : ℝ, 0 ≤ γ → P.hockey γ = Q.hockey γ) : D P = D Q :=
  le_antisymm (lorenz_Q hD Q P hQ hP (fun γ hγ => (h γ hγ).le))
    (lorenz_Q hD P Q hP hQ (fun γ hγ => (h γ hγ).ge))

lemma tensor_isFin (X Y : CPair) (hX : X.IsFin) (hY : Y.IsFin) : (X.tensor Y).IsFin := by
  have hs : ∀ (f : Fin X.n → ℝ) (g : Fin Y.n → ℝ),
      ∑ k : Fin (X.n * Y.n), f (finProdFinEquiv.symm k).1 * g (finProdFinEquiv.symm k).2 =
        (∑ i, f i) * (∑ j, g j) := by
    intro f g
    rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun ij : Fin X.n × Fin Y.n => f ij.1 * g ij.2)
      (fun k => rfl), Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine ⟨⟨fun k => mul_nonneg (hX.1.1 _) (hY.1.1 _), ?_⟩, ⟨fun k => mul_nonneg (hX.2.1.1 _) (hY.2.1.1 _), ?_⟩, fun k hk => ?_⟩
  · show ∑ k : Fin (X.n * Y.n), X.p (finProdFinEquiv.symm k).1 * Y.p (finProdFinEquiv.symm k).2 = 1
    rw [hs, hX.1.2, hY.1.2]; norm_num
  · show ∑ k : Fin (X.n * Y.n), X.q (finProdFinEquiv.symm k).1 * Y.q (finProdFinEquiv.symm k).2 = 1
    rw [hs, hX.2.1.2, hY.2.1.2]; norm_num
  · change X.q (finProdFinEquiv.symm k).1 * Y.q (finProdFinEquiv.symm k).2 = 0 at hk
    change X.p (finProdFinEquiv.symm k).1 * Y.p (finProdFinEquiv.symm k).2 = 0
    rcases mul_eq_zero.1 hk with h | h
    · rw [hX.2.2 _ h, zero_mul]
    · rw [hY.2.2 _ h, mul_zero]

lemma curve_tensor_eq (X Y : CPair) (hX : X.IsFin) (hY : Y.IsFin) (γ : ℝ) (hγ : 0 ≤ γ) :
    (X.toPair.tensor Y.toPair).hockey γ = (X.tensor Y).toPair.hockey γ := by
  rw [E32.tensor_hockey X.toPair (E35.toPair_state X hX) Y hY.1.1 hY.2.1.1 γ hγ,
    E35.hockey_toPair]
  simp only [E35.hockey_toPair]
  unfold CPair.curve CPair.tensor
  simp only
  rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun ij : Fin X.n × Fin Y.n => max (X.p ij.1 * Y.p ij.2 - γ * (X.q ij.1 * Y.q ij.2)) 0)
      (fun k => rfl), Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  split_ifs with hp
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [mul_max_of_nonneg _ _ hp.le, mul_zero]
    congr 1
    simp only
    field_simp
  · have hp0 : Y.p b = 0 := le_antisymm (not_lt.1 hp) (hY.1.1 b)
    refine (Finset.sum_eq_zero (fun a _ => ?_)).symm
    rw [hp0, mul_zero, zero_sub]
    exact max_eq_right (neg_nonpos.2 (mul_nonneg hγ (mul_nonneg (hX.2.1.1 a) (hY.2.1.1 b))))


lemma envelope (D : Pair → ℝ) (hD : IsQLD D) (hcont : LorenzCont (restr D)) (A : Pair)
    (hAQ : A.IsQ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y Z : CPair, Y.IsFin ∧ Z.IsFin ∧ (∀ γ : ℝ, 0 ≤ γ → A.hockey γ ≤ Y.curve γ) ∧
      (∀ γ : ℝ, 0 ≤ γ → Z.curve γ ≤ A.hockey γ) ∧ D Y.toPair ≤ D Z.toPair + ε := by
  obtain ⟨R, hR1, hAdm0⟩ := E35.adm_of_Q1 A hAQ
  have hM : (1 : ℝ) ≤ (⌈R⌉₊ : ℝ) := le_trans hR1 (Nat.le_ceil R)
  obtain ⟨δ0, hδ0, hc⟩ := hcont (⌈R⌉₊ : ℝ) hM ε hε
  have hd3 : 0 < δ0 / 3 := by positivity
  obtain ⟨Y, hYR, hY⟩ := upper_approx A.hockey R hAdm0 (δ0 / 3) hd3
  have hYfin := E35.isFin_of_InLR R Y hYR
  have hYadm : Adm Y.curve R := E35.adm_of_InLR R hR1 Y hYR
  set c : ℝ := δ0 / 3 + δ0 / 3 with hcdef
  have hy' := adm_shift Y.curve R hYadm hR1 c (by positivity)
  obtain ⟨Z, hZR, hZ⟩ := lower_approx _ R hy' hR1 (δ0 / 3) hd3
  have hZfin := E35.isFin_of_InLR _ Z hZR
  have hy'k : ∀ γ : ℝ, 0 ≤ γ → max (Y.curve γ - c) (trivCurve γ) ≤ A.hockey γ := by
    intro γ hγ
    refine max_le ?_ (E35.adm_low A.hockey R hAdm0 γ hγ)
    have h1 := (hY γ hγ).2
    linarith
  have hy'Y : ∀ γ : ℝ, 0 ≤ γ → max (Y.curve γ - c) (trivCurve γ) ≤ Y.curve γ := by
    intro γ hγ
    refine max_le (by linarith) (E35.adm_low _ R hYadm γ hγ)
  have hcl := hc Y Z (inLR_mono R _ (Nat.le_ceil R) Y hYR) hZR (fun γ hγ => by
    have h1 := (hZ γ hγ).1
    have h2 := (hZ γ hγ).2
    have h3 := hy'Y γ hγ
    have h4 : Y.curve γ - c ≤ max (Y.curve γ - c) (trivCurve γ) := le_max_left _ _
    rw [abs_le]; constructor <;> linarith)
  have := (abs_le.1 hcl).2
  refine ⟨Y, Z, hYfin, hZfin, fun γ hγ => (hY γ hγ).1, fun γ hγ => (hZ γ hγ).2.trans (hy'k γ hγ), ?_⟩
  have e : restr D Y - restr D Z ≤ ε := this
  have e2 : D Y.toPair - D Z.toPair ≤ ε := e
  linarith

lemma tr_sub {a b : Type} [Fintype a] [Fintype b] (M : Matrix a a ℂ) (f : b ≃ a) :
    (M.submatrix f f).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp f (fun i => M i i)

lemma pguess_sub (t : ℝ) (P Q : Pair) (e : Q.ι ≃ P.ι) (hρ : P.ρ = Q.ρ.submatrix e.symm e.symm)
    (hσ : P.σ = Q.σ.submatrix e.symm e.symm) {v : ℝ}
    (hv : v ∈ {v : ℝ | ∃ Λ : Matrix Q.ι Q.ι ℂ, Pair.IsEffect Λ ∧
      v = t * (Λ * Q.ρ).trace.re + (1 - t) * ((1 - Λ) * Q.σ).trace.re}) :
    v ∈ {v : ℝ | ∃ Λ : Matrix P.ι P.ι ℂ, Pair.IsEffect Λ ∧
      v = t * (Λ * P.ρ).trace.re + (1 - t) * ((1 - Λ) * P.σ).trace.re} := by
  obtain ⟨Λ, hΛ, rfl⟩ := hv
  refine ⟨Λ.submatrix e.symm e.symm, ⟨hΛ.1.submatrix _, ?_⟩, ?_⟩
  · have : (1 - Λ.submatrix e.symm e.symm : Matrix P.ι P.ι ℂ) = (1 - Λ).submatrix e.symm e.symm := by
      ext i j; simp [Matrix.sub_apply, Matrix.one_apply]
    rw [this]; exact hΛ.2.submatrix _
  · have h1 : (1 - Λ.submatrix e.symm e.symm : Matrix P.ι P.ι ℂ) = (1 - Λ).submatrix e.symm e.symm := by
      ext i j; simp [Matrix.sub_apply, Matrix.one_apply]
    rw [h1, hρ, hσ, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, tr_sub, tr_sub]

lemma pguess_reindex (t : ℝ) (P Q : Pair) (e : Q.ι ≃ P.ι) (hρ : Q.ρ = P.ρ.submatrix e e)
    (hσ : Q.σ = P.σ.submatrix e e) : Q.pguess t = P.pguess t := by
  have hρ' : P.ρ = Q.ρ.submatrix e.symm e.symm := by
    rw [hρ]; ext i j; simp
  have hσ' : P.σ = Q.σ.submatrix e.symm e.symm := by
    rw [hσ]; ext i j; simp
  have hρ'' : Q.ρ = P.ρ.submatrix e.symm.symm e.symm.symm := by simpa using hρ
  have hσ'' : Q.σ = P.σ.submatrix e.symm.symm e.symm.symm := by simpa using hσ
  unfold Pair.pguess
  congr 1
  ext v
  exact ⟨pguess_sub t P Q e hρ' hσ', pguess_sub t Q P e.symm hρ'' hσ''⟩

lemma pguess_swap (t : ℝ) (A B : Pair) : (A.tensor B).pguess t = (B.tensor A).pguess t := by
  symm
  refine pguess_reindex t (A.tensor B) (B.tensor A) (Equiv.prodComm B.ι A.ι) ?_ ?_
  · ext ⟨b, a⟩ ⟨b', a'⟩
    simp [Pair.tensor, kroneckerMap_apply, mul_comm]
    rfl
  · ext ⟨b, a⟩ ⟨b', a'⟩
    simp [Pair.tensor, kroneckerMap_apply, mul_comm]
    rfl

lemma lorenz_swap (A B C : Pair) (h : LorenzGE (A.tensor C) (B.tensor C)) :
    LorenzGE (C.tensor A) (C.tensor B) := by
  intro t ht
  rw [← pguess_swap t B C, ← pguess_swap t A C]
  exact h t ht

theorem part1 (D : Pair → ℝ) (hD : IsQLD D) (hcont : LorenzCont (restr D))
    (hadd : IsAdditiveCl (restr D)) (A : Pair) (hA : A.IsQ) (Z : CPair) (hZ : Z.IsFin) :
    D (A.tensor Z.toPair) = D A + D Z.toPair := by
  have hAZ := tensor_isQ A hA Z hZ
  have key : ∀ (X : CPair), X.IsFin → D ((X.tensor Z).toPair) = D X.toPair + D Z.toPair := by
    intro X hX
    have := hadd X Z hX hZ
    exact this
  have key2 : ∀ (X : CPair), X.IsFin →
      D (X.toPair.tensor Z.toPair) = D X.toPair + D Z.toPair := by
    intro X hX
    rw [← key X hX]
    exact D_eq_curve hD _ _ (tensor_isQ _ (toPair_isQ X hX) Z hZ)
      (toPair_isQ _ (tensor_isFin X Z hX hZ)) (curve_tensor_eq X Z hX hZ)
  apply le_antisymm
  · refine le_of_forall_pos_le_add (fun ε hε => ?_)
    obtain ⟨Y, Z', hYf, hZf, hYA, hZA, hYZ⟩ := envelope D hD hcont A hA ε hε
    have h1 : D (A.tensor Z.toPair) ≤ D (Y.toPair.tensor Z.toPair) :=
      lorenz_Q hD _ _ (tensor_isQ _ (toPair_isQ Y hYf) Z hZ) hAZ
        (tensor_curve_mono Y.toPair A (E35.toPair_state Y hYf) hA.1
          (fun γ hγ => by rw [E35.hockey_toPair]; exact hYA γ hγ) Z hZ)
    have h2 : D Z'.toPair ≤ D A :=
      lorenz_Q hD A _ hA (toPair_isQ Z' hZf) (fun γ hγ => by rw [E35.hockey_toPair]; exact hZA γ hγ)
    rw [key2 Y hYf] at h1
    linarith
  · refine le_of_forall_pos_le_add (fun ε hε => ?_)
    obtain ⟨Y, Z', hYf, hZf, hYA, hZA, hYZ⟩ := envelope D hD hcont A hA ε hε
    have h1 : D (Z'.toPair.tensor Z.toPair) ≤ D (A.tensor Z.toPair) :=
      lorenz_Q hD _ _ hAZ (tensor_isQ _ (toPair_isQ Z' hZf) Z hZ)
        (tensor_curve_mono A Z'.toPair hA.1 (E35.toPair_state Z' hZf)
          (fun γ hγ => by rw [E35.hockey_toPair]; exact hZA γ hγ) Z hZ)
    have h2 : D A ≤ D Y.toPair :=
      lorenz_Q hD Y.toPair A (toPair_isQ Y hYf) hA (fun γ hγ => by rw [E35.hockey_toPair]; exact hYA γ hγ)
    rw [key2 Z' hZf] at h1
    linarith

theorem main (D : Pair → ℝ) (hqld : IsQLD D) (hcont : LorenzCont (restr D))
    (hadd : IsAdditiveCl (restr D)) :
    (∀ A : Pair, A.IsQ → ∀ Z : CPair, Z.IsFin → D (A.tensor Z.toPair) = D A + D Z.toPair) ∧
    (∀ A B : Pair, A.IsQ → B.IsQ → ∀ Z : CPair, Z.IsFin →
      LorenzGE (A.tensor Z.toPair) (B.tensor Z.toPair) → D B ≤ D A) ∧
    (∀ X Y : CPair, X.IsFin → Y.IsFin → ∀ C : Pair, C.IsQ →
      LorenzGE (X.toPair.tensor C) (Y.toPair.tensor C) → D Y.toPair ≤ D X.toPair) := by
  refine ⟨fun A hA Z hZ => part1 D hqld hcont hadd A hA Z hZ, ?_, ?_⟩
  · intro A B hA hB Z hZ h
    have := hqld _ _ (tensor_isQ A hA Z hZ) (tensor_isQ B hB Z hZ) h
    rw [part1 D hqld hcont hadd A hA Z hZ, part1 D hqld hcont hadd B hB Z hZ] at this
    linarith
  · intro X Y hX hY C hC h
    have h' := lorenz_swap _ _ C h
    have := hqld _ _ (tensor_isQ C hC X hX) (tensor_isQ C hC Y hY) h'
    rw [part1 D hqld hcont hadd C hC X hX, part1 D hqld hcont hadd C hC Y hY] at this
    linarith

end P10
end CatalyticLorenzRE


theorem solution (D : CatalyticLorenzRE.Pair → ℝ) (hqld : CatalyticLorenzRE.IsQLD D)
    (hcont : CatalyticLorenzRE.LorenzCont (CatalyticLorenzRE.restr D))
    (hadd : CatalyticLorenzRE.IsAdditiveCl (CatalyticLorenzRE.restr D)) :
    (∀ A : CatalyticLorenzRE.Pair, A.IsQ → ∀ Z : CatalyticLorenzRE.CPair, Z.IsFin →
      D (A.tensor Z.toPair) = D A + D Z.toPair) ∧
    (∀ A B : CatalyticLorenzRE.Pair, A.IsQ → B.IsQ → ∀ Z : CatalyticLorenzRE.CPair, Z.IsFin →
      CatalyticLorenzRE.LorenzGE (A.tensor Z.toPair) (B.tensor Z.toPair) → D B ≤ D A) ∧
    (∀ X Y : CatalyticLorenzRE.CPair, X.IsFin → Y.IsFin → ∀ C : CatalyticLorenzRE.Pair, C.IsQ →
      CatalyticLorenzRE.LorenzGE (X.toPair.tensor C) (Y.toPair.tensor C) → D Y.toPair ≤ D X.toPair) :=
  CatalyticLorenzRE.P10.main D hqld hcont hadd
