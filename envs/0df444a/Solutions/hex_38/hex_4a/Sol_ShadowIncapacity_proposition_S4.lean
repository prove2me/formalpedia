-- Prove2me | solution 1 for ShadowIncapacity.proposition_S4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:37:58.653402+00:00
-- url     : https://prove2.me/submissions/f9e46b31-d316-4537-9420-3848927c851f

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders

open ShadowIncapacity
open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace S4Aux

variable {A B E R : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R]

/-! ### Linear maps -/

/-- The linear map underlying a complex-linear superoperator. -/
def toLin (Φ : SOp A B) (h : IsCLinear Φ) : Op A →ₗ[ℂ] Op B where
  toFun := Φ
  map_add' := h.1
  map_smul' := h.2

lemma map_zero' (Φ : SOp A B) (h : IsCLinear Φ) : Φ 0 = 0 := map_zero (toLin Φ h)

lemma lin_expand (Φ : SOp A B) (h : IsCLinear Φ) (X : Op A) :
    Φ X = ∑ a, ∑ a', X a a' • Φ (Matrix.single a a' 1) := by
  have hX : X = ∑ a, ∑ a', X a a' • (Matrix.single a a' (1 : ℂ)) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp [Matrix.smul_single]
  calc Φ X = toLin Φ h X := rfl
    _ = toLin Φ h (∑ a, ∑ a', X a a' • (Matrix.single a a' (1 : ℂ))) := by rw [← hX]
    _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [map_sum]
        refine Finset.sum_congr rfl (fun a' _ => ?_)
        rw [map_smul]; rfl

/-! ### Blocks -/

/-- The block `X_{st}` of an operator on `R × A`. -/
def blk {A' B' : Type} (X : Matrix (R × A') (R × B') ℂ) (s t : R) : Matrix A' B' ℂ :=
  Matrix.of fun a b => X (s, a) (t, b)

lemma blk_ampR (Φ : SOp A B) (X : Op (R × A)) (s t : R) :
    blk (ampR Φ X) s t = Φ (blk X s t) := by
  ext a b; rfl

lemma blk_mul {A' B' C' : Type} [Fintype B'] (X : Matrix (R × A') (R × B') ℂ)
    (Y : Matrix (R × B') (R × C') ℂ) (s t : R) :
    blk (X * Y) s t = ∑ u, blk X s u * blk Y u t := by
  ext a c
  simp [blk, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

lemma blk_conjTranspose {A' : Type} (X : Matrix (R × A') (R × A') ℂ) (s t : R) :
    blk Xᴴ s t = (blk X t s)ᴴ := by
  ext a b; simp [blk, Matrix.conjTranspose_apply]

lemma trace_blk {A' : Type} [Fintype A'] (X : Matrix (R × A') (R × A') ℂ) :
    X.trace = ∑ s, (blk X s s).trace := by
  simp [Matrix.trace, blk, Fintype.sum_prod_type]

/-- `Tr(Z† W Z)` in blocks. -/
lemma trace_sandwich (Z W : Op (R × B)) :
    (Zᴴ * W * Z).trace = ∑ c, ∑ s, ∑ t, ((blk Z s c)ᴴ * blk W s t * blk Z t c).trace := by
  rw [trace_blk]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [blk_mul]
  simp_rw [blk_mul, blk_conjTranspose, Finset.sum_mul, Matrix.trace_sum]
  rw [Finset.sum_comm]

/-! ### Reference amplification -/

lemma ampR_apply (Φ : SOp A B) (X : Op (R × A)) (x y : R × B) :
    ampR Φ X x y = Φ (blk X x.1 y.1) x.2 y.2 := rfl

lemma ampR_lin (Φ : SOp A B) (h : IsCLinear Φ) : IsCLinear (ampR (R := R) Φ) := by
  refine ⟨fun X Y => ?_, fun c X => ?_⟩
  · ext x y
    have : blk (X + Y) x.1 y.1 = blk X x.1 y.1 + blk Y x.1 y.1 := by ext a a'; rfl
    rw [Matrix.add_apply, ampR_apply, ampR_apply, ampR_apply, this, h.1]; rfl
  · ext x y
    have : blk (c • X) x.1 y.1 = c • blk X x.1 y.1 := by ext a a'; rfl
    rw [Matrix.smul_apply, ampR_apply, ampR_apply, this, h.2]; rfl

lemma ampR_zero (Φ : SOp A B) (h : IsCLinear Φ) : ampR (R := R) Φ 0 = 0 :=
  map_zero' _ (ampR_lin Φ h)

lemma ampR_adj (J : SOp B E) (hJ : IsAdjPres J) (Z : Op (R × B)) :
    ampR J Zᴴ = (ampR J Z)ᴴ := by
  ext x y
  rw [Matrix.conjTranspose_apply, ampR_apply, ampR_apply, blk_conjTranspose, hJ,
    Matrix.conjTranspose_apply]

lemma ampR_comp (Φ : SOp B E) (Ψ : SOp A B) (X : Op (R × A)) :
    ampR Φ (ampR Ψ X) = ampR (fun Y => Φ (Ψ Y)) X := by
  ext x y; rfl

/-! ### Hilbert–Schmidt adjoints -/

lemma hsAdj_lin (Φ : SOp A B) : IsCLinear (hsAdj Φ) := by
  refine ⟨fun X Y => ?_, fun c X => ?_⟩
  · ext a a'
    simp only [hsAdj, Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  · ext a a'
    simp only [hsAdj, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ => ?_))
    ring

lemma sum4_comm {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ a, ∑ c, ∑ d, ∑ b, F a b c d :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => Finset.sum_comm))
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := Finset.sum_congr rfl (fun c _ => Finset.sum_comm)

lemma trace_conj_mul {m n : Type} [Fintype m] [Fintype n] (V W : Matrix m n ℂ) :
    (Vᴴ * W).trace = ∑ k, ∑ i, star (V k i) * W k i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

/-- The defining property of the Hilbert–Schmidt adjoint. -/
lemma hs_identity (Φ : SOp A B) (h : IsCLinear Φ) (V : Op A) (Y : Op B) :
    (Vᴴ * hsAdj Φ Y).trace = ((Φ V)ᴴ * Y).trace := by
  rw [trace_conj_mul, trace_conj_mul, lin_expand Φ h V]
  simp only [hsAdj, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum,
    star_mul', Finset.mul_sum, Finset.sum_mul]
  rw [sum4_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ =>
    Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))))
  ring

lemma blk_single {A' : Type} [DecidableEq A'] (s t : R) (a a' : A') (u v : R) :
    blk (Matrix.single (s, a) (t, a') (1 : ℂ)) u v =
      if u = s ∧ v = t then Matrix.single a a' 1 else 0 := by
  ext b b'
  simp only [blk, Matrix.of_apply, Matrix.single_apply, Prod.mk.injEq]
  by_cases h1 : u = s <;> by_cases h2 : v = t
  · subst h1; subst h2; simp [Matrix.single_apply]
  · rw [if_neg (fun h => h2 h.2.1.symm), if_neg (fun h => h2 h.2)]; rfl
  · rw [if_neg (fun h => h1 h.1.1.symm), if_neg (fun h => h1 h.1)]; rfl
  · rw [if_neg (fun h => h1 h.1.1.symm), if_neg (fun h => h1 h.1)]; rfl

lemma hsAdj_ampR (J : SOp B E) (hJ : IsCLinear J) (Z : Op (R × E)) :
    hsAdj (ampR (R := R) J) Z = ampR (hsAdj J) Z := by
  ext p q
  obtain ⟨s, a⟩ := p
  obtain ⟨t, a'⟩ := q
  rw [ampR_apply]
  simp only [hsAdj, Matrix.of_apply]
  have hterm : ∀ (x y : R × E), star (ampR J (Matrix.single (s, a) (t, a') 1) x y) * Z x y =
      if x.1 = s ∧ y.1 = t then star (J (Matrix.single a a' 1) x.2 y.2) * Z x y else 0 := by
    intro x y
    rw [ampR_apply, blk_single]
    split_ifs with h
    · rfl
    · rw [map_zero' J hJ]; simp
  simp_rw [hterm]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_eq_single t]
    · refine Finset.sum_congr rfl (fun b' _ => ?_)
      simp [blk]
    · intro v _ hv
      apply Finset.sum_eq_zero
      intro b' _
      simp [hv]
    · intro h; exact absurd (Finset.mem_univ t) h
  · intro u _ hu
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro v _
    apply Finset.sum_eq_zero
    intro b' _
    simp [hu]
  · intro h; exact absurd (Finset.mem_univ s) h

/-- The first moments agree: `Tr(M_R(ρ) J_R(Y)) = Tr(N_R(ρ) Y)` for Hermitian `Y`. -/
lemma mean_eq (N : SOp A B) (M : SOp A E) (J : SOp B E) (hJlin : IsCLinear J)
    (hJadj : IsAdjPres J) (hJ : ∀ X : Op A, hsAdj J (M X) = N X) (ρ : Op (R × A))
    (Y : Op (R × B)) (hY : Y.IsHermitian) :
    (ampR M ρ * ampR J Y).trace = (ampR N ρ * Y).trace := by
  have h1 := hs_identity (ampR (R := R) J) (ampR_lin J hJlin) Y (ampR M ρ)
  rw [hsAdj_ampR J hJlin, ampR_comp] at h1
  have hN : (fun X => hsAdj J (M X)) = N := funext hJ
  have hY' : Yᴴ = Y := hY.eq
  rw [hN, ← ampR_adj J hJadj, hY'] at h1
  rw [Matrix.trace_mul_comm (ampR M ρ), Matrix.trace_mul_comm (ampR N ρ), h1]

/-! ### Doubling the reference -/

/-- The selection isometry onto the `i`-th copy of the reference. -/
def sel {A' : Type} [DecidableEq A'] (i : Fin 2) : Matrix (R × A') ((Fin 2 × R) × A') ℂ :=
  Matrix.of fun x q => if q.1.1 = i ∧ q.1.2 = x.1 ∧ q.2 = x.2 then 1 else 0

lemma sel_mul {A' : Type} [Fintype A'] [DecidableEq A'] (i j : Fin 2) :
    sel (R := R) (A' := A') i * (sel (R := R) (A' := A') j)ᴴ = if i = j then 1 else 0 := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [sel, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single ((i, x.1), x.2)]
  · by_cases hij : i = j
    · subst hij
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [if_pos ⟨rfl, rfl, rfl⟩, if_neg, if_pos rfl]
        · simp [Matrix.one_apply_ne hxy]
        · rintro ⟨-, h1, h2⟩; exact hxy (Prod.ext h1 h2)
    · rw [if_pos ⟨rfl, rfl, rfl⟩, if_neg (fun h => hij h.1), if_neg hij]; simp
  · intro q _ hq
    rw [if_neg]; · simp
    rintro ⟨h1, h2, h3⟩
    exact hq (Prod.ext (Prod.ext h1 h2) h3)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `X` placed in the `(i, j)` block of the doubled reference. -/
def emb {A' : Type} [Fintype A'] [DecidableEq A'] (i j : Fin 2) (X : Op (R × A')) :
    Op ((Fin 2 × R) × A') := (sel (R := R) (A' := A') i)ᴴ * X * sel (R := R) (A' := A') j

lemma emb_apply {A' : Type} [Fintype A'] [DecidableEq A'] (i j : Fin 2) (X : Op (R × A'))
    (p q : (Fin 2 × R) × A') :
    emb i j X p q = if p.1.1 = i ∧ q.1.1 = j then X (p.1.2, p.2) (q.1.2, q.2) else 0 := by
  unfold emb
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, sel, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (q.1.2, q.2)]
  · rw [Finset.sum_eq_single (p.1.2, p.2)]
    · by_cases h1 : p.1.1 = i <;> by_cases h2 : q.1.1 = j <;> simp [h1, h2]
    · intro x _ hx
      rw [if_neg]; · simp
      rintro ⟨-, h2, h3⟩; exact hx (Prod.ext h2.symm h3.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    rw [if_neg]; · simp
    rintro ⟨-, h2, h3⟩; exact hy (Prod.ext h2.symm h3.symm)
  · intro h; exact absurd (Finset.mem_univ _) h

lemma emb_mul {A' : Type} [Fintype A'] [DecidableEq A'] (i j k l : Fin 2) (X Y : Op (R × A')) :
    emb i j X * emb k l Y = if j = k then emb i l (X * Y) else 0 := by
  unfold emb
  have : (sel (R := R) (A' := A') i)ᴴ * X * sel (R := R) (A' := A') j *
      ((sel (R := R) (A' := A') k)ᴴ * Y * sel (R := R) (A' := A') l) =
      (sel (R := R) (A' := A') i)ᴴ * X * (sel (R := R) (A' := A') j * (sel (R := R) (A' := A') k)ᴴ) *
        Y * sel (R := R) (A' := A') l := by
    simp only [Matrix.mul_assoc]
  rw [this, sel_mul]
  split_ifs <;> simp [Matrix.mul_assoc]

lemma emb_trace {A' : Type} [Fintype A'] [DecidableEq A'] (i j : Fin 2) (X : Op (R × A')) :
    (emb i j X).trace = if j = i then X.trace else 0 := by
  unfold emb
  rw [Matrix.trace_mul_cycle, sel_mul]
  split_ifs <;> simp

lemma emb_conjTranspose {A' : Type} [Fintype A'] [DecidableEq A'] (i j : Fin 2) (X : Op (R × A')) :
    (emb i j X)ᴴ = emb j i Xᴴ := by
  unfold emb
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma ampR_emb (Φ : SOp A B) (hΦ : IsCLinear Φ) (i j : Fin 2) (X : Op (R × A)) :
    ampR Φ (emb i j X) = emb i j (ampR Φ X) := by
  ext p q
  rw [ampR_apply, emb_apply]
  have : blk (emb i j X) p.1 q.1 = if p.1.1 = i ∧ q.1.1 = j then blk X p.1.2 q.1.2 else 0 := by
    ext a a'
    simp only [blk, Matrix.of_apply, emb_apply]
    split_ifs <;> rfl
  rw [this]
  split_ifs
  · rfl
  · rw [map_zero' Φ hΦ]; rfl

/-! ### Transport of the variance condition between references -/

lemma trace_submatrix_equiv {m n : Type} [Fintype m] [Fintype n] (X : Matrix n n ℂ) (e : m ≃ n) :
    (X.submatrix e e).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i => X i i)

lemma variance_submatrix {m n : Type} [Fintype m] [Fintype n] (θ Y : Matrix n n ℂ) (e : m ≃ n) :
    variance (θ.submatrix e e) (Y.submatrix e e) = variance θ Y := by
  unfold variance
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    trace_submatrix_equiv, trace_submatrix_equiv]

lemma ampR_submatrix (Φ : SOp A B) {R' : Type} (e : R' ≃ R) (X : Op (R × A)) :
    ampR Φ (X.submatrix (Equiv.prodCongr e (Equiv.refl A)) (Equiv.prodCongr e (Equiv.refl A))) =
      (ampR Φ X).submatrix (Equiv.prodCongr e (Equiv.refl B)) (Equiv.prodCongr e (Equiv.refl B)) := by
  ext x y; rfl

lemma var_transport (N : SOp A B) (M : SOp A E) (J : SOp B E)
    (hvar : ∀ (r : ℕ) (ρ : Op (Fin r × A)) (Y : Op (Fin r × B)), IsDensity ρ → Y.IsHermitian →
      variance (ampR M ρ) (ampR J Y) ≤ variance (ampR N ρ) Y)
    (ρ : Op (R × A)) (Y : Op (R × B)) (hρ : IsDensity ρ) (hY : Y.IsHermitian) :
    variance (ampR M ρ) (ampR J Y) ≤ variance (ampR N ρ) Y := by
  set e : Fin (Fintype.card R) ≃ R := (Fintype.equivFin R).symm with he
  have h := hvar (Fintype.card R)
    (ρ.submatrix (Equiv.prodCongr e (Equiv.refl A)) (Equiv.prodCongr e (Equiv.refl A)))
    (Y.submatrix (Equiv.prodCongr e (Equiv.refl B)) (Equiv.prodCongr e (Equiv.refl B)))
    ⟨hρ.1.submatrix _, by rw [trace_submatrix_equiv]; exact hρ.2⟩ (hY.submatrix _)
  rw [ampR_submatrix, ampR_submatrix, ampR_submatrix, variance_submatrix, variance_submatrix] at h
  exact h

/-! ### The quadratic form of the outer defect -/

lemma herm_of_nonneg {n : Type} [Fintype n] [DecidableEq n] (A' : Matrix n n ℂ)
    (h : ∀ x, 0 ≤ star x ⬝ᵥ (A' *ᵥ x)) : A'.IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymmetric, LinearMap.isSymmetric_iff_inner_map_self_real]
  intro v
  have key : inner ℂ (A'.toEuclideanLin v) v = star (star (WithLp.ofLp v) ⬝ᵥ (A' *ᵥ WithLp.ofLp v)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.toLpLin_apply, dotProduct, star_sum, star_mul', WithLp.ofLp_toLp]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Pi.star_apply, star_star]
  have hre : (star (WithLp.ofLp v) ⬝ᵥ (A' *ᵥ WithLp.ofLp v)).im = 0 := by
    have := (Complex.le_def.mp (h (WithLp.ofLp v))).2
    simpa using this.symm
  rw [key]
  set z := star (WithLp.ofLp v) ⬝ᵥ (A' *ᵥ WithLp.ofLp v)
  have hz : (starRingEnd ℂ) z = z := Complex.conj_eq_iff_im.mpr hre
  have : star z = z := hz
  rw [this, hz]

/-- The operator `V_s` attached to a vector on `R × (B × B)`. -/
def vmat (v : R × (B × B) → ℂ) (s : R) : Op B := Matrix.of fun j k => v (s, (j, k))

lemma KF (N : SOp A B) (M : SOp A E) (J : SOp B E) (hJlin : IsCLinear J) (X : Op (R × A))
    (v : R × (B × B) → ℂ) :
    star v ⬝ᵥ (ampR (outerDefect N M J) X *ᵥ v) =
      ∑ s, ∑ t, (((vmat v s)ᴴ * N (blk X s t) * vmat v t).trace -
        ((J (vmat v s))ᴴ * M (blk X s t) * J (vmat v t)).trace) := by
  have hDlin : ∀ τ : Op A, IsCLinear (fun Y : Op B => N τ * Y - hsAdj J (M τ * J Y)) := by
    intro τ
    refine ⟨fun X Y => ?_, fun c X => ?_⟩
    · simp only [Matrix.mul_add, hJlin.1, (hsAdj_lin J).1]; abel
    · simp only [Matrix.mul_smul, hJlin.2, (hsAdj_lin J).2, smul_sub]
  have hrow : ∀ (τ : Op A) (t : R) (j k : B),
      ∑ q2 : B × B, outerDefect N M J τ (j, k) q2 * v (t, q2) =
        (N τ * vmat v t - hsAdj J (M τ * J (vmat v t))) j k := by
    intro τ t j k
    rw [lin_expand _ (hDlin τ) (vmat v t)]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
    simp only [outerDefect, Matrix.of_apply, vmat]
    ring
  have hmv : ∀ (s : R) (j k : B), (ampR (outerDefect N M J) X *ᵥ v) (s, (j, k)) =
      ∑ t, (N (blk X s t) * vmat v t - hsAdj J (M (blk X s t) * J (vmat v t))) j k := by
    intro s j k
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [← hrow (blk X s t) t j k]
    rfl
  have htr : ∀ s t, ((vmat v s)ᴴ * (N (blk X s t) * vmat v t -
      hsAdj J (M (blk X s t) * J (vmat v t)))).trace =
      ((vmat v s)ᴴ * N (blk X s t) * vmat v t).trace -
        ((J (vmat v s))ᴴ * M (blk X s t) * J (vmat v t)).trace := by
    intro s t
    rw [Matrix.mul_sub, Matrix.trace_sub, hs_identity J hJlin, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [← htr]
  simp only [trace_conj_mul]
  rw [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Fintype.sum_prod_type]
  simp only [hmv, Finset.mul_sum]
  calc _ = ∑ j : B, ∑ t : R, ∑ k : B, star v (s, j, k) *
        (N (blk X s t) * vmat v t - hsAdj J (M (blk X s t) * J (vmat v t))) j k :=
        Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
    _ = ∑ t : R, ∑ j : B, ∑ k : B, star v (s, j, k) *
        (N (blk X s t) * vmat v t - hsAdj J (M (blk X s t) * J (vmat v t))) j k := Finset.sum_comm
    _ = _ := rfl

/-! ### The implications -/

lemma key_var {C : Type} [Fintype C] [DecidableEq C] (θ W : Op (R × C)) :
    variance (emb 0 0 θ) (emb 0 1 W + emb 1 0 Wᴴ) = (θ * (W * Wᴴ)).trace.re := by
  unfold variance
  simp [emb_mul, emb_trace, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]

lemma trace_sw {C : Type} [Fintype C] (θ W : Matrix C C ℂ) :
    (Wᴴ * θ * W).trace = (θ * (W * Wᴴ)).trace := by
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]

lemma imp12 (N : SOp A B) (M : SOp A E) (J : SOp B E) (hN : IsChannel N) (hM : IsChannel M)
    (hJlin : IsCLinear J) (hJadj : IsAdjPres J) (hsh : IsShadowMap M N J) :
    ∀ (r : ℕ) (τ : Op (Fin r × A)) (Z : Op (Fin r × B)), τ.PosSemidef →
      ((ampR J Z)ᴴ * ampR M τ * ampR J Z).trace.re ≤ (Zᴴ * ampR N τ * Z).trace.re := by
  intro r τ Z hτ
  have hvar := hsh.2.2.2
  have hdens : ∀ ρ : Op (Fin r × A), IsDensity ρ →
      ((ampR J Z)ᴴ * ampR M ρ * ampR J Z).trace.re ≤ (Zᴴ * ampR N ρ * Z).trace.re := by
    intro ρ hρ
    have hρ2 : IsDensity (emb (R := Fin r) 0 0 ρ) := by
      refine ⟨hρ.1.conjTranspose_mul_mul_same _, ?_⟩
      rw [emb_trace, if_pos rfl, hρ.2]
    have hY2 : (emb (R := Fin r) 0 1 Z + emb 1 0 Zᴴ).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_add, emb_conjTranspose, emb_conjTranspose,
        Matrix.conjTranspose_conjTranspose, add_comm]
    have h := var_transport N M J hvar _ _ hρ2 hY2
    have hJY2 : ampR J (emb (R := Fin r) 0 1 Z + emb 1 0 Zᴴ) =
        emb 0 1 (ampR J Z) + emb 1 0 (ampR J Z)ᴴ := by
      rw [(ampR_lin J hJlin).1, ampR_emb J hJlin, ampR_emb J hJlin, ampR_adj J hJadj]
    rw [ampR_emb M hM.1, ampR_emb N hN.1, hJY2, key_var, key_var] at h
    rw [trace_sw, trace_sw]
    exact h
  by_cases h0 : τ = 0
  · subst h0
    rw [ampR_zero M hM.1, ampR_zero N hN.1]
    simp
  · have htr := hτ.trace_nonneg
    have hre0 : 0 ≤ τ.trace.re := (Complex.le_def.mp htr).1
    have him : τ.trace.im = 0 := ((Complex.le_def.mp htr).2).symm
    have hc : 0 < τ.trace.re := by
      rcases lt_or_eq_of_le hre0 with h | h
      · exact h
      · exfalso; apply h0
        apply (hτ.trace_eq_zero_iff).mp
        exact Complex.ext h.symm him
    set c := τ.trace.re with hcdef
    have htrc : τ.trace = (c : ℂ) := Complex.ext rfl him
    set ρ : Op (Fin r × A) := ((c : ℂ)⁻¹) • τ with hρdef
    have hρ : IsDensity ρ := by
      refine ⟨hτ.smul ?_, ?_⟩
      · rw [← Complex.ofReal_inv]; exact Complex.zero_le_real.mpr (inv_nonneg.mpr hc.le)
      · rw [hρdef, Matrix.trace_smul, htrc, smul_eq_mul, inv_mul_cancel₀]
        exact_mod_cast hc.ne'
    have hτρ : τ = (c : ℂ) • ρ := by
      rw [hρdef, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hc.ne'), one_smul]
    have h := hdens ρ hρ
    rw [hτρ, (ampR_lin M hM.1).2, (ampR_lin N hN.1).2]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left h hc.le

lemma imp21 (N : SOp A B) (M : SOp A E) (J : SOp B E)
    (hJlin : IsCLinear J) (hJadj : IsAdjPres J) (hJ : ∀ X : Op A, hsAdj J (M X) = N X)
    (h : ∀ (r : ℕ) (τ : Op (Fin r × A)) (Z : Op (Fin r × B)), τ.PosSemidef →
      ((ampR J Z)ᴴ * ampR M τ * ampR J Z).trace.re ≤ (Zᴴ * ampR N τ * Z).trace.re) :
    IsShadowMap M N J := by
  refine ⟨hJlin, hJadj, hJ, ?_⟩
  intro r ρ Y hρ hY
  have hW : (ampR J Y)ᴴ = ampR J Y := by rw [← ampR_adj J hJadj, hY.eq]
  have hmean := mean_eq N M J hJlin hJadj hJ ρ Y hY
  have h2 := h r ρ Y hρ.1
  unfold variance
  have e1 : (ampR M ρ * (ampR J Y * ampR J Y)).trace =
      ((ampR J Y)ᴴ * ampR M ρ * ampR J Y).trace := by
    rw [trace_sw]; nth_rewrite 2 [← hW]; rfl
  have e2 : (ampR N ρ * (Y * Y)).trace = (Yᴴ * ampR N ρ * Y).trace := by
    rw [trace_sw]; nth_rewrite 2 [← hY.eq]; rfl
  rw [hmean, e1, e2]
  linarith

lemma trace_sandwich_eq (W : Op (R × B)) (Φ : SOp A B) (X : Op (R × A)) :
    (Wᴴ * ampR Φ X * W).trace =
      ∑ c, ∑ s, ∑ t, ((blk W s c)ᴴ * Φ (blk X s t) * blk W t c).trace := by
  rw [trace_sandwich]
  simp only [blk_ampR]

lemma trace_sandwich_eq' (Z : Op (R × B)) (J : SOp B E) (Φ : SOp A E) (X : Op (R × A)) :
    ((ampR J Z)ᴴ * ampR Φ X * ampR J Z).trace =
      ∑ c, ∑ s, ∑ t, ((J (blk Z s c))ᴴ * Φ (blk X s t) * J (blk Z t c)).trace := by
  rw [trace_sandwich]
  simp only [blk_ampR]

lemma re_nonneg_of {z : ℂ} (h : 0 ≤ z) : 0 ≤ z.re := by
  have := (Complex.le_def.mp h).1; simpa using this

lemma imp32 (N : SOp A B) (M : SOp A E) (J : SOp B E) (hJlin : IsCLinear J)
    (h : IsCP (outerDefect N M J)) :
    ∀ (r : ℕ) (τ : Op (Fin r × A)) (Z : Op (Fin r × B)), τ.PosSemidef →
      ((ampR J Z)ᴴ * ampR M τ * ampR J Z).trace.re ≤ (Zᴴ * ampR N τ * Z).trace.re := by
  intro r τ Z hτ
  have hcp := h r τ hτ
  set v : Fin r → (Fin r × (B × B) → ℂ) := fun c x => blk Z x.1 c x.2.1 x.2.2 with hv
  have hvm : ∀ c s, vmat (v c) s = blk Z s c := by intro c s; ext j k; rfl
  have hdiff : (Zᴴ * ampR N τ * Z).trace - ((ampR J Z)ᴴ * ampR M τ * ampR J Z).trace =
      ∑ c, star (v c) ⬝ᵥ (ampR (outerDefect N M J) τ *ᵥ v c) := by
    rw [trace_sandwich_eq, trace_sandwich_eq', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [KF N M J hJlin τ (v c)]
    simp only [hvm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← Finset.sum_sub_distrib]
  have hpos : 0 ≤ ∑ c, star (v c) ⬝ᵥ (ampR (outerDefect N M J) τ *ᵥ v c) :=
    Finset.sum_nonneg (fun c _ => hcp.dotProduct_mulVec_nonneg (v c))
  rw [← hdiff] at hpos
  have := re_nonneg_of hpos
  rw [Complex.sub_re] at this
  linarith

lemma imp23 (N : SOp A B) (M : SOp A E) (J : SOp B E) (hN : IsChannel N) (hM : IsChannel M)
    (hJlin : IsCLinear J)
    (h : ∀ (r : ℕ) (τ : Op (Fin r × A)) (Z : Op (Fin r × B)), τ.PosSemidef →
      ((ampR J Z)ᴴ * ampR M τ * ampR J Z).trace.re ≤ (Zᴴ * ampR N τ * Z).trace.re) :
    IsCP (outerDefect N M J) := by
  intro r X hX
  have hθN := hN.2.1 r X hX
  have hθM := hM.2.1 r X hX
  have hq : ∀ v, 0 ≤ star v ⬝ᵥ (ampR (outerDefect N M J) X *ᵥ v) := by
    intro v
    rw [KF N M J hJlin X v]
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr; simp
    · set t0 : Fin r := ⟨0, hr⟩ with ht0
      set Z : Op (Fin r × B) := Matrix.of fun p q => if q.1 = t0 then vmat v p.1 p.2 q.2 else 0
        with hZ
      have hZblk : ∀ s c, blk Z s c = if c = t0 then vmat v s else 0 := by
        intro s c
        ext j k
        simp only [blk, hZ, Matrix.of_apply]
        split_ifs <;> rfl
      have eN : (Zᴴ * ampR N X * Z).trace =
          ∑ s, ∑ t, ((vmat v s)ᴴ * N (blk X s t) * vmat v t).trace := by
        rw [trace_sandwich_eq, Finset.sum_eq_single t0]
        · simp only [hZblk, if_true]
        · intro c _ hc
          simp [hZblk, hc]
        · intro hh; exact absurd (Finset.mem_univ _) hh
      have eM : ((ampR J Z)ᴴ * ampR M X * ampR J Z).trace =
          ∑ s, ∑ t, ((J (vmat v s))ᴴ * M (blk X s t) * J (vmat v t)).trace := by
        rw [trace_sandwich_eq', Finset.sum_eq_single t0]
        · simp only [hZblk, if_true]
        · intro c _ hc
          simp [hZblk, hc, map_zero' J hJlin]
        · intro hh; exact absurd (Finset.mem_univ _) hh
      have hsplit : ∑ s, ∑ t, (((vmat v s)ᴴ * N (blk X s t) * vmat v t).trace -
          ((J (vmat v s))ᴴ * M (blk X s t) * J (vmat v t)).trace) =
          (Zᴴ * ampR N X * Z).trace - ((ampR J Z)ᴴ * ampR M X * ampR J Z).trace := by
        rw [eN, eM, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [← Finset.sum_sub_distrib]
      rw [hsplit]
      have h1 := h r X Z hX
      have hNr := (hθN.conjTranspose_mul_mul_same Z).trace_nonneg
      have hMr := (hθM.conjTranspose_mul_mul_same (ampR J Z)).trace_nonneg
      rw [Complex.le_def] at hNr hMr ⊢
      simp only [Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im] at hNr hMr ⊢
      constructor
      · linarith
      · linarith [hNr.2, hMr.2]
  exact Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨herm_of_nonneg _ hq, hq⟩

end S4Aux

open S4Aux in
/-- **Proposition S4** (Variance and the CP defect; arXiv:2607.24693v3, p. S7). Let
`N : A → B` and `M : A → E` be quantum channels and let `J : L(H_B) → L(H_E)` be complex-linear,
adjoint preserving, with `J† ∘ M = N`. The following are equivalent:
(i) `J` is a shadow map witnessing complete observable shadowing of `N` by `M`;
(ii) for every finite reference `R`, every `τ_{RA} ⪰ 0` and every operator `Z_{RB}` (not necessarily
Hermitian), `Tr[Z† N_R(τ) Z] ≥ Tr[J_R(Z)† M_R(τ) J_R(Z)]` (S31);
(iii) the outer map `Δ_J` of Eq. (S29) is completely positive. -/
theorem solution {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (N : SOp A B) (M : SOp A E) (hN : IsChannel N) (hM : IsChannel M) (J : SOp B E)
    (hJlin : IsCLinear J) (hJadj : IsAdjPres J) (hJ : ∀ X : Op A, hsAdj J (M X) = N X) :
    List.TFAE
      [IsShadowMap M N J,
       ∀ (r : ℕ) (τ : Op (Fin r × A)) (Z : Op (Fin r × B)), τ.PosSemidef →
         ((ampR J Z)ᴴ * ampR M τ * ampR J Z).trace.re ≤ (Zᴴ * ampR N τ * Z).trace.re,
       IsCP (outerDefect N M J)] := by
  tfae_have 1 → 2 := fun hsh => imp12 N M J hN hM hJlin hJadj hsh
  tfae_have 2 → 1 := fun h => imp21 N M J hJlin hJadj hJ h
  tfae_have 2 → 3 := fun h => imp23 N M J hN hM hJlin h
  tfae_have 3 → 2 := fun h => imp32 N M J hJlin h
  tfae_finish
