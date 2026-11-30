-- Prove2me | solution 1 for BosonicResources.weyl_parseval
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T08:03:22.703245+00:00
-- url     : https://prove2.me/submissions/e7d5ae89-dec2-4ab0-b231-c422308ceeb2

import Mathlib
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Theorems.hex_a5.hex_8d.Thm_BosonicResources_weyl_orthogonality
import Theorems.hex_c6.hex_fc.Thm_BosonicLearn_displacementMatrix_unitary
import Theorems.hex_2f.hex_97.Thm_BosonicLearn_displacementMatrix_prod_mul

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (oscillatorCharacteristic OscillatorCharacteristicSummable)

open MeasureTheory

open BosonicResources
open BosonicLearn

open QAlgorithms.Papers.Independent.Dependency50.P33 (NuclearExpansion)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Support50.P14 (oscillatorWeylKernel)
open QAlgorithms.RealRegisters (Hilbert)
open scoped ENNReal

noncomputable section

/-!
# Parseval identity for the Weyl characteristic function of trace-class operators

Outline (`I = ℕⁿ`, `H = ℓ²(I)`, `W(ξ)` the Weyl kernel):

1. *Operator toolkit* (copied from `state_displace_pair`): a trace-class array is the matrix `matOf T` of a
   nuclear operator `T = ∑ₖ |lₖ⟩⟨rₖ|` (`exists_op`); the kernels `W(ξ)` are the matrices of unitaries `Dop` of
   `H`; the iterated series of `χ_T(ξ)` converge and `χ_T(ξ) = ∑ₖ ⟨rₖ, W(ξ) lₖ⟩` (`char_eq`).
2. *Weyl transform* (`Efam`, `Efam_orthonormal`, `Vop`): by `weyl_orthogonality` the functions
   `ξ ↦ (2π)^{-n/2} W(ξ)_{vu}` form an orthonormal family of `L²(ℝ²ⁿ)`, hence define a linear isometry
   `Vop : ℓ²(I × I) → L²(ℝ²ⁿ)`.
3. *Hilbert–Schmidt* (`tens`, `exists_hs`): the array of a nuclear operator is the sum in `ℓ²(I × I)` of the
   absolutely convergent series of the rank-one arrays `lₖ ⊗ conj rₖ`, so it is square summable.
4. *Identification* (`char_trunc_tendsto`, `ae_eq_of_tendsto_Lp`, `char_ae`): the truncated pairings
   `∑_{u,v ∈ F} T_{uv} W(ξ)_{vu} = ∑ₖ ⟨P_F rₖ, W(ξ) P_F lₖ⟩` converge to `χ_T(ξ)` for every `ξ` (dominated
   convergence for series) and to `(2π)^{n/2} Vop(T)` in `L²`; an `L²`-convergent family has an a.e. convergent
   subsequence, so `χ_T = (2π)^{n/2} Vop(T)` almost everywhere.
5. *Conclusion* (`solution`): `∫ χ_A conj χ_B = (2π)ⁿ ⟨Vop B, Vop A⟩ = (2π)ⁿ ⟨B, A⟩_{ℓ²(I×I)}`, and the
   `ℓ²` pairing is the iterated Hilbert–Schmidt series by Fubini for absolutely summable families.
-/

/-! ### `ℓ²` basics (operator toolkit of `state_displace_pair`) -/

open Classical in
/-- The basis vector `e_i` of `ℓ²(I)`. -/
private def bv {I : Type} (i : I) : Hilbert I := lp.single 2 i (1 : ℂ)

private lemma bv_apply_self {I : Type} (i : I) : (bv i : Hilbert I) i = 1 := by
  classical
  unfold bv
  rw [lp.single_apply]
  simp

private lemma bv_apply_ne {I : Type} {i j : I} (h : j ≠ i) : (bv i : Hilbert I) j = 0 := by
  classical
  unfold bv
  rw [lp.single_apply]
  simp [h]

private lemma inner_bv_left {I : Type} (i : I) (x : Hilbert I) : inner ℂ (bv i) x = x i := by
  classical
  unfold bv
  rw [lp.inner_single_left]
  simp

private lemma inner_bv_right {I : Type} (i : I) (x : Hilbert I) :
    inner ℂ x (bv i) = star (x i) := by
  classical
  unfold bv
  rw [lp.inner_single_right]
  simp

private lemma norm_bv {I : Type} (i : I) : ‖(bv i : Hilbert I)‖ = 1 := by
  classical
  unfold bv
  rw [lp.norm_single (by norm_num)]
  simp

private lemma hasSum_bv {I : Type} (x : Hilbert I) : HasSum (fun i => x i • (bv i : Hilbert I)) x := by
  classical
  have h := lp.hasSum_single (p := 2) (E := fun _ : I => ℂ) (by norm_num) x
  refine h.congr_fun fun i => ?_
  unfold bv
  rw [← lp.single_smul, smul_eq_mul, mul_one]

/-- Coordinates of the image of a vector under a bounded operator. -/
private lemma clm_apply_hasSum {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) (y : Hilbert I) (u : I) :
    HasSum (fun w => y w * (A (bv w)) u) ((A y) u) := by
  have h := ((innerSL ℂ (bv u)).comp A).hasSum (hasSum_bv y)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_bv_left, map_smul,
    smul_eq_mul] at h
  exact h

/-- A bounded operator on `ℓ²` is determined by its matrix. -/
private lemma clm_ext {I : Type} {A B : Hilbert I →L[ℂ] Hilbert I}
    (h : ∀ v u, (A (bv v)) u = (B (bv v)) u) : A = B := by
  ext y u
  refine (clm_apply_hasSum A y u).unique ?_
  refine (clm_apply_hasSum B y u).congr_fun fun w => ?_
  rw [h]

private lemma lp_sum_sq_le {I : Type} (l : Hilbert I) (G : Finset I) :
    ∑ u ∈ G, ‖l u‖ ^ 2 ≤ ‖l‖ ^ 2 := by
  have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) l G
  simpa using h

/-- Cauchy–Schwarz in `ℓ²`, in absolute form. -/
private lemma lp_cs {I : Type} (l r : Hilbert I) :
    Summable (fun u => ‖l u‖ * ‖r u‖) ∧ ∑' u, ‖l u‖ * ‖r u‖ ≤ ‖l‖ * ‖r‖ := by
  have hb : ∀ s : Finset I, ∑ u ∈ s, ‖l u‖ * ‖r u‖ ≤ ‖l‖ * ‖r‖ := by
    intro s
    calc ∑ u ∈ s, ‖l u‖ * ‖r u‖
        ≤ √(∑ u ∈ s, ‖l u‖ ^ 2) * √(∑ u ∈ s, ‖r u‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt s _ _
      _ ≤ √(‖l‖ ^ 2) * √(‖r‖ ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt (lp_sum_sq_le l s)) (Real.sqrt_le_sqrt (lp_sum_sq_le r s))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = ‖l‖ * ‖r‖ := by rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hs := summable_of_sum_le (fun _ => by positivity) hb
  exact ⟨hs, hs.tsum_le_of_sum_le hb⟩

/-! ### Nuclear operators on `ℓ²` -/

/-- The matrix of a bounded operator. -/
private def matOf {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) : Matrix I I ℂ :=
  fun u v => (A (bv v)) u

/-- `A = ∑ₖ |lₖ⟩⟨rₖ|` strongly, with `∑ₖ ‖lₖ‖‖rₖ‖ < ∞`. -/
private def IsNuc {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) (l r : ℕ → Hilbert I) : Prop :=
  Summable (fun k => ‖l k‖ * ‖r k‖) ∧ ∀ x, HasSum (fun k => inner ℂ (r k) x • l k) (A x)

/-- The operator `∑ₖ |lₖ⟩⟨rₖ|`. -/
private def nucOp {I : Type} (l r : ℕ → Hilbert I) : Hilbert I →L[ℂ] Hilbert I :=
  ∑' k, (innerSL ℂ (r k)).smulRight (l k)

private lemma nucOp_isNuc {I : Type} (l r : ℕ → Hilbert I)
    (h : Summable (fun k => ‖l k‖ * ‖r k‖)) : IsNuc (nucOp l r) l r := by
  refine ⟨h, fun x => ?_⟩
  have hs : Summable (fun k => (innerSL ℂ (r k)).smulRight (l k)) := by
    refine Summable.of_norm ?_
    refine h.congr fun k => ?_
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]
  have h2 := (ContinuousLinearMap.apply ℂ (Hilbert I) x).hasSum hs.hasSum
  simpa [nucOp] using h2

private lemma isNuc_entry {I : Type} {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I}
    (h : IsNuc A l r) (u v : I) : HasSum (fun k => l k u * star (r k v)) (matOf A u v) := by
  have h2 := (innerSL ℂ (bv u)).hasSum (h.2 (bv v))
  simp only [innerSL_apply_apply, inner_bv_left, inner_bv_right, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul] at h2
  refine h2.congr_fun fun k => ?_
  ring

/-- Every trace-class array is the matrix of a nuclear operator. -/
private lemma exists_op {I : Type} (X : Matrix I I ℂ) (hX : IsTraceClass X) :
    ∃ (T : Hilbert I →L[ℂ] Hilbert I) (l r : ℕ → Hilbert I), IsNuc T l r ∧ matOf T = X := by
  obtain ⟨e⟩ := hX
  have h := nucOp_isNuc e.left e.right e.summable
  refine ⟨nucOp e.left e.right, e.left, e.right, h, ?_⟩
  funext u v
  rw [e.coefficients u v]
  exact (isNuc_entry h u v).tsum_eq.symm

private lemma isNuc_comp {I : Type} (V : Hilbert I ≃ₗᵢ[ℂ] Hilbert I)
    {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I} (h : IsNuc A l r) :
    IsNuc (A ∘L (V : Hilbert I →L[ℂ] Hilbert I)) l (fun k => V.symm (r k)) := by
  refine ⟨by simpa using h.1, fun x => ?_⟩
  have h2 := h.2 (V x)
  refine h2.congr_fun fun k => ?_
  simp [LinearIsometryEquiv.inner_map_eq_flip]

/-- The trace of a nuclear operator. -/
private lemma isNuc_trace {I : Type} {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I}
    (h : IsNuc A l r) : HasSum (fun u => matOf A u u) (∑' k, inner ℂ (r k) (l k)) := by
  set f : ℕ × I → ℂ := fun p => l p.1 p.2 * star (r p.1 p.2) with hf
  have hfs : Summable f := by
    refine Summable.of_norm ?_
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun k => ?_, ?_⟩
    · refine (lp_cs (l k) (r k)).1.congr fun u => ?_
      simp [hf]
    · refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun _ => norm_nonneg _) (fun k => ?_) h.1
      refine le_trans (le_of_eq ?_) (lp_cs (l k) (r k)).2
      refine tsum_congr fun u => ?_
      simp [hf]
  have h1 : ∀ k, HasSum (fun u => f (k, u)) (inner ℂ (r k) (l k)) := by
    intro k
    have h3 := lp.hasSum_inner (𝕜 := ℂ) (r k) (l k)
    refine h3.congr_fun fun u => ?_
    simp [hf]
  have h2 : ∀ u, HasSum (fun k => f (k, u)) (matOf A u u) := fun u => isNuc_entry h u u
  have h4 : HasSum (fun k => inner ℂ (r k) (l k)) (∑' p, f p) := hfs.hasSum.prod_fiberwise h1
  rw [h4.tsum_eq]
  have h5 : HasSum (fun p : I × ℕ => f p.swap) (∑' p, f p) :=
    (Equiv.prodComm I ℕ).hasSum_iff.mpr hfs.hasSum
  exact h5.prod_fiberwise h2

/-! ### The multi-mode displacement operators -/

/-- The kernel of the multi-mode displacement `D(z)`. -/
private def Kd {n : ℕ} (z : Fin n → ℂ) (u w : Fin n → ℕ) : ℂ :=
  ∏ j, displacementMatrix (z j) (u j) (w j)

/-- The Weyl phase. -/
private def ph {n : ℕ} (a b : Fin n → ℂ) : ℂ :=
  ∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2)

private lemma ph_neg_self {n : ℕ} (z : Fin n → ℂ) : ph (-z) z = 1 := by
  unfold ph
  refine Finset.prod_eq_one fun j _ => ?_
  have h : ((-z) j * star (z j) - star ((-z) j) * z j) / 2 = 0 := by
    simp only [Pi.neg_apply, star_neg]
    ring
  rw [h, Complex.exp_zero]

private lemma Kd_neg {n : ℕ} (z : Fin n → ℂ) (u w : Fin n → ℕ) :
    Kd (-z) w u = star (Kd z u w) := by
  unfold Kd
  rw [star_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact (displacementMatrix_unitary (z j) (w j) (u j)).1

private lemma Kd_zero {n : ℕ} (u w : Fin n → ℕ) :
    Kd (0 : Fin n → ℂ) u w = if u = w then 1 else 0 := by
  unfold Kd
  have h : ∀ j, displacementMatrix ((0 : Fin n → ℂ) j) (u j) (w j) =
      if u j = w j then 1 else 0 := fun j => (displacementMatrix_unitary 0 (u j) (w j)).2.1
  rw [Finset.prod_congr rfl fun j _ => h j, Finset.prod_ite_zero]
  simp [funext_iff]

private lemma Kd_mul {n : ℕ} (a b : Fin n → ℂ) (u v : Fin n → ℕ) :
    Summable (fun w : Fin n → ℕ => ‖Kd a u w‖ * ‖Kd b w v‖) ∧
    HasSum (fun w : Fin n → ℕ => Kd a u w * Kd b w v) (ph a b * Kd (a + b) u v) := by
  obtain ⟨h1, h2⟩ := displacementMatrix_prod_mul a b u v
  refine ⟨h1, ?_⟩
  unfold ph Kd
  rw [← Finset.prod_mul_distrib]
  exact h2

private lemma Kd_col_memℓp {n : ℕ} (z : Fin n → ℂ) (w : Fin n → ℕ) :
    Memℓp (fun u : Fin n → ℕ => Kd z u w) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  refine (Kd_mul (-z) z w w).1.congr fun u => ?_
  rw [Kd_neg, norm_star]
  simp [sq]

/-- The `w`-th column of `D(z)`, as a vector of `ℓ²`. -/
private def colV {n : ℕ} (z : Fin n → ℂ) (w : Fin n → ℕ) : Hilbert (Fin n → ℕ) :=
  ⟨fun u => Kd z u w, Kd_col_memℓp z w⟩

private lemma colV_apply {n : ℕ} (z : Fin n → ℂ) (w u : Fin n → ℕ) : colV z w u = Kd z u w := rfl

private lemma colV_inner {n : ℕ} (z : Fin n → ℂ) (w w' : Fin n → ℕ) :
    inner ℂ (colV z w) (colV z w') = if w = w' then 1 else 0 := by
  rw [lp.inner_eq_tsum]
  have h := (Kd_mul (-z) z w w').2
  rw [neg_add_cancel, Kd_zero, ph_neg_self, one_mul] at h
  rw [← h.tsum_eq]
  refine tsum_congr fun u => ?_
  rw [Kd_neg, colV_apply, colV_apply]
  simp [mul_comm]

private lemma colV_orthonormal {n : ℕ} (z : Fin n → ℂ) : Orthonormal ℂ (colV z) := by
  classical
  rw [orthonormal_iff_ite]
  intro w w'
  convert colV_inner z w w'

/-- The displacement `D(z)` as an isometry of `ℓ²`. -/
private def Dop {n : ℕ} (z : Fin n → ℂ) : Hilbert (Fin n → ℕ) →ₗᵢ[ℂ] Hilbert (Fin n → ℕ) :=
  (colV_orthonormal z).orthogonalFamily.linearIsometry

private lemma Dop_bv {n : ℕ} (z : Fin n → ℂ) (w : Fin n → ℕ) : Dop z (bv w) = colV z w := by
  classical
  unfold Dop bv
  rw [OrthogonalFamily.linearIsometry_apply_single]
  simp

private lemma Dop_apply {n : ℕ} (z : Fin n → ℂ) (y : Hilbert (Fin n → ℕ)) (u : Fin n → ℕ) :
    HasSum (fun w => y w * Kd z u w) ((Dop z y) u) := by
  have h := clm_apply_hasSum (Dop z).toContinuousLinearMap y u
  simpa [Dop_bv, colV_apply] using h

/-- The Weyl relation for the displacement operators. -/
private lemma Dop_mul {n : ℕ} (a b : Fin n → ℂ) (x : Hilbert (Fin n → ℕ)) :
    Dop a (Dop b x) = ph a b • Dop (a + b) x := by
  have h : (Dop a).toContinuousLinearMap ∘L (Dop b).toContinuousLinearMap =
      ph a b • (Dop (a + b)).toContinuousLinearMap := by
    refine clm_ext fun v u => ?_
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, Dop_bv,
      smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    refine (Dop_apply a (colV b v) u).unique ?_
    refine (Kd_mul a b u v).2.congr_fun fun w => ?_
    exact mul_comm _ _
  exact DFunLike.congr_fun h x

private lemma colV_zero {n : ℕ} (w : Fin n → ℕ) : colV (0 : Fin n → ℂ) w = bv w := by
  ext u
  rw [colV_apply, Kd_zero]
  by_cases h : u = w
  · subst h
    simp [bv_apply_self]
  · simp [h, bv_apply_ne h]

private lemma Dop_zero {n : ℕ} (x : Hilbert (Fin n → ℕ)) : Dop (0 : Fin n → ℂ) x = x := by
  have h : (Dop (0 : Fin n → ℂ)).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (Hilbert (Fin n → ℕ)) :=
    clm_ext fun v u => by simp [Dop_bv, colV_zero]
  exact DFunLike.congr_fun h x

private lemma Dop_neg_cancel {n : ℕ} (z : Fin n → ℂ) (x : Hilbert (Fin n → ℕ)) :
    Dop (-z) (Dop z x) = x := by
  rw [Dop_mul, ph_neg_self, one_smul, neg_add_cancel, Dop_zero]

/-- The displacement `D(z)` as a unitary of `ℓ²`, with inverse `D(-z)`. -/
private def Deq {n : ℕ} (z : Fin n → ℂ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ) :=
  { toLinearEquiv :=
      { toFun := Dop z
        map_add' := (Dop z).map_add
        map_smul' := (Dop z).map_smul
        invFun := Dop (-z)
        left_inv := Dop_neg_cancel z
        right_inv := fun x => by
          have h := Dop_neg_cancel (-z) x
          rwa [neg_neg] at h }
    norm_map' := (Dop z).norm_map }

private lemma Deq_apply {n : ℕ} (z : Fin n → ℂ) (x : Hilbert (Fin n → ℕ)) :
    Deq z x = Dop z x := rfl

/-! ### The characteristic function of a nuclear operator -/

/-- The displacement amplitude of the Weyl operator `W(ξ)`. -/
private def zetaOf {n : ℕ} (ξ : Fin n × Fin 2 → ℝ) : Fin n → ℂ :=
  fun j => (-(ξ (j, 1) : ℂ) + Complex.I * (ξ (j, 0) : ℂ)) / (Real.sqrt 2 : ℂ)

private lemma weyl_eq_Kd {n : ℕ} (ξ : Fin n × Fin 2 → ℝ) (u v : Fin n → ℕ) :
    oscillatorWeylKernel ξ u v = Kd (zetaOf ξ) u v := rfl

/-- The iterated series defining the characteristic function of a nuclear operator converge, and
`χ_A(ξ) = ∑ₖ ⟨rₖ, W(ξ) lₖ⟩`. -/
private lemma char_eq {n : ℕ} {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)}
    {l r : ℕ → Hilbert (Fin n → ℕ)} (hA : IsNuc A l r) (ξ : Fin n × Fin 2 → ℝ) :
    (∀ u, Summable (fun v => matOf A u v * oscillatorWeylKernel ξ v u)) ∧
    Summable (fun u => ∑' v, matOf A u v * oscillatorWeylKernel ξ v u) ∧
    oscillatorCharacteristic (matOf A) ξ = ∑' k, inner ℂ (r k) (Dop (zetaOf ξ) (l k)) := by
  have h1 : ∀ u : Fin n → ℕ, HasSum (fun v => matOf A u v * oscillatorWeylKernel ξ v u)
      (matOf (A ∘L ((Deq (zetaOf ξ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
        Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))) u u) := by
    intro u
    have h := clm_apply_hasSum A (Dop (zetaOf ξ) (bv u)) u
    have h' : matOf (A ∘L ((Deq (zetaOf ξ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
        Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))) u u = (A (Dop (zetaOf ξ) (bv u))) u := rfl
    rw [h']
    refine h.congr_fun fun v => ?_
    rw [Dop_bv, colV_apply, mul_comm]
    rfl
  have h2 := isNuc_trace (isNuc_comp (Deq (zetaOf ξ)) hA)
  have h3 : (fun u => ∑' v, matOf A u v * oscillatorWeylKernel ξ v u) = fun u =>
      matOf (A ∘L ((Deq (zetaOf ξ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
        Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))) u u := funext fun u => (h1 u).tsum_eq
  refine ⟨fun u => (h1 u).summable, ?_, ?_⟩
  · rw [h3]
    exact h2.summable
  · unfold oscillatorCharacteristic
    rw [h3, h2.tsum_eq]
    refine tsum_congr fun k => ?_
    rw [LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm, Deq_apply]

/-! ### The Weyl kernel entries as an orthogonal family of `L²(ℝ²ⁿ)` -/

private lemma dm_continuous (m k : ℕ) : Continuous (fun z : ℂ => displacementMatrix z m k) := by
  unfold displacementMatrix
  fun_prop

private lemma weyl_continuous {n : ℕ} (u v : Fin n → ℕ) :
    Continuous (fun ξ : Fin n × Fin 2 → ℝ => oscillatorWeylKernel ξ u v) := by
  unfold oscillatorWeylKernel
  refine continuous_finsetProd _ fun j _ => ?_
  refine (dm_continuous (u j) (v j)).comp ?_
  fun_prop

private lemma weyl_memLp {n : ℕ} (u v : Fin n → ℕ) :
    MemLp (fun ξ : Fin n × Fin 2 → ℝ => oscillatorWeylKernel ξ u v) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (weyl_continuous u v).aestronglyMeasurable]
  refine (weyl_orthogonality u v u v).1.norm.congr (ae_of_all _ fun ξ => ?_)
  simp [sq]

/-- The normalisation constant `(2π)^{n/2}`. -/
private def cN (n : ℕ) : ℝ := Real.sqrt ((2 * Real.pi) ^ n)

private lemma cN_pos (n : ℕ) : 0 < cN n := Real.sqrt_pos.mpr (by positivity)

private lemma cN_sq (n : ℕ) : cN n * cN n = (2 * Real.pi) ^ n :=
  Real.mul_self_sqrt (by positivity)

/-- The normalised Weyl kernel entries `ξ ↦ (2π)^{-n/2} W(ξ)_{vu}`, indexed by `(u, v)`, as elements
of `L²(ℝ²ⁿ)`. -/
private def Efam {n : ℕ} (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    Lp ℂ 2 (volume : Measure (Fin n × Fin 2 → ℝ)) :=
  (((cN n)⁻¹ : ℝ) : ℂ) • (weyl_memLp p.2 p.1).toLp _

private lemma Efam_coe {n : ℕ} (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    (Efam p : (Fin n × Fin 2 → ℝ) → ℂ) =ᵐ[volume]
      fun ξ => (((cN n)⁻¹ : ℝ) : ℂ) * oscillatorWeylKernel ξ p.2 p.1 := by
  unfold Efam
  filter_upwards [Lp.coeFn_smul (((cN n)⁻¹ : ℝ) : ℂ) ((weyl_memLp p.2 p.1).toLp _),
    (weyl_memLp p.2 p.1).coeFn_toLp] with ξ h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]

private lemma Efam_orthonormal {n : ℕ} : Orthonormal ℂ (Efam (n := n)) := by
  classical
  rw [orthonormal_iff_ite]
  intro p q
  rw [MeasureTheory.L2.inner_def]
  have h1 : ∫ ξ, inner ℂ ((Efam p : (Fin n × Fin 2 → ℝ) → ℂ) ξ)
        ((Efam q : (Fin n × Fin 2 → ℝ) → ℂ) ξ) =
      ∫ ξ : Fin n × Fin 2 → ℝ, ((((cN n)⁻¹ * (cN n)⁻¹ : ℝ)) : ℂ) *
        (oscillatorWeylKernel ξ q.2 q.1 * star (oscillatorWeylKernel ξ p.2 p.1)) := by
    refine integral_congr_ae ?_
    filter_upwards [Efam_coe p, Efam_coe q] with ξ h1 h2
    rw [h1, h2]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.star_def]
    push_cast
    ring
  rw [h1, integral_const_mul, (weyl_orthogonality q.2 q.1 p.2 p.1).2]
  by_cases h : p = q
  · subst h
    simp only [and_self, if_true]
    rw [← Complex.ofReal_mul]
    have : (cN n)⁻¹ * (cN n)⁻¹ * (2 * Real.pi) ^ n = 1 := by
      rw [← cN_sq n]
      have := (cN_pos n).ne'
      field_simp
    rw [this, Complex.ofReal_one]
  · have h' : ¬ (q.2 = p.2 ∧ q.1 = p.1) := fun hh => h (Prod.ext hh.2.symm hh.1.symm)
    simp [h, h']

/-- The Weyl transform as an isometry `ℓ²(ℕⁿ × ℕⁿ) → L²(ℝ²ⁿ)`. -/
private def Vop {n : ℕ} : Hilbert ((Fin n → ℕ) × (Fin n → ℕ)) →ₗᵢ[ℂ]
    Lp ℂ 2 (volume : Measure (Fin n × Fin 2 → ℝ)) :=
  (Efam_orthonormal (n := n)).orthogonalFamily.linearIsometry

private lemma Vop_bv {n : ℕ} (p : (Fin n → ℕ) × (Fin n → ℕ)) : Vop (bv p) = Efam p := by
  classical
  unfold Vop bv
  rw [OrthogonalFamily.linearIsometry_apply_single]
  simp

private lemma Vop_hasSum {n : ℕ} (c : Hilbert ((Fin n → ℕ) × (Fin n → ℕ))) :
    HasSum (fun p => c p • Efam p) (Vop c) := by
  have h := (Vop (n := n)).toContinuousLinearMap.hasSum (hasSum_bv c)
  simpa [Vop_bv] using h

/-! ### Identification of an `L²` limit with a pointwise limit -/

/-- If `F i → G` in `L²` along a countably generated filter, `f i` is a representative of `F i`, and
`f i → g` pointwise, then `g` is a representative of `G`. -/
private lemma ae_eq_of_tendsto_Lp {α ι : Type} [MeasurableSpace α] {μ : Measure α}
    {u : Filter ι} [u.NeBot] [u.IsCountablyGenerated]
    {F : ι → Lp ℂ 2 μ} {G : Lp ℂ 2 μ} (hF : Filter.Tendsto F u (nhds G))
    {f : ι → α → ℂ} (hf : ∀ i, (F i : α → ℂ) =ᵐ[μ] f i) {g : α → ℂ}
    (hg : ∀ x, Filter.Tendsto (fun i => f i x) u (nhds (g x))) : (G : α → ℂ) =ᵐ[μ] g := by
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae'
  have h2 : ∀ᵐ x ∂μ, ∀ i : ℕ, (F (ns i) : α → ℂ) x = f (ns i) x :=
    ae_all_iff.mpr fun i => hf (ns i)
  filter_upwards [hae, h2] with x hx h2x
  refine tendsto_nhds_unique hx ?_
  refine ((hg x).comp hns).congr fun i => ?_
  exact (h2x i).symm

/-- A finite sum in `L²` is represented by the pointwise sum of the representatives. -/
private lemma coeFn_finset_sum {α ι : Type} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    (F : ι → Lp ℂ 2 μ) :
    ((∑ i ∈ s, F i : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ] fun x => ∑ i ∈ s, (F i : α → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 μ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s, F i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

/-! ### Trace-class arrays are Hilbert–Schmidt -/

private lemma lp_sq_summable {I : Type} (a : Hilbert I) : Summable (fun u => ‖a u‖ ^ 2) := by
  have h := (lp.memℓp a).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simpa using h

private lemma lp_norm_sq {I : Type} (a : Hilbert I) : ‖a‖ ^ 2 = ∑' u, ‖a u‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) a
  simpa using h

private lemma tens_memℓp {I : Type} (a b : Hilbert I) :
    Memℓp (fun p : I × I => b p.1 * star (a p.2)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  refine ((lp_sq_summable b).mul_of_nonneg (lp_sq_summable a) (fun _ => by positivity)
    (fun _ => by positivity)).congr fun p => ?_
  simp [mul_pow]

/-- The array `(u, v) ↦ b u * conj (a v)` of the rank-one operator `|b⟩⟨a|`, in `ℓ²(I × I)`. -/
private def tens {I : Type} (a b : Hilbert I) : Hilbert (I × I) :=
  ⟨fun p : I × I => b p.1 * star (a p.2), tens_memℓp a b⟩

private lemma tens_apply {I : Type} (a b : Hilbert I) (p : I × I) :
    tens a b p = b p.1 * star (a p.2) := rfl

private lemma tens_norm {I : Type} (a b : Hilbert I) : ‖tens a b‖ = ‖b‖ * ‖a‖ := by
  have h : ‖tens a b‖ ^ 2 = (‖b‖ * ‖a‖) ^ 2 := by
    rw [lp_norm_sq, mul_pow, lp_norm_sq b, lp_norm_sq a]
    have h1 : Summable (fun u => ‖(‖b u‖ ^ 2 : ℝ)‖) := by simpa using lp_sq_summable b
    have h2 : Summable (fun u => ‖(‖a u‖ ^ 2 : ℝ)‖) := by simpa using lp_sq_summable a
    rw [tsum_mul_tsum_of_summable_norm h1 h2]
    refine tsum_congr fun p => ?_
    simp [tens_apply, mul_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h

/-- The coefficient array of a nuclear operator is square summable. -/
private lemma exists_hs {I : Type} {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I}
    (h : IsNuc A l r) : ∃ c : Hilbert (I × I), ∀ p : I × I, c p = matOf A p.1 p.2 := by
  have hs : Summable (fun k => tens (r k) (l k)) := by
    refine Summable.of_norm ?_
    refine h.1.congr fun k => ?_
    rw [tens_norm]
  refine ⟨∑' k, tens (r k) (l k), fun p => ?_⟩
  have h2 := (innerSL ℂ (bv p)).hasSum hs.hasSum
  simp only [innerSL_apply_apply, inner_bv_left] at h2
  exact h2.unique (isNuc_entry h p.1 p.2)

/-! ### Finite truncations -/

/-- The truncation of a vector to the coordinates in a finite set. -/
private def trunc {I : Type} (F : Finset I) (x : Hilbert I) : Hilbert I := ∑ u ∈ F, x u • bv u

private lemma trunc_tendsto {I : Type} (x : Hilbert I) :
    Filter.Tendsto (fun F : Finset I => trunc F x) Filter.atTop (nhds x) := hasSum_bv x

private lemma trunc_norm_le {I : Type} (F : Finset I) (x : Hilbert I) : ‖trunc F x‖ ≤ ‖x‖ := by
  classical
  have h1 : trunc F x = ∑ u ∈ F, lp.single 2 u (x u) := by
    unfold trunc bv
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  have h2 := lp.norm_sum_single (p := 2) (E := fun _ : I => ℂ) (by norm_num) (fun u => x u) F
  rw [← h1] at h2
  have h3 : ‖trunc F x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h4 : ‖trunc F x‖ ^ 2 = ∑ u ∈ F, ‖x u‖ ^ 2 := by simpa using h2
    rw [h4]
    exact lp_sum_sq_le x F
  exact le_of_sq_le_sq h3 (norm_nonneg _)

private lemma trunc_inner {n : ℕ} (z : Fin n → ℂ) (a b : Hilbert (Fin n → ℕ))
    (F : Finset (Fin n → ℕ)) :
    inner ℂ (trunc F a) (Dop z (trunc F b)) = ∑ u ∈ F, ∑ v ∈ F, b u * star (a v) * Kd z v u := by
  unfold trunc
  rw [sum_inner, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul, inner_smul_left, inner_smul_right, Dop_bv, inner_bv_left, colV_apply,
    Complex.star_def]
  ring

/-! ### The characteristic function as a Weyl transform -/

/-- The truncated double sums of the Weyl pairing converge to the characteristic function. -/
private lemma char_trunc_tendsto {n : ℕ} {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)}
    {l r : ℕ → Hilbert (Fin n → ℕ)} (hA : IsNuc A l r) (ξ : Fin n × Fin 2 → ℝ) :
    Filter.Tendsto (fun F : Finset (Fin n → ℕ) =>
        ∑ u ∈ F, ∑ v ∈ F, matOf A u v * oscillatorWeylKernel ξ v u) Filter.atTop
      (nhds (oscillatorCharacteristic (matOf A) ξ)) := by
  rw [(char_eq hA ξ).2.2]
  have h1 : ∀ F : Finset (Fin n → ℕ),
      ∑ u ∈ F, ∑ v ∈ F, matOf A u v * oscillatorWeylKernel ξ v u =
        ∑' k, inner ℂ (trunc F (r k)) (Dop (zetaOf ξ) (trunc F (l k))) := by
    intro F
    have h2 : HasSum (fun k => ∑ u ∈ F, ∑ v ∈ F, l k u * star (r k v) * Kd (zetaOf ξ) v u)
        (∑ u ∈ F, ∑ v ∈ F, matOf A u v * oscillatorWeylKernel ξ v u) :=
      hasSum_sum fun u _ => hasSum_sum fun v _ => (isNuc_entry hA u v).mul_right _
    rw [← h2.tsum_eq]
    refine tsum_congr fun k => ?_
    rw [trunc_inner]
  simp only [h1]
  refine tendsto_tsum_of_dominated_convergence (bound := fun k => ‖l k‖ * ‖r k‖) hA.1
    (fun k => ?_) ?_
  · exact (trunc_tendsto (r k)).inner
      (((Dop (zetaOf ξ)).continuous.tendsto _).comp (trunc_tendsto (l k)))
  · refine Filter.Eventually.of_forall fun F k => ?_
    calc ‖inner ℂ (trunc F (r k)) (Dop (zetaOf ξ) (trunc F (l k)))‖
        ≤ ‖trunc F (r k)‖ * ‖Dop (zetaOf ξ) (trunc F (l k))‖ := norm_inner_le_norm _ _
      _ = ‖trunc F (r k)‖ * ‖trunc F (l k)‖ := by rw [LinearIsometry.norm_map]
      _ ≤ ‖r k‖ * ‖l k‖ :=
          mul_le_mul (trunc_norm_le _ _) (trunc_norm_le _ _) (norm_nonneg _) (norm_nonneg _)
      _ = ‖l k‖ * ‖r k‖ := mul_comm _ _

/-- The characteristic function of a nuclear operator is, almost everywhere, `(2π)^{n/2}` times the
Weyl transform of its coefficient array. -/
private lemma char_ae {n : ℕ} {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)}
    {l r : ℕ → Hilbert (Fin n → ℕ)} (hA : IsNuc A l r)
    (c : Hilbert ((Fin n → ℕ) × (Fin n → ℕ)))
    (hc : ∀ p : (Fin n → ℕ) × (Fin n → ℕ), c p = matOf A p.1 p.2) :
    (Vop c : (Fin n × Fin 2 → ℝ) → ℂ) =ᵐ[volume]
      fun ξ => (((cN n)⁻¹ : ℝ) : ℂ) * oscillatorCharacteristic (matOf A) ξ := by
  classical
  refine ae_eq_of_tendsto_Lp (u := (Filter.atTop : Filter (Finset (Fin n → ℕ))))
    (F := fun F => ∑ p ∈ F ×ˢ F, c p • Efam p)
    (f := fun F ξ => (((cN n)⁻¹ : ℝ) : ℂ) *
      ∑ u ∈ F, ∑ v ∈ F, matOf A u v * oscillatorWeylKernel ξ v u) ?_ ?_ ?_
  · exact (Vop_hasSum c).comp (Filter.tendsto_finsetProd_atTop.comp Filter.tendsto_atTop_diagonal)
  · intro F
    have h1 : ∀ᵐ ξ : Fin n × Fin 2 → ℝ, ∀ p : (Fin n → ℕ) × (Fin n → ℕ),
        ((c p • Efam p : Lp ℂ 2 (volume : Measure (Fin n × Fin 2 → ℝ))) :
            (Fin n × Fin 2 → ℝ) → ℂ) ξ =
          c p * ((((cN n)⁻¹ : ℝ) : ℂ) * oscillatorWeylKernel ξ p.2 p.1) := by
      refine ae_all_iff.mpr fun p => ?_
      filter_upwards [Lp.coeFn_smul (c p) (Efam p), Efam_coe p] with ξ h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    filter_upwards [coeFn_finset_sum (F ×ˢ F) (fun p => c p • Efam p), h1] with ξ h2 h3
    rw [h2, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [h3, hc]
    ring
  · intro ξ
    exact (char_trunc_tendsto hA ξ).const_mul _

private lemma cN_cancel (n : ℕ) (x y : ℂ) :
    (((2 * Real.pi) ^ n : ℝ) : ℂ) * ((((cN n)⁻¹ : ℝ) : ℂ) * x * ((((cN n)⁻¹ : ℝ) : ℂ) * y)) =
      x * y := by
  have h : (((2 * Real.pi) ^ n : ℝ) : ℂ) * (((cN n)⁻¹ : ℝ) : ℂ) * (((cN n)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← cN_sq n]
    have := (cN_pos n).ne'
    rw [show cN n * cN n * (cN n)⁻¹ * (cN n)⁻¹ = 1 by field_simp]
    exact Complex.ofReal_one
  calc (((2 * Real.pi) ^ n : ℝ) : ℂ) * ((((cN n)⁻¹ : ℝ) : ℂ) * x * ((((cN n)⁻¹ : ℝ) : ℂ) * y))
      = ((((2 * Real.pi) ^ n : ℝ) : ℂ) * (((cN n)⁻¹ : ℝ) : ℂ) * (((cN n)⁻¹ : ℝ) : ℂ)) * (x * y) := by
        ring
    _ = x * y := by rw [h, one_mul]

theorem solution {n : ℕ} (A B : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (hA : IsTraceClass A) (hB : IsTraceClass B) :
    OscillatorCharacteristicSummable A ∧ OscillatorCharacteristicSummable B ∧
    (∀ u, Summable (fun v => A u v * star (B u v))) ∧
    Summable (fun u => ∑' v, A u v * star (B u v)) ∧
    Integrable (fun ξ : Fin n × Fin 2 → ℝ =>
      oscillatorCharacteristic A ξ * star (oscillatorCharacteristic B ξ)) ∧
    ∫ ξ : Fin n × Fin 2 → ℝ, oscillatorCharacteristic A ξ * star (oscillatorCharacteristic B ξ) =
      (((2 * Real.pi) ^ n : ℝ) : ℂ) * ∑' u, ∑' v, A u v * star (B u v) := by
  obtain ⟨TA, lA, rA, hTA, rfl⟩ := exists_op A hA
  obtain ⟨TB, lB, rB, hTB, rfl⟩ := exists_op B hB
  obtain ⟨cA, hcA⟩ := exists_hs hTA
  obtain ⟨cB, hcB⟩ := exists_hs hTB
  -- the Hilbert–Schmidt pairing
  have hterm : ∀ p : (Fin n → ℕ) × (Fin n → ℕ),
      inner ℂ (cB p) (cA p) = matOf TA p.1 p.2 * star (matOf TB p.1 p.2) := by
    intro p
    rw [hcA, hcB]
    simp
  have hsum : Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) =>
      matOf TA p.1 p.2 * star (matOf TB p.1 p.2)) :=
    (lp.summable_inner (𝕜 := ℂ) cB cA).congr hterm
  have hpair : inner ℂ cB cA = ∑' u, ∑' v, matOf TA u v * star (matOf TB u v) := by
    rw [lp.inner_eq_tsum, tsum_congr hterm]
    exact hsum.tsum_prod
  -- the characteristic functions as Weyl transforms
  have hae : (fun ξ : Fin n × Fin 2 → ℝ => oscillatorCharacteristic (matOf TA) ξ *
      star (oscillatorCharacteristic (matOf TB) ξ)) =ᵐ[volume]
      fun ξ => (((2 * Real.pi) ^ n : ℝ) : ℂ) *
        inner ℂ ((Vop cB : (Fin n × Fin 2 → ℝ) → ℂ) ξ) ((Vop cA : (Fin n × Fin 2 → ℝ) → ℂ) ξ) := by
    filter_upwards [char_ae hTA cA hcA, char_ae hTB cB hcB] with ξ h1 h2
    rw [h1, h2]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.star_def]
    rw [cN_cancel]
  refine ⟨fun ξ => ⟨(char_eq hTA ξ).1, (char_eq hTA ξ).2.1⟩,
    fun ξ => ⟨(char_eq hTB ξ).1, (char_eq hTB ξ).2.1⟩,
    fun u => hsum.prod_factor u, hsum.prod, ?_, ?_⟩
  · exact ((L2.integrable_inner (Vop cB) (Vop cA)).const_mul _).congr hae.symm
  · rw [integral_congr_ae hae, integral_const_mul, ← L2.inner_def, LinearIsometry.inner_map_map,
      hpair]
