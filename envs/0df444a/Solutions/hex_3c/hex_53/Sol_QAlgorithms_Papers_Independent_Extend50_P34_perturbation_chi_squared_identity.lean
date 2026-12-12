-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P34.perturbation_chi_squared_identity
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:44:41.476491+00:00
-- url     : https://prove2.me/submissions/44f323c4-54d4-4857-a108-dda06f649d69

import Definitions.hex_0f.hex_a7.Def_QAlgorithms_Papers_Independent_Extend50_P34
import Theorems.hex_65.hex_75.Thm_KWSpectrum_Estimator_eq_17
import Theorems.hex_d3.hex_f1.Thm_KWSpectrum_Estimator_eq_20
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections
import Theorems.hex_9d.hex_ce.Thm_MFInterchange_lemma_2_4
import Theorems.hex_58.hex_2f.Thm_QAlgorithms_Papers_Independent_Extend50_P34_character_convolution_identity

set_option maxRecDepth 1024
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Elementwise
open QAlgorithms QAlgorithms.Schur MeasureTheory
open QAlgorithms.Papers.Independent.Extend50.P34

namespace PerturbationChiSquared

private abbrev diagR {d : ℕ} (p : Fin d → ℝ) := Matrix.diagonal (fun i => (p i : ℂ))

private abbrev TMat (d : ℕ) (ι : Type*) := Matrix (ι → Fin d) (ι → Fin d) ℂ

private lemma schurAt_eq {d n : ℕ} (Y : Partition d n) (p : Fin d → ℝ) :
    schurAt Y.val p = MvPolynomial.eval p (schurPolynomial Y) := by
  unfold schurAt extendedSchurPolynomial
  rw [dif_pos Y.property.2]
  rfl

private lemma schurAt_scale {d n : ℕ} (Y : Partition d n) (t : ℝ) (p : Fin d → ℝ) :
    schurAt Y.val (fun i => t * p i) = t ^ n * schurAt Y.val p := by
  simp only [schurAt_eq Y, schurPolynomial, map_sum, map_prod, MvPolynomial.eval_X,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    show Y.val.cells.card = n from Y.property.1, Finset.mul_sum]

private lemma schurDimension_pos {d n : ℕ} (Y : Partition d n) : 0 < schurDimension Y := by
  classical
  let T : Y.val.cells → Fin d := fun a => ⟨a.val.1,
    (YoungDiagram.mem_iff_lt_colLen.mp a.property).trans_le
      ((Y.val.colLen_anti 0 a.val.2 (Nat.zero_le _)).trans Y.property.2)⟩
  have hT : IsSemistandardFilling Y T := by
    intro a b
    exact ⟨fun h _ => h.le, fun _ h => h⟩
  have hn : 0 < (Finset.univ.filter (IsSemistandardFilling Y)).card :=
    Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩⟩
  unfold schurDimension
  simp only [schurPolynomial, map_sum, map_prod, MvPolynomial.eval_X, Finset.prod_const_one,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hn

private lemma trace_projector_diag {d n : ℕ} (Y : Partition d n) (p : Fin d → ℝ) :
    (isotypicProjector Y * piKron n (diagR p)).trace =
      ((schurAt Y.val p * (Module.finrank ℂ (spechtSpace Y) : ℝ) : ℝ) : ℂ) := by
  have h20 := KWSpectrum.Estimator.eq_20 Y 1 (one_mem _) p
  simp only [Matrix.one_mul, star_one, Matrix.mul_one] at h20
  rw [Matrix.trace_mul_comm, KWSpectrum.Estimator.eq_17, h20, schurAt_eq Y]
  push_cast
  rfl

private lemma piKron_one {d n : ℕ} : piKron n (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  apply Matrix.ext
  intro x y
  simp [piKron, Matrix.one_apply, Finset.prod_boole, funext_iff]

private lemma trace_projector {d n : ℕ} (Y : Partition d n) :
    (isotypicProjector Y).trace =
      ((schurDimension Y * (Module.finrank ℂ (spechtSpace Y) : ℝ) : ℝ) : ℂ) := by
  have h := trace_projector_diag Y (fun _ => 1)
  have hD : diagR (fun _ : Fin d => 1) = 1 := by simp [diagR]
  simpa [hD, piKron_one, schurAt_eq Y, schurDimension] using h

private lemma swSpectrum_eq {d n : ℕ} (Y : Partition d n) (p : Fin d → ℝ) :
    swSpectrum p Y = schurAt Y.val p * (Module.finrank ℂ (spechtSpace Y) : ℝ) := by
  change (isotypicProjector Y * piKron n (diagR p)).trace.re = _
  rw [trace_projector_diag, Complex.ofReal_re]

private def projected {d n : ℕ} (p : Fin d → ℝ) : TMat d (Fin n) :=
  ∑ Y : Partition d n,
    (↑(schurAt Y.val p / schurDimension Y) : ℂ) • isotypicProjector Y

private lemma piKron_mul {d : ℕ} (n : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    piKron n (A * B) = piKron n A * piKron n B := by
  ext x y
  simp only [piKron, Matrix.mul_apply, Matrix.of_apply, Fintype.prod_sum,
    Finset.prod_mul_distrib]

private lemma trace_piKron {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (piKron n A).trace = A.trace ^ n := by
  simp only [Matrix.trace, Matrix.diag_apply, piKron, Matrix.of_apply, Fintype.sum_pow]

private lemma piKron_perm_commute {d n : ℕ} (p : Equiv.Perm (Fin n))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    Commute (tensorPermutation d n p) (piKron n A) := by
  classical
  apply Matrix.ext
  intro x y
  simp only [Matrix.mul_apply, piKron, tensorPermutation, Matrix.of_apply, ite_mul, mul_ite,
    one_mul, zero_mul, mul_one, mul_zero]
  have h (z : Fin n → Fin d) : x = z ∘ p.symm ↔ z = x ∘ p := by
    constructor <;> intro he <;> funext i
    · simpa using (congrFun he (p i)).symm
    · simpa using (congrFun he (p.symm i)).symm
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true, Function.comp_apply]
  simpa only [Equiv.symm_apply_apply] using
    (Equiv.prod_comp p (fun i => A (x i) (y (p.symm i))))

private abbrev UGroup (d : ℕ) := Matrix.unitaryGroup (Fin d) ℂ

private local instance matrixContinuousENorm {ι : Type*} [Fintype ι] :
    ContinuousENorm (Matrix ι ι ℂ) := SeminormedAddGroup.toContinuousENorm

private local instance haarFinite (d : ℕ) : IsFiniteMeasure (unitaryHaar d) := by
  unfold unitaryHaar
  infer_instance

private local instance haarLeftInvariant (d : ℕ) : (unitaryHaar d).IsMulLeftInvariant := by
  unfold unitaryHaar
  infer_instance

private lemma haar_univ (d : ℕ) : unitaryHaar d Set.univ = 1 := Measure.haarMeasure_self

private def rotated {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (U : UGroup d) :=
  (U : Matrix (Fin d) (Fin d) ℂ) * A * star (U : Matrix (Fin d) (Fin d) ℂ)

private lemma rotated_continuous {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Continuous (rotated A) :=
  (continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.matrix_conjTranspose

private lemma rotated_mul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (V U : UGroup d) :
    rotated A (V * U) = rotated (rotated A U) V := by
  simp only [rotated, Submonoid.coe_mul, star_mul, mul_assoc]

private def twirled {d : ℕ} (n : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) : TMat d (Fin n) :=
  ∫ U : UGroup d, piKron n (rotated A U) ∂unitaryHaar d

private lemma twirled_integrable {d : ℕ} (n : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    Integrable (fun U => piKron n (rotated A U)) (unitaryHaar d) := by
  have hc : Continuous (fun U => piKron n (rotated A U)) :=
    continuous_matrix fun x y => by
      change Continuous fun U : UGroup d => ∏ i : Fin n, rotated A U (x i) (y i)
      exact continuous_finsetProd _ fun i _ => (rotated_continuous A).matrix_elem (x i) (y i)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma twirled_conj_inv {d : ℕ} (n : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (V : UGroup d) :
    piKron n (V : Matrix (Fin d) (Fin d) ℂ) * twirled n A *
      piKron n (star (V : Matrix (Fin d) (Fin d) ℂ)) = twirled n A := by
  let L := ((LinearMap.mulRight ℂ (piKron n (star (V : Matrix (Fin d) (Fin d) ℂ)))).comp
    (LinearMap.mulLeft ℂ (piKron n (V : Matrix (Fin d) (Fin d) ℂ)))).toContinuousLinearMap
  change L (∫ U : UGroup d, piKron n (rotated A U) ∂unitaryHaar d) = _
  erw [← L.integral_comp_comm (twirled_integrable n A)]
  change (∫ U : UGroup d, piKron n (V : Matrix (Fin d) (Fin d) ℂ) * piKron n (rotated A U) *
    piKron n (star (V : Matrix (Fin d) (Fin d) ℂ)) ∂unitaryHaar d) = _
  simp_rw [← piKron_mul]
  change (∫ U : UGroup d, piKron n (rotated (rotated A U) V) ∂unitaryHaar d) = _
  simp_rw [← rotated_mul]
  exact integral_mul_left_eq_self (μ := unitaryHaar d)
    (fun U : UGroup d => piKron n (rotated A U)) V

private lemma twirled_commute {d : ℕ} (n : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (V : UGroup d) :
    Commute (piKron n (V : Matrix (Fin d) (Fin d) ℂ)) (twirled n A) := by
  have h := congrArg (· * piKron n (V : Matrix (Fin d) (Fin d) ℂ)) (twirled_conj_inv n A V)
  have hv : star (V : Matrix (Fin d) (Fin d) ℂ) * V = 1 := Unitary.star_mul_self_of_mem V.property
  change _ = _
  simpa only [mul_assoc, ← piKron_mul n (star (V : Matrix (Fin d) (Fin d) ℂ)) _,
    hv, piKron_one, mul_one] using h

private lemma twirled_perm_commute {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (p : Equiv.Perm (Fin n)) : Commute (tensorPermutation d n p) (twirled n A) := by
  let L := (LinearMap.mulLeft ℂ (tensorPermutation d n p)).toContinuousLinearMap
  let R := (LinearMap.mulRight ℂ (tensorPermutation d n p)).toContinuousLinearMap
  change L (∫ U : UGroup d, piKron n (rotated A U) ∂unitaryHaar d) =
    R (∫ U : UGroup d, piKron n (rotated A U) ∂unitaryHaar d)
  erw [← L.integral_comp_comm (twirled_integrable n A), ← R.integral_comp_comm (twirled_integrable n A)]
  exact congrArg (fun f : UGroup d → TMat d (Fin n) => ∫ U : UGroup d, f U ∂unitaryHaar d)
    (funext fun U => (piKron_perm_commute p (rotated A U)).eq)

private lemma twirled_span {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    twirled n A ∈ Submodule.span ℂ (Set.range (isotypicProjector (d := d) (n := n))) := by
  change twirled n A ∈ Submodule.span ℂ (Set.range (MFInterchange.Pi (d := d) (n := n)))
  rw [← MFInterchange.lemma_2_4 d n hd hn]
  change twirled n A ∈ Subalgebra.centralizer ℂ (Set.range _)
  apply (Subalgebra.mem_centralizer_iff ℂ).mpr
  rintro _ ⟨⟨V, p⟩, rfl⟩
  exact ((twirled_commute n A ⟨V.val, Matrix.specialUnitaryGroup_le_unitaryGroup V.property⟩).mul_left
    (twirled_perm_commute A p)).eq

private lemma spechtDim_ne_zero {d n : ℕ} (Y : Partition d n) :
    (Module.finrank ℂ (spechtSpace Y) : ℝ) ≠ 0 := by
  intro hd
  have h : Module.finrank ℂ (spechtSpace Y) = 0 := by exact_mod_cast hd
  exact (KWSpectrum.Estimator.eq_2_4_projections Y).1 (by simp [isotypicProjector, h])

private def tracePair {ι : Type*} [Fintype ι] (E : Matrix ι ι ℂ) :
    Matrix ι ι ℂ →L[ℂ] ℂ :=
  ((Matrix.traceLinearMap ι ℂ ℂ).comp (LinearMap.mulLeft ℂ E)).toContinuousLinearMap

private lemma tr_twirled_projector {d n : ℕ} (Y : Partition d n) (p : Fin d → ℝ) :
    (isotypicProjector Y * twirled n (diagR p)).trace =
      ((schurAt Y.val p * (Module.finrank ℂ (spechtSpace Y) : ℝ) : ℝ) : ℂ) := by
  change tracePair (isotypicProjector Y) (∫ U : UGroup d, piKron n (rotated (diagR p) U) ∂unitaryHaar d) = _
  erw [← (tracePair (isotypicProjector Y)).integral_comp_comm (twirled_integrable n (diagR p))]
  change (∫ U : UGroup d, (isotypicProjector Y * piKron n (rotated (diagR p) U)).trace ∂unitaryHaar d) = _
  have h (U : UGroup d) : (isotypicProjector Y * piKron n (rotated (diagR p) U)).trace =
      ((schurAt Y.val p * (Module.finrank ℂ (spechtSpace Y) : ℝ) : ℝ) : ℂ) := by
    rw [Matrix.trace_mul_comm, KWSpectrum.Estimator.eq_17, rotated, diagR,
      KWSpectrum.Estimator.eq_20 Y U.val U.property p, schurAt_eq Y]
    push_cast
    rfl
  simp_rw [h]
  simp [Measure.real, haar_univ]

private lemma tr_projector_linear_sum {d n : ℕ} (Y : Partition d n) (c : Partition d n → ℂ) :
    (isotypicProjector Y * (∑ Z, c Z • isotypicProjector Z)).trace =
      c Y * (isotypicProjector Y).trace := by
  classical
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem Y (Finset.mem_univ _) (fun Z _ hzy => ?_)]
  · rw [(KWSpectrum.Estimator.eq_2_4_projections Y).2.2.1]
  · rw [(KWSpectrum.Estimator.eq_2_4_projections Y).2.2.2.1 Z hzy]
    simp

/-- The averaged tensor power has a constant coefficient on each Schur–Weyl block. -/
private lemma twirled_eq_projected {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (p : Fin d → ℝ) :
    twirled n (diagR p) = projected p := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (twirled_span hd hn (diagR p))
  rw [← hc]
  refine Finset.sum_congr rfl fun Y _ => ?_
  have h := tr_twirled_projector Y p
  rw [← hc, tr_projector_linear_sum, trace_projector] at h
  have hm : (Module.finrank ℂ (spechtSpace Y) : ℂ) ≠ 0 := by exact_mod_cast spechtDim_ne_zero Y
  have hs : ((schurDimension Y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (schurDimension_pos Y).ne'
  congr 1
  push_cast at h ⊢
  apply (eq_div_iff hs).mpr
  apply mul_right_cancel₀ hm
  simpa only [mul_assoc] using h

private def overlap {d : ℕ} (p : Fin d → ℝ) (U : UGroup d) : ℂ :=
  (diagR p * rotated (diagR p) U).trace

private lemma continuous_overlap {d : ℕ} (p : Fin d → ℝ) : Continuous (overlap p) := by
  change Continuous (fun U => (diagR p * rotated (diagR p) U).trace)
  exact (tracePair (diagR p)).continuous.comp (rotated_continuous (diagR p))

private lemma integral_overlap_pow {d n : ℕ} (p : Fin d → ℝ) :
    (∫ U : UGroup d, overlap p U ^ n ∂unitaryHaar d) = (piKron n (diagR p) * twirled n (diagR p)).trace := by
  change _ = tracePair (piKron n (diagR p)) (∫ U : UGroup d, piKron n (rotated (diagR p) U) ∂unitaryHaar d)
  erw [← (tracePair (piKron n (diagR p))).integral_comp_comm (twirled_integrable n (diagR p))]
  congr 1
  funext U
  change overlap p U ^ n = (piKron n (diagR p) * piKron n (rotated (diagR p) U)).trace
  rw [← piKron_mul, trace_piKron]
  rfl

private lemma schur_moment {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (p : Fin d → ℝ) :
    (∫ U : UGroup d, overlap p U ^ n ∂unitaryHaar d) =
      (↑(∑ Y : Partition d n, (schurAt Y.val p)^2 *
        ((Module.finrank ℂ (spechtSpace Y) : ℝ) / schurDimension Y)) : ℂ) := by
  rw [integral_overlap_pow, twirled_eq_projected hd hn, projected]
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    Complex.ofReal_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [Matrix.trace_mul_comm, trace_projector_diag, ← Complex.ofReal_mul]
  congr 1
  ring

private def permUnitary {d : ℕ} (σ : Equiv.Perm (Fin d)) : UGroup d :=
  ⟨σ.permMatrix ℂ, Matrix.mem_unitaryGroup_iff.mpr (by
    change σ.permMatrix ℂ * (σ.permMatrix ℂ)ᴴ = 1
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one])⟩

private lemma rotated_perm_diag {d : ℕ} (σ : Equiv.Perm (Fin d))
    (A : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    rotated A (permUnitary σ) i i = A (σ i) (σ i) := by
  change (σ.permMatrix ℂ * A * (σ.permMatrix ℂ)ᴴ) i i = _
  simp [Matrix.mul_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.symm_apply_eq]

private lemma mean_diag_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    (∫ U : UGroup d, rotated A U i i ∂unitaryHaar d) =
      ∫ U : UGroup d, rotated A U j j ∂unitaryHaar d := by
  have h := integral_mul_left_eq_self (μ := unitaryHaar d)
    (fun U : UGroup d => rotated A U i i) (permUnitary (Equiv.swap i j))
  simp only [rotated_mul, rotated_perm_diag, Equiv.swap_apply_left] at h
  exact h.symm

private lemma integral_overlap_zero {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ)
    (hx : ∑ i, x i = 0) : (∫ U : UGroup d, overlap x U ∂unitaryHaar d) = 0 := by
  let j : Fin d := ⟨0, hd⟩
  have h (U : UGroup d) : overlap x U = ∑ i, (x i : ℂ) * rotated (diagR x) U i i := by
    simp [overlap, diagR, Matrix.trace]
  simp_rw [h]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, fun i => mean_diag_eq (diagR x) i j, ← Finset.sum_mul]
    simp [← Complex.ofReal_sum, hx]
  · intro i _
    exact (continuous_const.mul ((rotated_continuous (diagR x)).matrix_elem i i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private lemma diagR_add_one {d : ℕ} (x : Fin d → ℝ) :
    diagR (fun i => 1 + x i) = 1 + diagR x := by
  simp only [diagR, Complex.ofReal_add, Complex.ofReal_one]
  simpa only [Matrix.diagonal_one] using
    (Matrix.diagonal_add (fun _ : Fin d => (1 : ℂ)) (fun i => (x i : ℂ))).symm

private lemma trace_rotated {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (U : UGroup d) :
    (rotated A U).trace = A.trace := by
  unfold rotated
  rw [Matrix.trace_mul_comm, ← mul_assoc, Unitary.star_mul_self_of_mem U.property, one_mul]

private lemma overlap_add_one {d : ℕ} (x : Fin d → ℝ) (hx : ∑ i, x i = 0) (U : UGroup d) :
    overlap (fun i => 1 + x i) U = (d : ℂ) + overlap x U := by
  have hrot : rotated (1 + diagR x) U = 1 + rotated (diagR x) U := by
    simp [rotated, mul_add, add_mul, Unitary.mul_star_self_of_mem U.property]
  have ht : (diagR x).trace = 0 := by
    simp [diagR, ← Complex.ofReal_sum, hx]
  unfold overlap
  rw [diagR_add_one, hrot]
  simp [add_mul, mul_add, Matrix.trace_add, trace_rotated, ht]

private lemma integral_binomial_overlap {d n : ℕ} (hd : 0 < d) (x : Fin d → ℝ)
    (hx : ∑ i, x i = 0) :
    (∫ U : UGroup d, (overlap (fun i => 1 + x i) U / (d : ℂ)) ^ n ∂unitaryHaar d) - 1 =
      ∑ k ∈ Finset.Icc 1 n, (((n.choose k : ℕ) : ℂ) / (d : ℂ)^k) *
        ∫ U : UGroup d, (overlap x U)^k ∂unitaryHaar d := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h (U : UGroup d) : (overlap (fun i => 1 + x i) U / (d : ℂ)) ^ n =
      ∑ k ∈ Finset.range (n+1), ((n.choose k : ℂ) / (d : ℂ)^k) * (overlap x U)^k := by
    rw [overlap_add_one x hx, add_div, div_self hd0, add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, div_pow]
    ring
  simp_rw [h]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    have hr : Finset.range (n+1) = insert 0 (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hr, Finset.sum_insert (by simp)]
    simp [Measure.real, haar_univ]
  · intro k _
    exact (continuous_const.mul ((continuous_overlap x).pow k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private abbrev G (n : ℕ) := Equiv.Perm (Fin n)

private lemma cycle_quotient_card {n : ℕ} (p : G n) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid p)) = (fullCycle p).card := by
  classical
  let map (i : Fin n) : p.cycleFactorsFinset ⊕ Function.fixedPoints p :=
    if hi : i ∈ p.support then
      Sum.inl ⟨p.cycleOf i, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hi⟩
    else Sum.inr ⟨i, Equiv.Perm.notMem_support.mp hi⟩
  have same (i j : Fin n) : map i = map j ↔ p.SameCycle i j := by
    by_cases hi : i ∈ p.support <;> by_cases hj : j ∈ p.support
    · simp only [map, dif_pos hi, dif_pos hj, Sum.inl.injEq, Subtype.mk.injEq]
      exact (Equiv.Perm.sameCycle_iff_cycleOf_eq_of_mem_support hi hj).symm
    · simp only [map, dif_pos hi, dif_neg hj, reduceCtorEq, false_iff]
      exact fun h => hj (h.mem_support_iff.mp hi)
    · simp only [map, dif_pos hj, dif_neg hi, reduceCtorEq, false_iff]
      exact fun h => hi (h.mem_support_iff.mpr hj)
    · simp only [map, dif_neg hi, dif_neg hj, Sum.inr.injEq, Subtype.mk.injEq]
      exact ⟨fun h => h.sameCycle p, fun h => h.eq_of_left (Equiv.Perm.notMem_support.mp hi)⟩
  let lift : Quotient (Equiv.Perm.SameCycle.setoid p) →
      p.cycleFactorsFinset ⊕ Function.fixedPoints p :=
    Quotient.lift map fun i j h => (same i j).mpr h
  have hinj : Function.Injective lift := by
    intro x y
    induction x, y using Quotient.inductionOn₂ with
    | h i j => exact fun h => Quotient.sound ((same i j).mp h)
  have hsurj : Function.Surjective lift := by
    rintro (⟨q, hq⟩ | ⟨i, hi⟩)
    · have hc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hq).1
      obtain ⟨i, hi, _⟩ := hc
      have hi : i ∈ q.support := Equiv.Perm.mem_support.mpr hi
      have heq := Equiv.Perm.cycle_is_cycleOf hi hq
      have hp : i ∈ p.support := Equiv.Perm.support_cycleOf_le p i (heq ▸ hi)
      use Quotient.mk _ i
      simp only [lift, Quotient.lift_mk, map, dif_pos hp, Sum.inl.injEq, Subtype.mk.injEq]
      exact heq.symm
    · have hp := Equiv.Perm.notMem_support.mpr hi
      use Quotient.mk _ i
      simp [lift, map, hp]
  rw [Nat.card_congr (Equiv.ofBijective lift ⟨hinj, hsurj⟩)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe,
    Equiv.Perm.card_fixedPoints, Fintype.card_fin, fullCycle,
    Multiset.card_add, Multiset.card_replicate, Equiv.Perm.cycleType_def, Multiset.card_map,
    Finset.card_def]
  rw [← Equiv.Perm.cycleType_def, Equiv.Perm.sum_cycleType]
  rfl

private def coloring_equiv {n d : ℕ} (p : G n) :
    {x : Fin n → Fin d // x ∘ p = x} ≃ (Quotient (Equiv.Perm.SameCycle.setoid p) → Fin d) where
  toFun x := Quotient.lift x.1 (by
    intro i j h
    obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_pow_eq p (show p.SameCycle i j from h)
    have he (k : ℕ) : x.1 ((p ^ k) i) = x.1 i := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (congrFun x.2 ((p ^ k) i)).trans ih
    rw [← hm.2.2, he m])
  invFun f := ⟨fun i => f (Quotient.mk _ i), funext fun i =>
    congrArg f (Quotient.sound ((Equiv.Perm.SameCycle.refl p i).apply_left : p.SameCycle (p i) i))⟩
  left_inv x := Subtype.ext rfl
  right_inv f := funext fun q => Quotient.inductionOn q (fun _ => rfl)

/-- The fixed tensor words choose one letter independently on each cycle. -/
private lemma tensor_trace {n d : ℕ} (p : G n) :
    (tensorPermutation d n p).trace = (d : ℂ) ^ (fullCycle p).card := by
  classical
  unfold Matrix.trace
  simp only [Matrix.diag_apply, tensorPermutation, Matrix.of_apply]
  have hp (x : Fin n → Fin d) : x = x ∘ p.symm ↔ x ∘ p = x := by
    constructor <;> intro h <;> funext i
    · simpa using congrFun h (p i)
    · simpa using congrFun h (p.symm i)
  simp only [hp, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (Finset.univ.filter fun x : Fin n → Fin d => x ∘ p = x).card =
      d ^ (fullCycle p).card := by
    let Q := Quotient (Equiv.Perm.SameCycle.setoid p)
    let : Fintype Q := Fintype.ofFinite _
    have hc : Fintype.card {x : Fin n → Fin d // x ∘ p = x} =
        (Finset.univ.filter fun x : Fin n → Fin d => x ∘ p = x).card :=
      Fintype.card_subtype (fun x : Fin n → Fin d => x ∘ p = x)
    rw [← hc, Fintype.card_congr (coloring_equiv (d := d) p), Fintype.card_fun,
      Fintype.card_fin, ← Nat.card_eq_fintype_card, cycle_quotient_card]
  rw [hcard, Nat.cast_pow]


private lemma spechtCharacter_one {d n : ℕ} (Y : Partition d n) :
    spechtCharacter Y 1 = (Module.finrank ℂ (spechtSpace Y) : ℂ) := by
  unfold spechtCharacter
  have hL : leftRegular (1 : G n) = 1 := by
    apply Matrix.ext
    intro g h
    simp [leftRegular, Matrix.one_apply]
  rw [hL, Matrix.one_mul]
  let K := spechtSpace Y
  let P : EuclideanSpace ℂ (G n) →ₗ[ℂ] EuclideanSpace ℂ (G n) := K.starProjection.toLinearMap
  have htrace : LinearMap.trace ℂ _ P = (Module.finrank ℂ K : ℂ) := by
    have hP : P = K.subtype ∘ₗ K.orthogonalProjectionOnto.toLinearMap := rfl
    rw [hP, LinearMap.trace_comp_comm']
    have hid : K.orthogonalProjectionOnto.toLinearMap ∘ₗ K.subtype = LinearMap.id := by
      ext x
      simp
    rw [hid, LinearMap.trace_id]
  rw [← htrace, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (G n) ℂ)]
  simp [Matrix.trace, spechtProjection, P, K, ket, EuclideanSpace.basisFun_apply]

private lemma schurDimension_times_factorial {d n : ℕ} (hd : 0 < d) (Y : Partition d n) :
    schurDimension Y * (n.factorial : ℝ) =
      (Module.finrank ℂ (spechtSpace Y) : ℝ) * contentProduct d Y.val := by
  obtain ⟨L, hL, hheight⟩ := Y
  subst n
  let Y : Partition d L.card := ⟨L, rfl, hheight⟩
  let r : ℝ := Module.finrank ℂ (spechtSpace Y)
  have hr : r ≠ 0 := by
    intro hz
    have hh : Module.finrank ℂ (spechtSpace Y) = 0 := by
      dsimp only [r] at hz
      exact_mod_cast hz
    exact (KWSpectrum.Estimator.eq_2_4_projections Y).1 (by simp [isotypicProjector, hh])
  have hC : (∑ w : G L.card, character L w * (d : ℝ) ^ (fullCycle w).card) =
      r * contentProduct d L := by
    have h := character_convolution_identity L 1 d hd
    simp only [one_mul] at h
    have hf : (L.card.factorial : ℝ) ≠ 0 := by positivity
    have hc1 : character L 1 = r := by
      change (spechtCharacter (ownShape L) 1).re = r
      rw [spechtCharacter_one]
      exact Complex.natCast_re _
    rw [hc1] at h
    exact (div_left_inj' hf).mp h
  have ht : (isotypicProjector Y).trace.re =
      r / (L.card.factorial : ℝ) * (∑ w : G L.card, character L w * (d : ℝ) ^ (fullCycle w).card) := by
    rw [isotypicProjector, Matrix.trace_smul, Matrix.trace_sum]
    simp only [Matrix.trace_smul, tensor_trace, smul_eq_mul]
    rw [← Equiv.sum_comp (Equiv.inv (G L.card))]
    simp only [Equiv.inv_apply, inv_inv, fullCycle, Equiv.Perm.cycleType_inv]
    have hc (w : G L.card) : w⁻¹.support.card = w.support.card := by simp
    simp only [hc, ← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_pow,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum, mul_zero, zero_mul,
      sub_zero, character, r, Y, ownShape]
    rfl
  rw [hC, trace_projector, Complex.ofReal_re] at ht
  have hf : (L.card.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hf] at ht
  change schurDimension Y * _ = r * _
  apply mul_right_cancel₀ hr
  linear_combination ht

private lemma schurDimension_quotient {d n : ℕ} (hd : 0 < d) (Y : Partition d n) :
    (Module.finrank ℂ (spechtSpace Y) : ℝ) / schurDimension Y =
      (n.factorial : ℝ) / contentProduct d Y.val := by
  have h := schurDimension_times_factorial hd Y
  have hs := (schurDimension_pos Y).ne'
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hp : contentProduct d Y.val ≠ 0 := by
    intro hp
    rw [hp, mul_zero] at h
    exact (mul_ne_zero hs hf) h
  exact (div_eq_div_iff hs hp).mpr (h.symm.trans (mul_comm _ _))

private lemma partition_nonempty {d : ℕ} (hd : 0 < d) (n : ℕ) : Nonempty (Partition d n) := by
  let L := YoungDiagram.ofRowLens [n] ((List.pairwise_singleton (· ≥ ·) n).sortedGE)
  have hmem (i j : ℕ) : (i, j) ∈ L ↔ i = 0 ∧ j < n := by
    rw [YoungDiagram.mem_ofRowLens]
    constructor
    · rintro ⟨hi, hj⟩
      have h : i = 0 := by simpa using hi
      subst i
      exact ⟨rfl, hj⟩
    · rintro ⟨rfl, hj⟩
      exact ⟨by simp, hj⟩
  refine ⟨⟨L, ?_, ?_⟩⟩
  · change L.cells.card = n
    rw [← Finset.card_range n]
    refine Finset.card_bij (fun c _ => c.2) ?_ ?_ ?_
    · intro c hc
      exact Finset.mem_range.mpr ((hmem c.1 c.2).mp hc).2
    · intro c hc c' hc' h
      exact Prod.ext (((hmem c.1 c.2).mp hc).1.trans ((hmem c'.1 c'.2).mp hc').1.symm) h
    · intro j hj
      exact ⟨(0, j), (hmem 0 j).mpr ⟨rfl, Finset.mem_range.mp hj⟩, rfl⟩
  · by_contra! h
    have hb : (d, 0) ∈ L := YoungDiagram.mem_iff_lt_colLen.mpr h
    exact hd.ne' ((hmem d 0).mp hb).1

private lemma swSpectrum_sum {d n : ℕ} (hd : 0 < d) (p : Fin d → ℝ) (hp : ∑ i, p i = 1) :
    (∑ Y : Partition d n, swSpectrum p Y) = 1 := by
  obtain ⟨Y₀⟩ := partition_nonempty hd n
  change (∑ Y : Partition d n, (isotypicProjector Y * piKron n (diagR p)).trace.re) = 1
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul,
    (KWSpectrum.Estimator.eq_2_4_projections Y₀).2.2.2.2.1, one_mul, trace_piKron]
  simp [diagR, ← Complex.ofReal_sum, hp]

private lemma unif_sum {d : ℕ} (hd : 0 < d) : ∑ i, unif d i = 1 := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp [unif, Finset.sum_const, hd0]

private lemma perturbed_sum {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) (hx : ∑ i, x i = 0) :
    ∑ i, perturbed x i = 1 := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp [perturbed, ← Finset.sum_div, Finset.sum_add_distrib, hx, hd0]

private lemma unif_mass_eq {d n : ℕ} (Y : Partition d n) : swSpectrum (unif d) Y =
    (1 / (d : ℝ))^n * schurDimension Y * (Module.finrank ℂ (spechtSpace Y) : ℝ) := by
  rw [swSpectrum_eq, show unif d = (fun _ => (1 / (d : ℝ)) * (1 : ℝ)) from by funext i; rw [mul_one]; rfl,
    schurAt_scale Y, schurAt_eq Y, schurDimension]

private lemma perturbed_mass_eq {d n : ℕ} (x : Fin d → ℝ) (Y : Partition d n) :
    swSpectrum (perturbed x) Y = (1 / (d : ℝ))^n * schurAt Y.val (fun i => 1 + x i) *
      (Module.finrank ℂ (spechtSpace Y) : ℝ) := by
  rw [swSpectrum_eq, show perturbed x = (fun i => (1 / (d : ℝ)) * (1 + x i)) from by
    funext i; simp [perturbed, div_eq_mul_inv, mul_comm], schurAt_scale Y]

private lemma chiSq_schur_sum {d n : ℕ} (hd : 0 < d) (x : Fin d → ℝ) (hx : ∑ i, x i = 0) :
    chiSq (swSpectrum (n := n) (perturbed x)) (swSpectrum (n := n) (unif d)) =
      (1 / (d : ℝ))^n * ∑ Y : Partition d n,
        (schurAt Y.val (fun i => 1 + x i))^2 *
          ((Module.finrank ℂ (spechtSpace Y) : ℝ) / schurDimension Y) - 1 := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  let P := swSpectrum (n := n) (perturbed x)
  let Q := swSpectrum (n := n) (unif d)
  have hQ (Y : Partition d n) : Q Y ≠ 0 := by
    change swSpectrum (unif d) Y ≠ 0
    rw [unif_mass_eq Y]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ (div_ne_zero one_ne_zero hd0)) (schurDimension_pos Y).ne') (spechtDim_ne_zero Y)
  have hterm (Y : Partition d n) :
      (if Q Y = 0 then 0 else Q Y * (P Y / Q Y - 1)^2) =
        (1 / (d : ℝ))^n * ((schurAt Y.val (fun i => 1 + x i))^2 *
          ((Module.finrank ℂ (spechtSpace Y) : ℝ) / schurDimension Y)) - 2 * P Y + Q Y := by
    rw [if_neg (hQ Y)]
    dsimp only [P, Q]
    rw [unif_mass_eq Y, perturbed_mass_eq x Y]
    field_simp [hd0, (schurDimension_pos Y).ne', spechtDim_ne_zero Y]
    ring
  unfold chiSq
  change (∑ Y, if Q Y = 0 then 0 else Q Y * (P Y / Q Y - 1)^2) = _
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    swSpectrum_sum hd _ (perturbed_sum hd x hx), swSpectrum_sum hd _ (unif_sum hd)]
  ring

private lemma schurAt_one_zero {d : ℕ} (x : Fin d → ℝ) (hx : ∑ i, x i = 0) (Y : Partition d 1) :
    schurAt Y.val x = 0 := by
  have h := trace_projector_diag Y x
  have hP : isotypicProjector Y = 1 := weakSampling_one Y
  rw [hP, one_mul, trace_piKron, pow_one] at h
  have ht : (diagR x).trace = 0 := by simp [diagR, ← Complex.ofReal_sum, hx]
  rw [ht, ← Complex.ofReal_zero, Complex.ofReal_inj] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (spechtDim_ne_zero Y)

private lemma swSpectrum_one_eq {d : ℕ} (p : Fin d → ℝ) (Y : Partition d 1) :
    swSpectrum p Y = ∑ i, p i := by
  have hP : isotypicProjector Y = 1 := weakSampling_one Y
  change (isotypicProjector Y * piKron 1 (diagR p)).trace.re = _
  rw [hP, one_mul, trace_piKron, pow_one]
  simp [diagR, ← Complex.ofReal_sum]

private lemma sum_diagrams {d k : ℕ} (f : YoungDiagram → ℝ) :
    (∑ Y : Partition d k, f Y.val) = ∑ L ∈ diagrams d k, f L := by
  classical
  unfold diagrams
  exact (Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)).symm

private lemma chiSq_self {ι : Type*} [Fintype ι] (p : ι → ℝ) : chiSq p p = 0 := by
  classical
  unfold chiSq
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : p i = 0 <;> simp [hi]

private lemma chiSq_eq_overlap {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (x : Fin d → ℝ)
    (hx : ∑ i, x i = 0) :
    (↑(chiSq (swSpectrum (n := n) (perturbed x)) (swSpectrum (n := n) (unif d))) : ℂ) =
      (∫ U : UGroup d, (overlap (fun i => 1 + x i) U / (d : ℂ)) ^ n ∂unitaryHaar d) - 1 := by
  rw [chiSq_schur_sum (by omega) x hx, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  have h (a : ℂ) : (a / (d : ℂ)) ^ n = (1 / (d : ℂ)) ^ n * a ^ n := by
    rw [div_pow, div_pow, one_pow, one_div, div_eq_mul_inv, mul_comm]
  have hg : (fun U : UGroup d => (overlap (fun i => 1 + x i) U / (d : ℂ)) ^ n) =
      fun U => (1 / (d : ℂ)) ^ n * overlap (fun i => 1 + x i) U ^ n :=
    funext fun U => h (overlap (fun i => 1 + x i) U)
  rw [hg, integral_const_mul, schur_moment hd hn]

private lemma binomial_term {d n k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) (x : Fin d → ℝ)
    (hx : ∑ i, x i = 0) :
    ((n.choose k : ℂ) / (d : ℂ)^k) * (∫ U : UGroup d, overlap x U ^ k ∂unitaryHaar d) =
      (↑(∑ mu ∈ diagrams d k, schurAt mu x ^ 2 /
        (contentProduct d mu * (d : ℝ)^k) * falling n k) : ℂ) := by
  rw [← sum_diagrams]
  by_cases hk1 : k = 1
  · subst k
    simp only [pow_one, integral_overlap_zero (by omega) x hx, mul_zero, Complex.ofReal_sum]
    symm
    refine Finset.sum_eq_zero fun Y _ => ?_
    simp [schurAt_one_zero x hx Y]
  · have hk2 : 2 ≤ k := by omega
    rw [schur_moment hd hk2]
    have hreal : ((n.choose k : ℝ) / (d : ℝ)^k) * (∑ Y : Partition d k, (schurAt Y.val x)^2 *
        ((Module.finrank ℂ (spechtSpace Y) : ℝ) / schurDimension Y)) =
          ∑ Y : Partition d k, schurAt Y.val x ^ 2 /
            (contentProduct d Y.val * (d : ℝ)^k) * falling n k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Y _ => ?_
      rw [schurDimension_quotient (by omega) Y, falling, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.cast_mul, div_mul_eq_div_div]
      simp only [div_eq_mul_inv]
      ring
    simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
      using congrArg Complex.ofReal hreal

private lemma rhs_one {d : ℕ} (x : Fin d → ℝ) (hx : ∑ i, x i = 0) :
    (∑ mu ∈ diagrams d 1, schurAt mu x ^ 2 / (contentProduct d mu * (d : ℝ)^1) * falling 1 1) = 0 := by
  rw [← sum_diagrams]
  refine Finset.sum_eq_zero fun Y _ => ?_
  simp [schurAt_one_zero x hx Y]

end PerturbationChiSquared

open PerturbationChiSquared in
/-- For a centered perturbation, the squared likelihood ratio expands in finite Haar moments. -/
theorem solution
    (d n : ℕ) (hd : 0 < d) (x : Fin d → ℝ)
    (hx : ∑ i, x i = 0) (_hnonneg : ∀ i, -1 ≤ x i) :
    chiSq (swSpectrum (n := n) (perturbed x)) (swSpectrum (n := n) (unif d)) =
      ∑ k ∈ Finset.Icc 1 n, ∑ mu ∈ diagrams d k,
        schurAt mu x ^ 2 / (contentProduct d mu * (d : ℝ)^k) * falling n k := by
  classical
  by_cases hd2 : 2 ≤ d
  · by_cases hn2 : 2 ≤ n
    · apply Complex.ofReal_injective
      rw [chiSq_eq_overlap hd2 hn2 x hx, integral_binomial_overlap hd x hx, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k hk => binomial_term hd2 (Finset.mem_Icc.mp hk).1 x hx
    · have hn : n = 0 ∨ n = 1 := by omega
      rcases hn with rfl | rfl
      · have h : piKron 0 (diagR (perturbed x)) = piKron 0 (diagR (unif d)) := by
          ext u v
          simp [piKron]
        have hsw : swSpectrum (n := 0) (perturbed x) = swSpectrum (n := 0) (unif d) := by
          funext Y
          unfold swSpectrum sw effectProb
          rw [h]
        rw [hsw, chiSq_self]
        simp
      · have hsw : swSpectrum (n := 1) (perturbed x) = swSpectrum (n := 1) (unif d) := by
          funext Y
          rw [swSpectrum_one_eq, swSpectrum_one_eq, perturbed_sum hd x hx, unif_sum hd]
        rw [hsw, chiSq_self, Finset.Icc_self, Finset.sum_singleton, rhs_one x hx]
  · have hd1 : d = 1 := by omega
    subst d
    have hx0 : x = 0 := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      simpa [hi, Fin.sum_univ_one] using hx
    subst x
    have h : perturbed (0 : Fin 1 → ℝ) = unif 1 := by funext i; simp [perturbed, unif]
    rw [h, chiSq_self]
    symm
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [← sum_diagrams]
    refine Finset.sum_eq_zero fun Y _ => ?_
    have hz : schurAt Y.val (0 : Fin 1 → ℝ) = 0 := by
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      simpa [zero_pow hk0, Pi.zero_def] using schurAt_scale Y 0 (fun _ => 1)
    simp [hz]
