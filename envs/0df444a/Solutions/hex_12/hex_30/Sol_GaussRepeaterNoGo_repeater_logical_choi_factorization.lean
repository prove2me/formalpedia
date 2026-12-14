-- Prove2me | solution 1 for GaussRepeaterNoGo.repeater_logical_choi_factorization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T18:45:35.579407+00:00
-- url     : https://prove2.me/submissions/98cfcf16-98f0-4237-8985-c6c6dfbeebe8

import Mathlib
import Theorems.hex_89.hex_d3.Thm_GaussRepeaterNoGo_repeater_conditioned_probe_zero_cross_covariance
import Theorems.hex_73.hex_a1.Thm_GaussRepeaterNoGo_repeater_conditioned_probe_operator_factor
import Theorems.hex_ef.hex_96.Thm_BosonicLearn_state_ext_characteristic
import Theorems.hex_28.hex_63.Thm_BosonicLearn_gaussianState_exists_of_le
import Theorems.hex_18.hex_18.Thm_BosonicResources_pure_covariance_realization
import Theorems.hex_31.hex_cb.Thm_QAlgorithms_Papers_Independent_Frontier30_P08_physicality_williamson
import Theorems.hex_91.hex_ec.Thm_GaussRepeaterNoGo_lemma_3
import Theorems.hex_2e.hex_69.Thm_GaussRepeaterNoGo_lemma_6
import Theorems.hex_a6.hex_ce.Thm_GaussRepeaterNoGo_faithful_two_mode_squeezed_probe
import Theorems.hex_a3.hex_ce.Thm_GaussRepeaterNoGo_instrument_on_density_countable_ancilla
import Theorems.hex_09.hex_9c.Thm_GaussRepeaterNoGo_traceClassChannel_map_density_countable_ancilla
import Theorems.hex_c8.hex_a4.Thm_BosonicLearn_effect_trace_pairing
import Theorems.hex_c6.hex_fc.Thm_BosonicLearn_displacementMatrix_unitary
import Theorems.hex_2f.hex_97.Thm_BosonicLearn_displacementMatrix_prod_mul
import Theorems.hex_da.hex_9f.Thm_BosonicLearn_husimi_fourier
import Definitions.hex_ae.hex_5d.Def_GaussRepeaterNoGo_RepeaterChain
import Definitions.hex_8d.hex_51.Def_GaussRepeaterNoGo_Capacity
import Definitions.hex_06.hex_7c.Def_GaussRepeaterNoGo_LinkSetup
import Definitions.hex_4a.hex_09.Def_GaussRepeaterNoGo_FracExt
import Definitions.hex_2e.hex_8b.Def_GaussRepeaterNoGo_PhaseSpace
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
import Definitions.hex_e8.hex_a2.Def_GaussRepeaterNoGo_GaussOpQCM

open MeasureTheory Matrix
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsTraceClass IsDensity tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel oscillatorCharacteristic)

open scoped ENNReal ComplexOrder
open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity NuclearExpansion tensorApply IsTraceClassChannel State)

namespace GaussRepeaterNoGo.BranchVerification

private theorem realTwo : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private def restrictVector {I J : Type} (e : J → I) (he : Function.Injective e) (v : Hilbert I) : Hilbert J :=
  ⟨fun j => v (e j), (memℓp_gen_iff realTwo).mpr (((memℓp_gen_iff realTwo).mp v.property).comp_injective he)⟩

private theorem norm_restrictVector {I J : Type} (e : J → I) (he : Function.Injective e) (v : Hilbert I) :
    ‖restrictVector e he v‖ ≤ ‖v‖ := by
  apply lp.norm_le_of_tsum_le realTwo (norm_nonneg v)
  rw [lp.norm_rpow_eq_tsum realTwo v]
  have hs := (memℓp_gen_iff realTwo).mp v.property
  exact (hs.comp_injective he).tsum_le_tsum_of_inj e he (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (fun _ => le_rfl) hs

/-- A rectangular corner with injective row and column maps is trace class. -/
theorem traceClass_corner {I J : Type} {X : Matrix I I ℂ} (hX : IsTraceClass X)
    (e f : J → I) (he : Function.Injective e) (hf : Function.Injective f) : IsTraceClass (X.submatrix e f) := by
  obtain ⟨R⟩ := hX
  refine ⟨⟨fun n => restrictVector e he (R.left n), fun n => restrictVector f hf (R.right n), ?_, ?_⟩⟩
  · apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) _ R.summable
    intro n
    exact mul_le_mul (norm_restrictVector e he (R.left n)) (norm_restrictVector f hf (R.right n))
      (norm_nonneg _) (norm_nonneg _)
  · intro i j
    exact R.coefficients (e i) (f j)

private theorem coefficients_abs_summable {I : Type} {X : Matrix I I ℂ} (R : NuclearExpansion X) (i j : I) :
    Summable (fun n => ‖R.left n i * star (R.right n j)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) R.summable
  rw [norm_mul, norm_star]
  exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) (R.left n) i)
    (lp.norm_apply_le_norm (by norm_num) (R.right n) j) (norm_nonneg _) (norm_nonneg _)

theorem traceClass_scalar {I : Type} (c : ℂ) {X : Matrix I I ℂ} (hX : IsTraceClass X) : IsTraceClass (c • X) := by
  obtain ⟨R⟩ := hX
  refine ⟨⟨fun n => c • R.left n, R.right, ?_, ?_⟩⟩
  · simpa only [norm_smul, mul_assoc] using R.summable.mul_left ‖c‖
  · intro i j
    simp only [Matrix.smul_apply, smul_eq_mul, lp.coeFn_smul, Pi.smul_apply, R.coefficients, mul_assoc]
    rw [tsum_mul_left]

set_option maxHeartbeats 1400000 in
theorem traceClass_add {I : Type} {X Y : Matrix I I ℂ} (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    IsTraceClass (X + Y) := by
  obtain ⟨R⟩ := hX
  obtain ⟨S⟩ := hY
  let e := Equiv.natSumNatEquivNat
  refine ⟨⟨fun n => Sum.elim R.left S.left (e.symm n), fun n => Sum.elim R.right S.right (e.symm n), ?_, ?_⟩⟩
  · let a : ℕ ⊕ ℕ → ℝ := fun n => ‖Sum.elim R.left S.left n‖ * ‖Sum.elim R.right S.right n‖
    have ha : Summable a := Summable.sum a R.summable S.summable
    change Summable (a ∘ e.symm)
    exact (e.symm.summable_iff).mpr ha
  · intro i j
    rw [← e.tsum_eq]
    simp only [Equiv.symm_apply_apply, Matrix.add_apply, R.coefficients, S.coefficients]
    let a : ℕ ⊕ ℕ → ℂ := fun n => Sum.elim R.left S.left n i * star (Sum.elim R.right S.right n j)
    have hR : Summable (a ∘ Sum.inl) := (coefficients_abs_summable R i j).of_norm
    have hS : Summable (a ∘ Sum.inr) := (coefficients_abs_summable S i j).of_norm
    exact (Summable.tsum_sum hR hS).symm

theorem traceClass_zero {I : Type} : IsTraceClass (0 : Matrix I I ℂ) := by
  refine ⟨⟨fun _ => 0, fun _ => 0, ?_, ?_⟩⟩ <;> simp

theorem traceClass_single {I : Type} [DecidableEq I] (u v : I) (a : ℂ) :
    IsTraceClass (Matrix.single u v a) := by
  let b : Hilbert I := lp.single 2 u a
  let c : Hilbert I := lp.single 2 v 1
  refine ⟨⟨fun n => if n = 0 then b else 0, fun n => if n = 0 then c else 0, ?_, ?_⟩⟩
  · apply summable_of_hasFiniteSupport
    apply Set.Finite.subset (Set.finite_singleton 0)
    intro n hn
    by_contra! h0
    have hn0 : n ≠ 0 := by simpa using h0
    exact hn (by simp [hn0])
  · intro i j
    rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
    by_cases hi : i = u
    · subst i
      by_cases hj : j = v
      · subst j
        simp [Matrix.single_apply, b, c]
      · simp [Matrix.single_apply, b, c, hj, Ne.symm hj]
    · by_cases hj : j = v
      · subst j
        simp [Matrix.single_apply, b, c, hi, Ne.symm hi]
      · simp [Matrix.single_apply, b, c, hi, Ne.symm hi, hj, Ne.symm hj]

theorem traceClass_sum {A I : Type} (s : Finset A) (M : A → Matrix I I ℂ)
    (h : ∀ a ∈ s, IsTraceClass (M a)) : IsTraceClass (∑ a ∈ s, M a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (traceClass_zero (I := I))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact traceClass_add (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

set_option maxHeartbeats 1400000 in
private theorem tensorVector_summable {I J : Type} (u : Hilbert I) (v : Hilbert J) :
    Summable (fun p : I × J => ‖u p.1 * v p.2‖ ^ (2 : ℝ≥0∞).toReal) := by
  simp_rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  have hU : Summable (fun i : I => ‖u i‖ ^ (2 : ℝ≥0∞).toReal) := (memℓp_gen_iff realTwo).mp u.property
  have hV : Summable (fun j : J => ‖v j‖ ^ (2 : ℝ≥0∞).toReal) := (memℓp_gen_iff realTwo).mp v.property
  exact hU.mul_of_nonneg hV
    (fun _ => Real.rpow_nonneg (norm_nonneg _) _) (fun _ => Real.rpow_nonneg (norm_nonneg _) _)

private def tensorVector {I J : Type} (u : Hilbert I) (v : Hilbert J) : Hilbert (I × J) :=
  ⟨fun p => u p.1 * v p.2, (memℓp_gen_iff realTwo).mpr (tensorVector_summable u v)⟩

private theorem norm_tensorVector_le {I J : Type} (u : Hilbert I) (v : Hilbert J) :
    ‖tensorVector u v‖ ≤ ‖u‖ * ‖v‖ := by
  apply lp.norm_le_of_tsum_le realTwo (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  change ∑' p : I × J, ‖u p.1 * v p.2‖ ^ (2 : ℝ≥0∞).toReal ≤ (‖u‖ * ‖v‖) ^ (2 : ℝ≥0∞).toReal
  simp_rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), lp.norm_rpow_eq_tsum realTwo]
  have hU := (memℓp_gen_iff realTwo).mp u.property
  have hV := (memℓp_gen_iff realTwo).mp v.property
  apply le_of_eq
  symm
  apply tsum_mul_tsum_of_summable_norm
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hU
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hV

/-- The coefficientwise tensor product of two trace-class matrices is trace class. -/
theorem traceClass_tensor {I J : Type} {X : Matrix I I ℂ} {Y : Matrix J J ℂ}
    (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    IsTraceClass (QAlgorithms.Papers.Independent.Dependency50.P33.productCoeff X Y) := by
  obtain ⟨R⟩ := hX
  obtain ⟨S⟩ := hY
  let appL (n : ℕ × ℕ) := tensorVector (R.left n.1) (S.left n.2)
  let appR (n : ℕ × ℕ) := tensorVector (R.right n.1) (S.right n.2)
  refine ⟨⟨appL ∘ Nat.pairEquiv.symm, appR ∘ Nat.pairEquiv.symm,?_,?_⟩⟩
  · let a (n : ℕ × ℕ) := ‖appL n‖ * ‖appR n‖
    change Summable (a ∘ Nat.pairEquiv.symm)
    apply Nat.pairEquiv.symm.summable_iff.mpr
    have h := R.summable.mul_of_nonneg S.summable (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun n => ?_) h
    change ‖appL n‖ * ‖appR n‖ ≤ (‖R.left n.1‖ * ‖R.right n.1‖) * (‖S.left n.2‖ * ‖S.right n.2‖)
    calc
      _ ≤ (‖R.left n.1‖ * ‖S.left n.2‖) * (‖R.right n.1‖ * ‖S.right n.2‖) :=
        mul_le_mul (norm_tensorVector_le _ _) (norm_tensorVector_le _ _)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  · intro i j
    rw [← Nat.pairEquiv.tsum_eq]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    change X i.1 j.1 * Y i.2 j.2 = _
    rw [R.coefficients, S.coefficients, tsum_mul_tsum_of_summable_norm
      (coefficients_abs_summable R i.1 j.1) (coefficients_abs_summable S i.2 j.2)]
    apply tsum_congr
    intro n
    simp [appL, appR, tensorVector]
    ring

private theorem amplify_comp {I J K A : Type} (T : Matrix I I ℂ → Matrix J J ℂ)
    (V : Matrix J J ℂ → Matrix K K ℂ) (X : Matrix (I × A) (I × A) ℂ) :
    tensorApply (V ∘ T) X = tensorApply V (tensorApply T X) := rfl

/-- The trace-class channel predicate is stable under composition. -/
theorem traceClassChannel_comp {I J K : Type} {T : Matrix I I ℂ → Matrix J J ℂ}
    {V : Matrix J J ℂ → Matrix K K ℂ} (hT : IsTraceClassChannel T) (hV : IsTraceClassChannel V) :
    IsTraceClassChannel (V ∘ T) := by
  refine ⟨fun X hX => hV.1 _ (hT.1 X hX), ?_, ?_, ?_⟩
  · intro X Y hx hy
    simp only [Function.comp_apply,hT.2.1 X Y hx hy,hV.2.1 _ _ (hT.1 _ hx) (hT.1 _ hy)]
  · intro c X hX
    simp only [Function.comp_apply,hT.2.2.1 c X hX,hV.2.2.1 c _ (hT.1 _ hX)]
  · intro n ρ
    rw [amplify_comp]
    exact hV.2.2.2 n ⟨_,hT.2.2.2 n ρ⟩

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass tensorApply)

namespace GaussRepeaterNoGo.BranchVerification

noncomputable def recoverChoiCorner {A B : Type} [Fintype A] (w : A → ℝ)
    (J : Matrix (A × B) (A × B) ℂ) (X : Matrix A A ℂ) : Matrix B B ℂ :=
  fun i j => ∑ u, ∑ v, ((w u : ℂ) * (w v : ℂ))⁻¹ * X u v * J (u,i) (v,j)

/-- Finite input corners of a trace-class Choi operator produce trace-class outputs, even on an infinite basis. -/
theorem recoverChoiCorner_traceClass {A B : Type} [Fintype A] (w : A → ℝ)
    (J : Matrix (A × B) (A × B) ℂ) (hJ : IsTraceClass J) (X : Matrix A A ℂ) :
    IsTraceClass (recoverChoiCorner w J X) := by
  have he : recoverChoiCorner w J X =
      ∑ u : A, ∑ v : A, (((w u : ℂ) * (w v : ℂ))⁻¹ * X u v) •
        J.submatrix (fun i : B => (u,i)) (fun j : B => (v,j)) := by
    ext i j
    simp [recoverChoiCorner, Matrix.sum_apply]
  rw [he]
  apply traceClass_sum
  intro u hu
  apply traceClass_sum
  intro v hv
  apply traceClass_scalar
  exact traceClass_corner hJ _ _ (fun i j eq => congrArg Prod.snd eq) (fun i j eq => congrArg Prod.snd eq)

private theorem recoverChoi_pos_aux {A B C D : Type} [Fintype A] [Fintype D] (w : A → ℝ)
    (J : Matrix (A × B) (A × B) ℂ) (hJ : J.PosSemidef)
    (X : Matrix (A × C) (A × C) ℂ) (hX : X.PosSemidef) (l : D → B) (r : D → C) :
    Matrix.PosSemidef ((tensorApply (recoverChoiCorner w J) X).submatrix (fun i => (l i,r i)) (fun i => (l i,r i))) := by
  classical
  let Y : Matrix (A × D) (A × D) ℂ := fun a b => J (a.1,l a.2) (b.1,l b.2) * X (a.1,r a.2) (b.1,r b.2)
  have hY : Y.PosSemidef := by
    exact ((hJ.submatrix (fun a : A × D => (a.1,l a.2))).hadamard
      (hX.submatrix (fun a : A × D => (a.1,r a.2))))
  let P : Matrix D (A × D) ℂ := fun i a => if a.2 = i then (w a.1 : ℂ)⁻¹ else 0
  have hP := hY.mul_mul_conjTranspose_same P
  have hPY (i : D) (a : A × D) :
      (P * Y) i a = ∑ u : A, (w u : ℂ)⁻¹ * Y (u,i) a := by
    rw [Matrix.mul_apply]
    simp [P, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_eq']
  have hPt (a : A × D) (j : D) :
      Pᴴ a j = if a.2 = j then (w a.1 : ℂ)⁻¹ else 0 := by
    rw [Matrix.conjTranspose_apply]
    by_cases h : a.2 = j <;> simp [P, h]
  let F : Matrix D D ℂ := (tensorApply (recoverChoiCorner w J) X).submatrix (fun i => (l i,r i)) (fun i => (l i,r i))
  change F.PosSemidef
  suffices he : F = P * Y * Pᴴ by rw [he]; exact hP
  ext i j
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, hPY, hPt, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_mul]
  dsimp [F, tensorApply, recoverChoiCorner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  simp only [Y, _root_.mul_inv_rev]
  ring

/-- Complete positivity of finite-input weighted Choi reconstruction on arbitrary output and ancilla bases. -/
theorem recoverChoiCorner_cp {A B C : Type} [Fintype A] (w : A → ℝ)
    (J : Matrix (A × B) (A × B) ℂ) (hJ : J.PosSemidef)
    (X : Matrix (A × C) (A × C) ℂ) (hX : X.PosSemidef) :
    (tensorApply (recoverChoiCorner w J) X).PosSemidef := by
  classical
  let T := tensorApply (recoverChoiCorner w J) X
  have hsub (s : Finset (B × C)) : (T.submatrix (Subtype.val : s → B × C) Subtype.val).PosSemidef :=
    recoverChoi_pos_aux w J hJ X hX (fun i : s => i.val.1) (fun i : s => i.val.2)
  change T.PosSemidef
  refine ⟨?_,?_⟩
  · ext i j
    let s : Finset (B × C) := {i,j}
    have hi : i ∈ s := by simp [s]
    have hj : j ∈ s := by simp [s]
    exact (hsub s).isHermitian.apply ⟨i,hi⟩ ⟨j,hj⟩
  · intro x
    have h := (hsub x.support).dotProduct_mulVec_nonneg (fun i : x.support => x i)
    simpa [Finsupp.sum, ← Finset.sum_attach x.support, ← Finset.subtype_mem_eq_attach,
      ← Finsupp.subtypeDomain_apply, ← Finsupp.support_subtypeDomain, Matrix.mulVec, dotProduct,
      Finset.mul_sum, mul_assoc] using h

end GaussRepeaterNoGo.BranchVerification


open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace GaussRepeaterNoGo.BranchVerification

private theorem diagonal_norm_summable {I : Type} {M : Matrix I I ℂ} (hM : IsTraceClass M) :
    Summable (fun i => ‖M i i‖) := by
  obtain ⟨R⟩ := hM
  let g : ℕ × I → ℝ := fun z => ‖R.left z.1 z.2‖ * ‖R.right z.1 z.2‖
  have h₂ : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hprod : Summable g := by
    apply (summable_prod_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    refine ⟨fun n => lp.summable_mul h₂ (R.left n) (R.right n),?_⟩
    exact Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun n => lp.tsum_mul_le_mul_norm' h₂ (R.left n) (R.right n)) R.summable
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hprod.prod_symm.prod
  rw [R.coefficients]
  simpa only [g, Function.comp_apply, Prod.swap_prod_mk, norm_mul, norm_star] using
    (norm_tsum_le_tsum_norm (coefficients_abs_summable R i i))

theorem diagonal_summable {I : Type} {M : Matrix I I ℂ} (hM : IsTraceClass M) :
    Summable (fun i => M i i) := (diagonal_norm_summable hM).of_norm

/-- The exact weighted input marginal of a trace-class Choi corner implies trace preservation. -/
theorem recoverChoiCorner_preserves_trace {A B : Type} [Fintype A] [DecidableEq A]
    (w : A → ℝ) (hw : ∀ u, w u ≠ 0) (J : Matrix (A × B) (A × B) ℂ) (hJ : IsTraceClass J)
    (htr : ∀ u v, ∑' j : B, J (u,j) (v,j) = if u = v then (w u : ℂ) * (w u : ℂ) else 0)
    (X : Matrix A A ℂ) : ∑' j : B, recoverChoiCorner w J X j j = ∑ u, X u u := by
  classical
  let Y (u v : A) (j : B) := ((w u : ℂ) * (w v : ℂ))⁻¹ * X u v * J (u,j) (v,j)
  have hs (u v : A) : Summable (Y u v) := (diagonal_summable
    (traceClass_corner hJ (fun i : B => (u,i)) (fun j : B => (v,j))
      (fun i j eq => congrArg Prod.snd eq) (fun i j eq => congrArg Prod.snd eq))).mul_left _
  have ht (u v : A) : ∑' j, Y u v j = if u = v then X u v else 0 := by
    dsimp [Y]
    rw [tsum_mul_left, htr]
    by_cases h : u = v
    · subst v
      have hw' : (w u : ℂ) ≠ 0 := by exact_mod_cast hw u
      have hn := mul_ne_zero hw' hw'
      rw [if_pos rfl, if_pos rfl, mul_right_comm, inv_mul_cancel₀ hn, one_mul]
    · simp [h]
  change (∑' j, ∑ u : A, ∑ v : A, Y u v j) = ∑ u, X u u
  have hS (u : A) (s : Finset A) : Summable (fun j => ∑ v ∈ s, Y u v j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s hv ih =>
      simp only [Finset.sum_insert hv]
      exact (hs u v).add ih
  rw [Summable.tsum_finsetSum (fun u _ => hS u Finset.univ)]
  apply Finset.sum_congr rfl
  intro u _
  rw [Summable.tsum_finsetSum (fun v _ => hs u v)]
  simp only [ht, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end GaussRepeaterNoGo.BranchVerification


namespace GaussRepeaterNoGo.BranchVerification

private theorem complexQuad_posSemidef {I : Type} [Fintype I] (M : Matrix I I ℂ)
    (h : ∀ z, 0 ≤ star z ⬝ᵥ (M *ᵥ z)) : M.PosSemidef := by
  classical
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨?_,h⟩
  apply Matrix.isSymmetric_toEuclideanLin_iff.mp
  apply (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
  intro v
  have H : (inner ℂ v (M.toEuclideanLin v)).im = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanLin_apply]
    rw [dotProduct_comm]
    exact (RCLike.nonneg_iff.mp (h v.ofLp)).2
  have hc := Complex.conj_eq_iff_im.mpr H
  rw [← inner_conj_symm (M.toEuclideanLin v) v]
  simpa using hc.symm

private theorem finsetQuad_submatrix {I : Type} (M : Matrix I I ℂ) (s : Finset I)
    (v : s → ℂ) (z : I → ℂ) (hz : ∀ i : s, z i = v i) :
    star v ⬝ᵥ (M.submatrix (Subtype.val : s → I) Subtype.val *ᵥ v) =
      ∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j := by
  calc
    _ = ∑ i : s, ∑ j : s, star (z i) * M i j * z j := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.submatrix_apply, hz, Finset.mul_sum, mul_assoc]
    _ = ∑ i : s, ∑ j ∈ s, star (z i) * M i j * z j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_coe_sort s (fun j => star (z i) * M i j * z j)
    _ = _ := Finset.sum_coe_sort s (fun i => ∑ j ∈ s, star (z i) * M i j * z j)

theorem finite_quad_posSemidef {I : Type} {M : Matrix I I ℂ}
    (hM : ∀ (s : Finset I) (z : I → ℂ),
      (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j).im = 0 ∧
      0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j).re) : M.PosSemidef := by
  classical
  have hsub (s : Finset I) : (M.submatrix (Subtype.val : s → I) Subtype.val).PosSemidef := by
    apply complexQuad_posSemidef
    intro v
    let z (i : I) := if h : i ∈ s then v ⟨i,h⟩ else 0
    rw [finsetQuad_submatrix M s v z (fun i => dif_pos i.property)]
    exact RCLike.nonneg_iff.mpr ⟨(hM s z).2,(hM s z).1⟩
  refine ⟨?_,?_⟩
  · ext i j
    let s : Finset I := {i,j}
    have hi : i ∈ s := by simp [s]
    have hj : j ∈ s := by simp [s]
    exact (hsub s).isHermitian.apply ⟨i,hi⟩ ⟨j,hj⟩
  · intro x
    have h := (hsub x.support).dotProduct_mulVec_nonneg (fun i : x.support => x i)
    simpa [Finsupp.sum, ← Finset.sum_attach x.support, ← Finset.subtype_mem_eq_attach,
      ← Finsupp.subtypeDomain_apply, ← Finsupp.support_subtypeDomain, Matrix.mulVec, dotProduct,
      Finset.mul_sum, mul_assoc] using h

theorem posSemidef_finite_quad {I : Type} {M : Matrix I I ℂ} (hM : M.PosSemidef)
    (s : Finset I) (z : I → ℂ) :
    (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j).im = 0 ∧
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j).re := by
  have h := (hM.submatrix (Subtype.val : s → I)).dotProduct_mulVec_nonneg (fun i : s => z i)
  rwa [finsetQuad_submatrix M s _ z (fun _ => rfl), RCLike.nonneg_iff, and_comm] at h

private theorem recoverChoiCorner_amplified_traceClass {A B C : Type} [Fintype A]
    (w : A → ℝ) (J : Matrix (A × B) (A × B) ℂ) (hJ : IsTraceClass J)
    (X : Matrix (A × C) (A × C) ℂ) (hX : IsTraceClass X) :
    IsTraceClass (tensorApply (recoverChoiCorner w J) X) := by
  classical
  have hform : tensorApply (recoverChoiCorner w J) X =
      ∑ u : A, ∑ v : A, ((w u : ℂ) * (w v : ℂ))⁻¹ •
        QAlgorithms.Papers.Independent.Dependency50.P33.productCoeff
          (J.submatrix (fun i : B => (u,i)) (fun j : B => (v,j)))
          (X.submatrix (fun i : C => (u,i)) (fun j : C => (v,j))) := by
    ext i j
    simp only [tensorApply, recoverChoiCorner, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      QAlgorithms.Papers.Independent.Dependency50.P33.productCoeff, Matrix.submatrix_apply]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [hform]
  apply traceClass_sum
  intro u _
  apply traceClass_sum
  intro v _
  apply traceClass_scalar
  exact traceClass_tensor ((traceClass_corner hJ (fun i : B => (u,i)) (fun j : B => (v,j))
    (fun i j eq => congrArg Prod.snd eq) (fun i j eq => congrArg Prod.snd eq)))
      (traceClass_corner hX (fun i : C => (u,i)) (fun j : C => (v,j))
        (fun i j eq => congrArg Prod.snd eq) (fun i j eq => congrArg Prod.snd eq))

end GaussRepeaterNoGo.BranchVerification

namespace GaussRepeaterNoGo.BranchVerification

private theorem trace_diag_fin_ancilla {B C : Type} [Fintype C] {M : Matrix (B × C) (B × C) ℂ}
    (hM : IsTraceClass M) : (∑' p : B × C, M p p) = ∑ c : C, ∑' b : B, M (b,c) (b,c) := by
  let e := Equiv.prodComm C B
  rw [← e.tsum_eq (fun p => M p p)]
  have hT : Summable (fun p : C × B => M (p.2,p.1) (p.2,p.1)) :=
    e.summable_iff.mpr (diagonal_summable hM)
  change (∑' p : C × B, M (p.2,p.1) (p.2,p.1)) = _
  rw [hT.tsum_prod, tsum_fintype]

theorem recoverChoiCorner_channel {A B : Type} [Fintype A] [DecidableEq A]
    (w : A → ℝ) (hw : ∀ u, w u ≠ 0) (J : Matrix (A × B) (A × B) ℂ)
    (hJ : IsTraceClass J) (hJp : J.PosSemidef)
    (htr : ∀ u v, ∑' j : B, J (u,j) (v,j) = if u = v then (w u : ℂ) * (w u : ℂ) else 0) :
    IsTraceClassChannel (recoverChoiCorner w J) := by
  refine ⟨fun X _ => recoverChoiCorner_traceClass w J hJ X, ?_,?_,?_⟩
  · intro X Y hx hy
    ext a b
    simp [recoverChoiCorner, mul_add, add_mul, Finset.sum_add_distrib]
  · intro c X hx
    ext a b
    simp only [recoverChoiCorner, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    ring
  · intro n ρ
    let X := ρ.coefficients
    let M := tensorApply (recoverChoiCorner w J) X
    have hX : IsDensity X := ρ.density
    have hM := recoverChoiCorner_amplified_traceClass w J hJ X hX.1
    have hMp : M.PosSemidef := recoverChoiCorner_cp w J hJp X (finite_quad_posSemidef hX.2.1)
    change IsDensity M
    refine ⟨hM, posSemidef_finite_quad hMp, Complex.reCLM.summable (diagonal_summable hM),?_⟩
    have hT : ∑' p, M p p = ∑' p, X p p := by
      rw [trace_diag_fin_ancilla hM, trace_diag_fin_ancilla hX.1]
      apply Finset.sum_congr rfl
      intro k hk
      exact (recoverChoiCorner_preserves_trace w hw J hJ htr (fun i j => X (i,k) (j,k))).trans
        (tsum_fintype _).symm
    change (∑' p, Complex.reCLM (M p p)) = 1
    rw [← Complex.reCLM.map_tsum (diagonal_summable hM), hT,
      Complex.reCLM.map_tsum (diagonal_summable hX.1)]
    exact hX.2.2.2

end GaussRepeaterNoGo.BranchVerification


namespace GaussRepeaterNoGo.BranchVerification

private theorem traceClassChannel_map_sum {I J K : Type} (s : Finset K) (X : K → Matrix I I ℂ)
    {T : Matrix I I ℂ → Matrix J J ℂ} (hT : IsTraceClassChannel T)
    (hX : ∀ k ∈ s, IsTraceClass (X k)) : T (∑ k ∈ s, X k) = ∑ k ∈ s, T (X k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [zero_smul] using hT.2.2.1 (0 : ℂ) (0 : Matrix I I ℂ) traceClass_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hT.2.1 _ _ (hX a (Finset.mem_insert_self _ _))
        (traceClass_sum s X (fun k hk => hX k (Finset.mem_insert_of_mem hk))),
      ih (fun k hk => hX k (Finset.mem_insert_of_mem hk))]

/-- A positive, nonzero diagonal weight does not lose any coefficients of a channel on a finite input basis. -/
theorem recoverChoiCorner_eq_channel {A B : Type} [Fintype A] [DecidableEq A]
    (w : A → ℝ) (hw : ∀ u, w u ≠ 0) (T : Matrix A A ℂ → Matrix B B ℂ)
    (hT : IsTraceClassChannel T) (X : Matrix A A ℂ) :
    recoverChoiCorner w
      (fun a b => (w a.1 : ℂ) * (w b.1 : ℂ) * T (Matrix.single a.1 b.1 1) a.2 b.2) X = T X := by
  classical
  let U (u v : A) := Matrix.single u v (1 : ℂ)
  have hX : X = ∑ u : A, ∑ v : A, X u v • U u v := by
    ext i j
    have hs (u : A) : (∑ v, if i = u ∧ j = v then X u v else 0) = if i = u then X u j else 0 := by
      by_cases h : i = u <;> simp [h, Finset.sum_ite_eq]
    simp [U, Matrix.sum_apply, Matrix.single_apply, hs, Finset.sum_ite_eq, Eq.comm]
  have hS (u v : A) : IsTraceClass (X u v • U u v) := traceClass_scalar _ (traceClass_single _ _ _)
  have hX' : T X = ∑ u : A, ∑ v : A, X u v • T (U u v) := by
    conv_lhs => rw [hX]
    rw [traceClassChannel_map_sum _ _ hT (fun u _ => traceClass_sum _ _ (fun v _ => hS u v))]
    apply Finset.sum_congr rfl
    intro u _
    rw [traceClassChannel_map_sum _ _ hT (fun v _ => hS u v)]
    apply Finset.sum_congr rfl
    intro v _
    exact hT.2.2.1 _ _ (traceClass_single _ _ _)
  rw [hX']
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, recoverChoiCorner]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  have hu : (w u : ℂ) ≠ 0 := by exact_mod_cast hw u
  have hv : (w v : ℂ) ≠ 0 := by exact_mod_cast hw v
  dsimp [U]
  have h := inv_mul_cancel₀ (mul_ne_zero hu hv)
  calc
    _ = (((w u : ℂ) * (w v : ℂ))⁻¹ * ((w u : ℂ) * (w v : ℂ))) *
        (X u v * T (Matrix.single u v 1) i j) := by ring
    _ = _ := by rw [h, one_mul]

end GaussRepeaterNoGo.BranchVerification

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity tensorApply)

namespace GaussRepeaterNoGo.BranchVerification

noncomputable def realTrace {I : Type} (M : Matrix I I ℂ) : ℝ := ∑' i, (M i i).re

lemma sum_reDiag {I : Type} {M : Matrix I I ℂ} (h : IsTraceClass M) :
    Summable fun i => (M i i).re := Complex.reCLM.summable (diagonal_summable h)

lemma posOp_diag_nonneg {I : Type} {M : Matrix I I ℂ} (h : IsPosOp M) (i : I) : 0 ≤ (M i i).re :=
  (RCLike.nonneg_iff.mp (finite_quad_posSemidef h).diag_nonneg).1

lemma realTrace_nonneg {I : Type} {M : Matrix I I ℂ} (h : IsPosOp M) : 0 ≤ realTrace M :=
  tsum_nonneg (posOp_diag_nonneg h)

lemma entry_sq_le_diag {I : Type} {M : Matrix I I ℂ} (hP : IsPosOp M) (i j : I) :
    ‖M i j‖^2 ≤ (M i i).re * (M j j).re := by
  classical
  let e : Fin 2 → I := ![i,j]
  have hd := ((finite_quad_posSemidef hP).submatrix e).det_nonneg
  have hij : M j i = star (M i j) := ((finite_quad_posSemidef hP).isHermitian.apply j i).symm
  have hii : M i i = ((M i i).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using (hP {i} (fun _ => 1)).1
  have hjj : M j j = ((M j j).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using (hP {j} (fun _ => 1)).1
  rw [Matrix.det_fin_two] at hd
  change 0 ≤ M i i * M j j - M i j * M j i at hd
  rw [hij,hii,hjj,Complex.star_def,Complex.mul_conj, ← Complex.sq_norm,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub] at hd
  exact sub_nonneg.mp (RCLike.ofReal_nonneg.mp hd)
lemma entry_norm_le_realTrace {I : Type} {M : Matrix I I ℂ} (hM : IsTraceClass M) (hP : IsPosOp M) (i j : I) :
    ‖M i j‖ ≤ realTrace M := by
  have hsq := entry_sq_le_diag hP i j
  have hbound (k : I) : (M k k).re ≤ realTrace M := (sum_reDiag hM).le_tsum k (fun _ _ => posOp_diag_nonneg hP _)
  have hle : ‖M i j‖^2 ≤ (realTrace M)^2 := hsq.trans
    (by simpa [pow_two] using mul_le_mul (hbound i) (hbound j) (posOp_diag_nonneg hP j) (realTrace_nonneg hP))
  exact (sq_le_sq₀ (norm_nonneg _) (realTrace_nonneg hP)).mp hle

lemma posOp_add {I : Type} {M N : Matrix I I ℂ} (hM : IsPosOp M) (hN : IsPosOp N) : IsPosOp (M+N) :=
  posSemidef_finite_quad ((finite_quad_posSemidef hM).add (finite_quad_posSemidef hN))

lemma realTrace_add {I : Type} {M N : Matrix I I ℂ} (hM : IsTraceClass M) (hN : IsTraceClass N) :
    realTrace (M+N) = realTrace M + realTrace N := by
  simp only [realTrace, Matrix.add_apply, Complex.add_re, (sum_reDiag hM).tsum_add (sum_reDiag hN)]

lemma realTrace_real_smul {I : Type} (r : ℝ) (M : Matrix I I ℂ) :
    realTrace ((r : ℂ) • M) = r * realTrace M := by
  simp only [realTrace, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, tsum_mul_left]

lemma realTrace_mono {I : Type} {M N : Matrix I I ℂ} (hM : IsTraceClass M) (hN : IsTraceClass N)
    (hMN : IsPosOp (N - M)) : realTrace M ≤ realTrace N := by
  apply (sum_reDiag hM).tsum_le_tsum _ (sum_reDiag hN)
  intro i
  have := posOp_diag_nonneg hMN i
  simpa [sub_nonneg] using this

lemma zero_of_positive_trace_zero {I : Type} {M : Matrix I I ℂ} (hM : IsTraceClass M)
    (hP : IsPosOp M) (h0 : realTrace M = 0) : M = 0 := by
  ext i j
  exact norm_le_zero_iff.mp (by simpa [h0] using entry_norm_le_realTrace hM hP i j)

private def unitAncilla (I : Type) : I × Fin 1 ≃ I where
  toFun := Prod.fst
  invFun := fun i => (i,0)
  left_inv := fun ⟨_i,j⟩ => Prod.ext rfl (Subsingleton.elim 0 j)
  right_inv := fun _ => rfl

lemma ae_instrument_positive {Ω I J : Type} [MeasureSpace Ω]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} {M : Matrix I I ℂ} (hT : IsInstrument T)
    (hM : IsTraceClass M) (hP : IsPosOp M) : ∀ᵐ x, IsPosOp (T x M) := by
  let e := unitAncilla I
  let f := unitAncilla J
  let A := M.submatrix e e
  have hA := traceClass_corner hM e e e.injective e.injective
  have hAp : IsPosOp A := posSemidef_finite_quad ((finite_quad_posSemidef hP).submatrix e)
  filter_upwards [hT.completelyPositive 1 A hA hAp] with x hx
  exact posSemidef_finite_quad ((finite_quad_posSemidef hx).submatrix f.symm)

lemma posOp_real_smul {I : Type} (r : ℝ) (hr : 0 ≤ r) {M : Matrix I I ℂ} (hM : IsPosOp M) :
    IsPosOp ((r : ℂ) • M) := by
  intro s z
  have he : (∑ i ∈ s, ∑ j ∈ s, star (z i) * ((r : ℂ) • M) i j * z j) =
      (r : ℂ) * (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j) := by
    simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  rw [he,Complex.im_ofReal_mul,Complex.re_ofReal_mul,(hM s z).1,mul_zero]
  exact ⟨rfl, mul_nonneg hr (hM s z).2⟩

/-- A positive trace-class input has integrated output trace equal to its original trace. -/
theorem instrument_integrated_pos_trace {Ω I J : Type} [MeasureSpace Ω] [Countable J]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    {M : Matrix I I ℂ} (hM : IsTraceClass M) (hP : IsPosOp M) :
    (∫⁻ x, ENNReal.ofReal (realTrace (T x M))) = ENNReal.ofReal (realTrace M) := by
  let p := realTrace M
  rcases (realTrace_nonneg hP).eq_or_lt with hp | hp
  · have hM0 := zero_of_positive_trace_zero hM hP hp.symm
    have he := hT.map_smul 0 (0 : Matrix I I ℂ) traceClass_zero
    rw [hM0]
    have hr : (fun x => ENNReal.ofReal (realTrace (T x 0))) =ᵐ[volume] 0 := by
      filter_upwards [he] with x hx
      have hxx : T x 0 = 0 := by simpa using hx
      simp [hxx,realTrace]
    rw [lintegral_congr_ae hr]
    simp [realTrace]
  · let X := ((p⁻¹ : ℝ) : ℂ) • M
    have hXtr := traceClass_scalar ((p⁻¹ : ℝ) : ℂ) hM
    have hXp : IsPosOp X := posOp_real_smul p⁻¹ (inv_nonneg.mpr hp.le) hP
    have hXd : IsDensity X := ⟨hXtr,hXp,sum_reDiag hXtr,by
      change realTrace X = 1
      rw [realTrace_real_smul, inv_mul_cancel₀ hp.ne']⟩
    have hMrep : (p : ℂ) • X = M := by
      dsimp [X]
      rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
    rw [← hMrep]
    have hmeas : Measurable (fun x => ENNReal.ofReal (realTrace (T x X))) := by
      apply Measurable.ennreal_ofReal
      exact Measurable.tsum (fun i => Complex.continuous_re.measurable.comp (hT.measurable X hXtr i i))
    have he : (fun x => ENNReal.ofReal (realTrace (T x ((p : ℂ) • X)))) =ᵐ[volume]
        fun x => ENNReal.ofReal p * ENNReal.ofReal (realTrace (T x X)) := by
      filter_upwards [hT.map_smul (p : ℂ) X hXtr] with x hx
      rw [hx, realTrace_real_smul, ENNReal.ofReal_mul hp.le]
    have hN : (∫⁻ x, ENNReal.ofReal (realTrace (T x X))) = 1 := hT.normalized X hXd
    rw [lintegral_congr_ae he, lintegral_const_mul _ hmeas, hN, mul_one, hMrep]

end GaussRepeaterNoGo.BranchVerification

open MeasureTheory Matrix Filter
open scoped ENNReal
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity NuclearExpansion)

namespace GaussRepeaterNoGo.BranchVerification

private theorem twoExponent_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private def diagonalVector {I : Type} (c : I → ℂ) {b : ℝ} (_hb : 0 ≤ b) (hc : ∀ i, ‖c i‖ ≤ b)
    (u : Hilbert I) : Hilbert I := by
  refine ⟨fun i => c i * u i, (memℓp_gen_iff twoExponent_pos).mpr ?_⟩
  have hs := (memℓp_gen_iff twoExponent_pos).mp u.property
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs ⊢
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) (hs.mul_left (b^2))
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc i) 2) (sq_nonneg _)

private theorem diagonalVector_norm_le {I : Type} (c : I → ℂ) {b : ℝ} (hb : 0 ≤ b) (hc : ∀ i, ‖c i‖ ≤ b)
    (u : Hilbert I) : ‖diagonalVector c hb hc u‖ ≤ b * ‖u‖ := by
  apply lp.norm_le_of_tsum_le twoExponent_pos (mul_nonneg hb (norm_nonneg _))
  rw [Real.mul_rpow hb (norm_nonneg _), lp.norm_rpow_eq_tsum twoExponent_pos u]
  have hs := (memℓp_gen_iff twoExponent_pos).mp u.property
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs ⊢
  rw [← tsum_mul_left]
  have hleft := (memℓp_gen_iff twoExponent_pos).mp (diagonalVector c hb hc u).property
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at hleft
  apply hleft.tsum_le_tsum _ (hs.mul_left (b^2))
  intro i
  change ‖c i * u i‖ ^ 2 ≤ _
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc i) 2) (sq_nonneg _)

private def diagonalCongr {I : Type} (c : I → ℂ) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  fun i j => c i * X i j * star (c j)

private theorem diagonalCongr_traceClass {I : Type} (c : I → ℂ) {b : ℝ} (hb : 0 ≤ b) (hc : ∀ i, ‖c i‖ ≤ b)
    {X : Matrix I I ℂ} (hX : IsTraceClass X) : IsTraceClass (diagonalCongr c X) := by
  obtain ⟨R⟩ := hX
  let E := diagonalVector c hb hc
  refine ⟨⟨fun n => E (R.left n), fun n => E (R.right n), ?_, ?_⟩⟩
  · refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun n => ?_) (R.summable.mul_left (b^2))
    have hm := mul_le_mul (diagonalVector_norm_le c hb hc (R.left n)) (diagonalVector_norm_le c hb hc (R.right n))
      (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))
    exact hm.trans_eq (by ring)
  · intro i j
    simp only [diagonalCongr,R.coefficients,← tsum_mul_left,← tsum_mul_right]
    apply tsum_congr
    intro n
    change c i * (R.left n i * star (R.right n j)) * star (c j) =
      (c i * R.left n i) * star (c j * R.right n j)
    rw [star_mul]
    ring

private theorem diagonalCongr_positive {I : Type} (c : I → ℂ) {X : Matrix I I ℂ} (hX : IsPosOp X) :
    IsPosOp (diagonalCongr c X) := by
  intro s z
  let u (i : I) := star (c i) * z i
  have h : (∑ i ∈ s, ∑ j ∈ s, star (z i) * diagonalCongr c X i j * z j) =
      ∑ i ∈ s, ∑ j ∈ s, star (u i) * X i j * u j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [u,diagonalCongr,star_mul,star_star]
    ring
  rw [h]
  exact hX s u

/-- The finite corner of a kernel, embedded into the same coefficient space. -/
def finiteFockCorner {I : Type} [DecidableEq I] (s : Finset I) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  diagonalCongr (fun i => if i ∈ s then 1 else 0) X

private def outsideCorner {I : Type} [DecidableEq I] (s : Finset I) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  diagonalCongr (fun i => if i ∈ s then 0 else 1) X

lemma finiteFockCorner_apply {I : Type} [DecidableEq I] (s : Finset I) (X : Matrix I I ℂ) (i j : I) :
    finiteFockCorner s X i j = if i ∈ s ∧ j ∈ s then X i j else 0 := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [finiteFockCorner,diagonalCongr,hi,hj]

private theorem outsideCorner_apply {I : Type} [DecidableEq I] (s : Finset I) (X : Matrix I I ℂ) (i j : I) :
    outsideCorner s X i j = if i ∉ s ∧ j ∉ s then X i j else 0 := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [outsideCorner,diagonalCongr,hi,hj]

lemma traceClass_finiteFockCorner {I : Type} [DecidableEq I] (s : Finset I) {X : Matrix I I ℂ} (hX : IsTraceClass X) :
    IsTraceClass (finiteFockCorner s X) :=
  diagonalCongr_traceClass _ zero_le_one (fun i => by by_cases hi : i ∈ s <;> simp [hi]) hX

private theorem traceClass_outsideCorner {I : Type} [DecidableEq I] (s : Finset I) {X : Matrix I I ℂ} (hX : IsTraceClass X) :
    IsTraceClass (outsideCorner s X) :=
  diagonalCongr_traceClass _ zero_le_one (fun i => by by_cases hi : i ∈ s <;> simp [hi]) hX

lemma positive_finiteFockCorner {I : Type} [DecidableEq I] (s : Finset I) {X : Matrix I I ℂ} (hX : IsPosOp X) :
    IsPosOp (finiteFockCorner s X) := diagonalCongr_positive _ hX

private theorem positive_outsideCorner {I : Type} [DecidableEq I] (s : Finset I) {X : Matrix I I ℂ} (hX : IsPosOp X) :
    IsPosOp (outsideCorner s X) := diagonalCongr_positive _ hX

lemma realTrace_finiteFockCorner {I : Type} [DecidableEq I] (s : Finset I) (X : Matrix I I ℂ) :
    realTrace (finiteFockCorner s X) = ∑ i ∈ s, (X i i).re := by
  unfold realTrace
  simp only [finiteFockCorner_apply, and_self, apply_ite, Complex.zero_re]
  simpa only [Set.indicator, Finset.mem_coe] using (sum_eq_tsum_indicator (fun i => (X i i).re) s).symm

private theorem realTrace_outsideCorner {I : Type} [DecidableEq I] (s : Finset I) {X : Matrix I I ℂ}
    (hX : IsTraceClass X) : realTrace (outsideCorner s X) = realTrace X - realTrace (finiteFockCorner s X) := by
  apply eq_sub_of_add_eq
  rw [← realTrace_add (traceClass_outsideCorner s hX) (traceClass_finiteFockCorner s hX)]
  unfold realTrace
  apply tsum_congr
  intro i
  by_cases hi : i ∈ s <;> simp [finiteFockCorner_apply,outsideCorner_apply,hi]

/-- Approximate a density by a finite corner with an order decomposition whose two positive
trace-class terms have arbitrarily small total trace. -/
theorem density_finite_corner_positive_error {I : Type} [DecidableEq I]
    {X : Matrix I I ℂ} (hX : IsDensity X) (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : Finset I) (D E : Matrix I I ℂ),
      IsTraceClass D ∧ IsTraceClass E ∧ IsPosOp D ∧ IsPosOp E ∧
      X = finiteFockCorner s X + (D - E) ∧ realTrace D + realTrace E < ε := by
  let scale : ℝ := ε/4
  have hl : 0 < scale := by dsimp [scale]; positivity
  let e := ε / (2 * (3 + 2 * scale⁻¹))
  have he : 0 < e := by dsimp [e]; positivity
  have hta : realTrace X = 1 := hX.2.2.2
  have htₛ : HasSum (fun i => (X i i).re) 1 := hta ▸ (sum_reDiag hX.1).hasSum
  have hlarge := (tendsto_order.1 htₛ).1 (1-e) (by linarith)
  obtain ⟨s,hs⟩ := hlarge.exists
  let A := finiteFockCorner s X
  let B := outsideCorner s X
  have htA₁ : realTrace A ≤ 1 := by
    rw [realTrace_finiteFockCorner]
    rw [← hta]
    exact (sum_reDiag hX.1).sum_le_tsum s (fun i _ => posOp_diag_nonneg hX.2.1 i)
  have htB : realTrace B < e := by
    unfold B
    rw [realTrace_outsideCorner s hX.1, realTrace_finiteFockCorner, hta]
    linarith
  let C := diagonalCongr (fun i => if i ∈ s then (Real.sqrt scale : ℂ) else ((Real.sqrt scale)⁻¹ : ℝ)) X
  let E := (scale : ℂ) • A + ((1 + scale⁻¹ : ℝ) : ℂ) • B
  let D := C + (2 : ℂ) • B
  have hsr : 0 < Real.sqrt scale := Real.sqrt_pos.2 hl
  have hscp : (Real.sqrt scale)^2 = scale := Real.sq_sqrt hl.le
  have hinv : (Real.sqrt scale)⁻¹ ^ 2 = scale⁻¹ := by rw [inv_pow,hscp]
  have hC : IsTraceClass C := diagonalCongr_traceClass _ (b := max (Real.sqrt scale) (Real.sqrt scale)⁻¹)
    (le_trans hsr.le (le_max_left _ _)) (fun i => by
      by_cases hi : i ∈ s
      · rw [if_pos hi, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsr.le]
        exact le_max_left _ _
      · rw [if_neg hi, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hsr.le)]
        exact le_max_right _ _) hX.1
  have hA := traceClass_finiteFockCorner s hX.1
  have hB := traceClass_outsideCorner s hX.1
  have hpA := positive_finiteFockCorner s hX.2.1
  have hpB := positive_outsideCorner s hX.2.1
  have hD : IsTraceClass D := traceClass_add hC (traceClass_scalar _ hB)
  have hE : IsTraceClass E := traceClass_add (traceClass_scalar _ hA) (traceClass_scalar _ hB)
  refine ⟨s,D,E,hD,hE, posOp_add (diagonalCongr_positive _ hX.2.1)
    (posOp_real_smul 2 zero_le_two hpB), posOp_add (posOp_real_smul scale hl.le hpA)
    (posOp_real_smul _ (by positivity) hpB),?_,?_⟩
  · ext i j
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
      simp only [A,B,C,D,E,finiteFockCorner_apply,outsideCorner_apply,diagonalCongr,hi,hj,
        not_true_eq_false,not_false_eq_true,and_true,and_false,false_and,if_true,if_false,
        Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Complex.star_def,Complex.conj_ofReal,
        zero_mul,mul_zero,add_zero,zero_add,sub_zero]
    · have hzc : (Real.sqrt scale : ℂ)^2 = (scale : ℂ) := by exact_mod_cast hscp
      linear_combination -X i j * hzc
    · have hzc : (Real.sqrt scale : ℂ) * ((Real.sqrt scale)⁻¹ : ℝ) = 1 := by exact_mod_cast mul_inv_cancel₀ hsr.ne'
      linear_combination -X i j * hzc
    · have hzc : ((Real.sqrt scale)⁻¹ : ℝ) * (Real.sqrt scale : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hsr.ne'
      linear_combination -X i j * hzc
    · have hzc : (((Real.sqrt scale)⁻¹ : ℝ) : ℂ)^2 = ((scale⁻¹ : ℝ) : ℂ) := by exact_mod_cast hinv
      push_cast at hzc ⊢
      linear_combination -X i j * hzc
  · have htC : realTrace C = scale * realTrace A + scale⁻¹ * realTrace B := by
      rw [← realTrace_real_smul scale, ← realTrace_real_smul scale⁻¹,
        ← realTrace_add (traceClass_scalar _ hA) (traceClass_scalar _ hB)]
      unfold realTrace
      apply tsum_congr
      intro i
      by_cases hi : i ∈ s
      · have hzc : (Real.sqrt scale : ℂ)^2 = (scale : ℂ) := by exact_mod_cast hscp
        have eq : C i i = (((scale : ℂ) • A + ((scale⁻¹ : ℝ) : ℂ) • B)) i i := by
          simp [C,diagonalCongr,A,B,finiteFockCorner_apply,outsideCorner_apply,hi,Complex.star_def]
          linear_combination X i i * hzc
        rw [eq]
      · have hzc : (((Real.sqrt scale)⁻¹ : ℝ) : ℂ)^2 = ((scale⁻¹ : ℝ) : ℂ) := by exact_mod_cast hinv
        have eq : C i i = (((scale : ℂ) • A + ((scale⁻¹ : ℝ) : ℂ) • B)) i i := by
          simp [C,diagonalCongr,A,B,finiteFockCorner_apply,outsideCorner_apply,hi,Complex.star_def]
          push_cast at hzc ⊢
          linear_combination X i i * hzc
        rw [eq]
    have hEa : realTrace E = scale * realTrace A + (1+scale⁻¹) * realTrace B := by
      change realTrace ((scale : ℂ) • A + ((1+scale⁻¹ : ℝ) : ℂ) • B) = _
      rw [realTrace_add (traceClass_scalar (scale : ℂ) (show IsTraceClass A from hA))
        (traceClass_scalar (((1+scale⁻¹ : ℝ) : ℂ)) (show IsTraceClass B from hB)), realTrace_real_smul, realTrace_real_smul]
    have hDa : realTrace D = realTrace C + 2 * realTrace B := by
      change realTrace (C + (2 : ℂ) • B) = _
      rw [realTrace_add hC (traceClass_scalar (2 : ℂ) (show IsTraceClass B from hB)),
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, realTrace_real_smul]
    rw [hEa,hDa,htC]
    have hbnd := mul_lt_mul_of_pos_left htB (show 0 < 3 + 2*scale⁻¹ by positivity)
    have hf : (3+2*scale⁻¹) * e = ε/2 := by unfold e; field_simp
    have hAA := mul_le_mul_of_nonneg_left htA₁ hl.le
    rw [hf] at hbnd
    dsimp [scale] at hbnd hAA ⊢
    linarith only [hbnd,hAA]

end GaussRepeaterNoGo.BranchVerification

namespace GaussRepeaterNoGo.BranchVerification

/-- A dense orbit and another orbit with its Gram kernel determine an isometric intertwiner.
The common scalar action is the phase in the Weyl relation when the orbits consist of
Weyl displacements of the vacuum and a symplectically transformed vacuum. -/
theorem isometric_intertwiner_of_dense_gram {ι J H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (f g : ι → H) (hd : Dense (Submodule.span ℂ (Set.range f) : Set H))
    (hGram : ∀ i k, inner ℂ (f i) (f k) = inner ℂ (g i) (g k))
    (A B : J → H →L[ℂ] H) (shift : J → ι → ι) (phase : J → ι → ℂ)
    (hA : ∀ j i, A j (f i) = phase j i • f (shift j i))
    (hB : ∀ j i, B j (g i) = phase j i • g (shift j i)) :
    ∃ U : H →ₗᵢ[ℂ] H, (∀ i, U (f i) = g i) ∧ ∀ j x, U (A j x) = B j (U x) := by
  classical
  let F := Finsupp.linearCombination ℂ f
  let G := Finsupp.linearCombination ℂ g
  have hFD : DenseRange F := by
    change Dense (LinearMap.range F : Set H)
    rwa [Finsupp.range_linearCombination]
  have hNorm (a : ι →₀ ℂ) : ‖G a‖ = ‖F a‖ := by
    have h : inner ℂ (G a) (G a) = inner ℂ (F a) (F a) := by
      simp only [F,G,Finsupp.linearCombination_apply,Finsupp.sum, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, hGram]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    change ((‖G a‖ : ℝ) : ℂ)^2 = ((‖F a‖ : ℝ) : ℂ)^2 at h
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact_mod_cast h
  let T := G.extendOfNorm F
  have hTF (a : ι →₀ ℂ) : T (F a) = G a :=
    LinearMap.extendOfNorm_eq hFD ⟨1, fun b => by simp [hNorm b]⟩ a
  have hTN (x : H) : ‖T x‖ = ‖x‖ := by
    refine hFD.induction (fun x hx => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) x
    obtain ⟨a,rfl⟩ := hx
    rw [hTF,hNorm]
  let U : H →ₗᵢ[ℂ] H := ⟨T.toLinearMap,hTN⟩
  have hU (i : ι) : U (f i) = g i := by
    simpa [F,G,U] using hTF (Finsupp.single i 1)
  refine ⟨U,hU,fun j x => ?_⟩
  have hLin : (T.comp (A j)).toLinearMap.comp F = ((B j).comp T).toLinearMap.comp F := by
    apply Finsupp.lhom_ext
    intro i c
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      F, Finsupp.linearCombination_single, map_smul]
    change c • U (A j (f i)) = c • B j (U (f i))
    rw [hA, map_smul, hU, hU, hB]
  refine hFD.induction (fun y hy => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) x
  obtain ⟨a,rfl⟩ := hy
  exact DFunLike.congr_fun hLin a

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ENNReal
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace GaussRepeaterNoGo.BranchVerification

noncomputable def numberBasis (I : Type) : HilbertBasis I ℂ (Hilbert I) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

private theorem numberBasis_apply {I : Type} [DecidableEq I] (i j : I) :
    numberBasis I i j = if j = i then 1 else 0 := by
  rw [← (numberBasis I).repr_symm_single i]
  change lp.single (E := fun _ : I => ℂ) 2 i (1 : ℂ) j = _
  simp [lp.single_apply,Pi.single_apply]

/-- A kernel whose columns have Kronecker Gram matrix acts isometrically on the full occupation space. -/
theorem kernel_isometry_of_orthonormal_columns {I : Type} [DecidableEq I] (M : Matrix I I ℂ)
    (hM : ∀ i j, HasSum (fun k => star (M k i) * M k j) (if i = j then 1 else 0)) :
    ∃ U : Hilbert I →ₗᵢ[ℂ] Hilbert I, ∀ x i, HasSum (fun j => M i j * x j) (U x i) := by
  have hs (j : I) : Summable (fun k => ‖M k j‖ ^ (2 : ℝ≥0∞).toReal) := by
    have h := Complex.reCLM.hasSum (hM j j)
    simpa only [Complex.reCLM_apply, Complex.star_def, if_pos rfl, Complex.one_re, mul_comm,
      Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm, ENNReal.toReal_ofNat, Real.rpow_two] using h.summable
  let g (j : I) : Hilbert I := ⟨fun k => M k j, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr (hs j)⟩
  let f := numberBasis I
  have hGram (i j : I) : inner ℂ (f i) (f j) = inner ℂ (g i) (g j) := by
    rw [orthonormal_iff_ite.mp f.orthonormal]
    rw [lp.inner_eq_tsum]
    rw [← (hM i j).tsum_eq]
    apply tsum_congr
    intro k
    rw [RCLike.inner_apply]
    change star (M k i) * M k j = M k j * star (M k i)
    ac_rfl
  have hf : Dense (Submodule.span ℂ (Set.range f) : Set (Hilbert I)) := by
    rw [dense_iff_closure_eq]
    change ((Submodule.span ℂ (Set.range f)).topologicalClosure : Set (Hilbert I)) = _
    rw [f.dense_span]
    rfl
  obtain ⟨U,hU,_⟩ := isometric_intertwiner_of_dense_gram (J := Empty) f g hf hGram
    Empty.elim Empty.elim (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
  refine ⟨U,fun x i => ?_⟩
  have h := (lp.evalCLM ℂ (fun _ : I => ℂ) 2 i).hasSum (U.toContinuousLinearMap.hasSum (f.hasSum_repr x))
  refine h.congr_fun fun j => ?_
  have hj : f.repr x j = x j := rfl
  change M i j * x j = (U (f.repr x j • f j)) i
  rw [map_smul,hU,hj]
  change M i j * x j = x j * M i j
  ac_rfl

noncomputable def productDisplacement {I : Type} [Fintype I] (a : I → ℂ) :
    Matrix (Occupation I) (Occupation I) ℂ := fun u v => ∏ j, displacementMatrix (a j) (u j) (v j)

private theorem productDisplacement_columns {I : Type} [Fintype I] [DecidableEq I] (a : I → ℂ)
    (hStar : ∀ z u v, displacementMatrix (-z) u v = star (displacementMatrix z v u))
    (hZero : ∀ u v, displacementMatrix 0 u v = if u = v then 1 else 0)
    (hMul : ∀ (a b : I → ℂ) (u v : Occupation I),
      HasSum (fun w => productDisplacement a u w * productDisplacement b w v)
        (∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2) * displacementMatrix (a j + b j) (u j) (v j)))
    (u v : Occupation I) :
    HasSum (fun w => star (productDisplacement a w u) * productDisplacement a w v) (if u = v then 1 else 0) := by
  have hleft (w : Occupation I) : productDisplacement (-a) u w = star (productDisplacement a w u) := by
    unfold productDisplacement
    simp [star_prod,hStar]
  have hr (j : I) : (-a j * star (a j) - star (-a j) * a j) / 2 = 0 := by
    simp only [star_neg]
    ring
  have h := hMul (-a) a u v
  simp only [hleft,hr,Complex.exp_zero,one_mul,Pi.neg_apply,neg_add_cancel,hZero] at h
  by_cases huv : u = v
  · subst v
    simpa using h
  · obtain ⟨j,hj⟩ : ∃ j, u j ≠ v j := by simpa [funext_iff] using huv
    have hp : (∏ j, if u j = v j then (1 : ℂ) else 0) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
    rw [hp] at h
    simpa [huv] using h

/-- The product of number-basis Weyl matrices gives an actual isometric operator in the full Fock space. -/
theorem product_displacement_isometric_action_core {I : Type} [Fintype I] [DecidableEq I]
    (a : I → ℂ)
    (hStar : ∀ z u v, displacementMatrix (-z) u v = star (displacementMatrix z v u))
    (hZero : ∀ u v, displacementMatrix 0 u v = if u = v then 1 else 0)
    (hMul : ∀ (a b : I → ℂ) (u v : Occupation I),
      HasSum (fun w => productDisplacement a u w * productDisplacement b w v)
        (∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2) * displacementMatrix (a j + b j) (u j) (v j))) :
    ∃ U : Hilbert (Occupation I) →ₗᵢ[ℂ] Hilbert (Occupation I),
      ∀ x u, HasSum (fun v => productDisplacement a u v * x v) (U x u) :=
  kernel_isometry_of_orthonormal_columns _ (productDisplacement_columns a hStar hZero hMul)

noncomputable def displacementPhase {I : Type} [Fintype I] (a b : I → ℂ) : ℂ :=
  ∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2)

theorem matrix_action_on_number {I : Type} [DecidableEq I] (M : Matrix I I ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I) (hU : ∀ x i, HasSum (fun j => M i j * x j) (U x i)) (i j : I) :
    U (numberBasis I j) i = M i j := by
  have h := (hU (numberBasis I j) i).tsum_eq.symm
  rw [h, tsum_eq_single j]
  · simp [numberBasis_apply]
  · intro k hk
    simp [numberBasis_apply,hk]

/-- A Fock-space action of all displacement kernels satisfying the Weyl multiplication law. -/
theorem product_displacement_weyl_action_core {I : Type} [Fintype I] [DecidableEq I]
    (hStar : ∀ z u v, displacementMatrix (-z) u v = star (displacementMatrix z v u))
    (hZero : ∀ u v, displacementMatrix 0 u v = if u = v then 1 else 0)
    (hMul : ∀ (a b : I → ℂ) (u v : Occupation I),
      HasSum (fun w => productDisplacement a u w * productDisplacement b w v)
        (∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2) * displacementMatrix (a j + b j) (u j) (v j))) :
    ∃ W : (I → ℂ) → Hilbert (Occupation I) →ₗᵢ[ℂ] Hilbert (Occupation I),
      (∀ a x u, HasSum (fun v => productDisplacement a u v * x v) (W a x u)) ∧
      W 0 = LinearIsometry.id ∧
      ∀ a b x, W a (W b x) = displacementPhase a b • W (a+b) x := by
  classical
  choose W hW using fun a => product_displacement_isometric_action_core a hStar hZero hMul
  have hcol (a : I → ℂ) (u v : Occupation I) := matrix_action_on_number _ (W a) (hW a) u v
  have h0 (u v : Occupation I) : productDisplacement 0 u v = if u = v then 1 else 0 := by
    unfold productDisplacement
    simp only [Pi.zero_apply,hZero]
    split_ifs with huv
    · subst v; simp
    · obtain ⟨i,hi⟩ : ∃ i, u i ≠ v i := by simpa [funext_iff] using huv
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  refine ⟨W,hW,?_,?_⟩
  · ext x u
    have hx := (hW 0 x u).tsum_eq.symm
    change W 0 x u = x u
    rw [hx,tsum_eq_single u]
    · simp [h0]
    · intro v hv
      simp [h0, Ne.symm hv]
  · intro a b x
    have he (v : Occupation I) : W a (W b (numberBasis (Occupation I) v)) =
        displacementPhase a b • W (a+b) (numberBasis (Occupation I) v) := by
      ext u
      change W a (W b (numberBasis (Occupation I) v)) u =
          displacementPhase a b * W (a+b) (numberBasis (Occupation I) v) u
      rw [hcol (a+b)]
      have h := hW a (W b (numberBasis (Occupation I) v)) u
      simp_rw [hcol b] at h
      refine h.unique ?_
      simpa only [displacementPhase,productDisplacement,← Finset.prod_mul_distrib,Pi.add_apply] using hMul a b u v
    let F := (W a).toContinuousLinearMap.comp (W b).toContinuousLinearMap
    let G := displacementPhase a b • (W (a+b)).toContinuousLinearMap
    have hx := (numberBasis (Occupation I)).hasSum_repr x
    have hF := F.hasSum hx
    have hG := G.hasSum hx
    change F x = G x
    apply hF.unique
    exact hG.congr_fun (fun v => by
      rw [map_smul,map_smul]
      exact congrArg (fun w : Hilbert (Occupation I) => (numberBasis (Occupation I)).repr x v • w) (he v))


end GaussRepeaterNoGo.BranchVerification

open Matrix Filter
open scoped ENNReal ComplexOrder
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass NuclearExpansion)

namespace GaussRepeaterNoGo.BranchVerification

private theorem lpTwo_real_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private theorem sqrt_diag_sq {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M) (i : I) :
    (Real.sqrt ((M i i).re))^2 = (M i i).re := Real.sq_sqrt (posOp_diag_nonneg hp i)

private noncomputable def sqrtDiagVector {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) : Hilbert I := by
  refine ⟨fun i => ((Real.sqrt (M i i).re : ℝ) : ℂ), (memℓp_gen_iff lpTwo_real_pos).mpr ?_⟩
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    ENNReal.toReal_ofNat, Real.rpow_two, sqrt_diag_sq hp] using hs

private theorem diagVector_bound {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) (i j : I) :
    ‖M i j‖ ≤ ‖sqrtDiagVector hp hs i‖ * ‖sqrtDiagVector hp hs j‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow]
  change ‖M i j‖^2 ≤ ‖(Real.sqrt (M i i).re : ℂ)‖^2 * ‖(Real.sqrt (M j j).re : ℂ)‖^2
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),sqrt_diag_sq hp] using entry_sq_le_diag hp i j

private theorem lpTwo_holder : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
  simpa only [ENNReal.toReal_ofNat] using Real.HolderConjugate.two_two

private theorem psdRow_summable {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) (u : Hilbert I) (i : I) :
    Summable fun j => ‖M i j * u j‖ := by
  let w := sqrtDiagVector hp hs
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) ((lp.summable_mul lpTwo_holder w u).mul_left ‖w i‖)
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (diagVector_bound hp hs i j) (norm_nonneg _)

private theorem psdRow_bound {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) (u : Hilbert I) (i : I) :
    ‖∑' j, M i j * u j‖ ≤ ‖sqrtDiagVector hp hs i‖ * (‖sqrtDiagVector hp hs‖ * ‖u‖) := by
  let w := sqrtDiagVector hp hs
  refine (norm_tsum_le_tsum_norm (psdRow_summable hp hs u i)).trans ?_
  calc
    _ ≤ ∑' j, ‖w i‖ * (‖w j‖ * ‖u j‖) := (psdRow_summable hp hs u i).tsum_le_tsum
      (fun j => by rw [norm_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (diagVector_bound hp hs i j) (norm_nonneg _))
      ((lp.summable_mul lpTwo_holder w u).mul_left _)
    _ ≤ _ := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (lp.tsum_mul_le_mul_norm' lpTwo_holder w u) (norm_nonneg _)

private noncomputable def psdKernelApply {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) (u : Hilbert I) : Hilbert I := by
  let w := sqrtDiagVector hp hs
  let b := ‖w‖ * ‖u‖
  refine ⟨fun i => ∑' j, M i j * u j, (memℓp_gen_iff lpTwo_real_pos).mpr ?_⟩
  have hsum := (memℓp_gen_iff lpTwo_real_pos).mp w.property
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at hsum ⊢
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) (hsum.mul_right (b^2))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (psdRow_bound hp hs u i) 2

private theorem psdKernelApply_norm {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) (u : Hilbert I) :
    ‖psdKernelApply hp hs u‖ ≤ ‖sqrtDiagVector hp hs‖ ^ 2 * ‖u‖ := by
  let w := sqrtDiagVector hp hs
  let b := ‖w‖ * ‖u‖
  have hb : 0 ≤ b := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [pow_two,mul_assoc]
  change ‖psdKernelApply hp hs u‖ ≤ ‖w‖ * b
  apply lp.norm_le_of_tsum_le lpTwo_real_pos (mul_nonneg (norm_nonneg _) hb)
  rw [Real.mul_rpow (norm_nonneg _) hb, lp.norm_rpow_eq_tsum lpTwo_real_pos w, ← tsum_mul_right]
  have h1 := (memℓp_gen_iff lpTwo_real_pos).mp (psdKernelApply hp hs u).property
  have h2 := ((memℓp_gen_iff lpTwo_real_pos).mp w.property).mul_right (b ^ (2 : ℝ≥0∞).toReal)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at h1 h2 ⊢
  refine h1.tsum_le_tsum (fun i => ?_) h2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (psdRow_bound hp hs u i) 2

private noncomputable def psdKernelOperator {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) : Hilbert I →L[ℂ] Hilbert I :=
  (show Hilbert I →ₗ[ℂ] Hilbert I from {
    toFun := psdKernelApply hp hs
    map_add' := by
      intro u v
      apply Subtype.ext
      funext i
      change (∑' j, M i j * (u j + v j)) = (∑' j, M i j * u j) + ∑' j, M i j * v j
      simp_rw [mul_add]
      exact (psdRow_summable hp hs u i).of_norm.tsum_add (psdRow_summable hp hs v i).of_norm
    map_smul' := by
      intro c u
      apply Subtype.ext
      funext i
      change (∑' j, M i j * (c * u j)) = c * ∑' j, M i j * u j
      rw [← tsum_mul_left]
      exact tsum_congr fun j => by ring }).mkContinuous _ (psdKernelApply_norm hp hs)

private theorem psdKernelOperator_basis {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) (i j : I) : psdKernelOperator hp hs (numberBasis I j) i = M i j := by
  classical
  change (∑' k, M i k * (numberBasis I j) k) = _
  have h (k : I) : (numberBasis I j) k = if k = j then 1 else 0 := by
    rw [← (numberBasis I).repr_symm_single j]
    change lp.single (E := fun _ : I => ℂ) 2 j (1 : ℂ) k = _
    simp [lp.single_apply,Pi.single_apply]
  rw [tsum_eq_single j]
  · simp [h]
  · intro k hk
    simp [h,hk]

private theorem psdKernelOperator_positive {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) : (psdKernelOperator hp hs).IsPositive := by
  classical
  let A := psdKernelOperator hp hs
  let b := numberBasis I
  have hEntry (i j : I) : inner ℂ (b i) (A (b j)) = M i j := by
    rw [← b.repr_symm_single i]
    change inner ℂ (lp.single (E := fun _ : I => ℂ) 2 i 1) (A (b j)) = _
    rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
    exact psdKernelOperator_basis hp hs i j
  have hnonneg (u : Hilbert I) : 0 ≤ inner ℂ u (A u) := by
    let S := {z : ℂ | 0 ≤ z}
    have hclosed : IsClosed S := by
      change IsClosed {z : ℂ | 0 ≤ z}
      have he : {z : ℂ | 0 ≤ z} = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | z.im = 0} := by
        ext z
        change 0 ≤ z ↔ 0 ≤ z.re ∧ z.im = 0
        exact RCLike.nonneg_iff
      rw [he]
      exact (isClosed_le continuous_const Complex.continuous_re).inter (isClosed_eq Complex.continuous_im continuous_const)
    have ht := b.hasSum_repr u
    apply hclosed.mem_of_tendsto ((by fun_prop : Continuous fun y : Hilbert I => inner ℂ y (A y)).continuousAt.tendsto.comp ht)
    apply Filter.Eventually.of_forall
    intro s
    change 0 ≤ inner ℂ (∑ i ∈ s, b.repr u i • b i) (A (∑ i ∈ s, b.repr u i • b i))
    have he : inner ℂ (∑ i ∈ s, b.repr u i • b i) (A (∑ i ∈ s, b.repr u i • b i)) =
        ∑ i ∈ s, ∑ j ∈ s, star (b.repr u i) * M i j * b.repr u j := by
      rw [map_sum,sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul,inner_smul_left,inner_smul_right,hEntry]
      change star (b.repr u i) * (b.repr u j * M i j) = _
      ring
    rw [he]
    exact RCLike.nonneg_iff.mpr ⟨(hp s (b.repr u)).2,(hp s (b.repr u)).1⟩
  apply (ContinuousLinearMap.isPositive_toLinearMap_iff A).mp
  apply (LinearMap.isPositive_iff_complex A.toLinearMap).mpr
  intro u
  have h := hnonneg u
  have he : star (inner ℂ u (A u)) = inner ℂ (A u) u := inner_conj_symm _ _
  obtain ⟨h₁',h₂'⟩ := RCLike.nonneg_iff.mp h
  have h' : 0 ≤ inner ℂ (A u) u := by
    rw [← he]
    apply RCLike.nonneg_iff.mpr
    refine ⟨h₁',?_⟩
    change (star (inner ℂ u (A u))).im = 0
    rw [Complex.star_def, Complex.conj_im]
    exact neg_eq_zero.mpr h₂'
  obtain ⟨h₁,h₂⟩ := RCLike.nonneg_iff.mp h'
  exact ⟨Complex.ext rfl h₂.symm,h₁⟩

private theorem positive_operator_square_root {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : A.IsPositive) :
    ∃ B : H →L[ℂ] H, IsSelfAdjoint B ∧ B * B = A := by
  obtain ⟨B,hB,_,hBB⟩ :=
    CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts hA.isSelfAdjoint hA.spectrumRestricts
  exact ⟨B,hB,hBB⟩

set_option maxHeartbeats 350000 in
/-- A positive number-basis kernel with finite diagonal mass is nuclear. The positive
square root of its bounded operator gives a summable rank-one expansion. -/
theorem positive_gram_expansion {I : Type} [Countable I] {M : Matrix I I ℂ}
    (hp : IsPosOp M) (hs : Summable (fun i => (M i i).re)) :
    ∃ f : ℕ → Hilbert I, Summable (fun k => ‖f k‖ * ‖f k‖) ∧
      (∑' k, ‖f k‖ * ‖f k‖) = realTrace M ∧
      (∀ i j, M i j = ∑' k, f k i * star (f k j)) := by
  classical
  letI : Encodable I := Encodable.ofCountable I
  let A := psdKernelOperator hp hs
  let b := numberBasis I
  have hA : A.IsPositive := psdKernelOperator_positive hp hs
  obtain ⟨B,hB,hBB⟩ := positive_operator_square_root A hA
  have hBs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB

  have hcoord (x : Hilbert I) (i : I) : inner ℂ (b i) x = x i := (b.repr_apply_apply x i).symm
  let v (i : I) := B (b i)
  have hsymm (x y : Hilbert I) : inner ℂ (B x) y = inner ℂ x (B y) := hBs x y
  have hG (i j : I) : inner ℂ (v i) (v j) = M i j := calc
    _ = inner ℂ (b i) (B (B (b j))) := hsymm (b i) (B (b j))
    _ = inner ℂ (b i) (A (b j)) := congrArg (fun Q : Hilbert I →L[ℂ] Hilbert I =>
      inner ℂ (b i) (Q (b j))) hBB
    _ = A (b j) i := hcoord _ _
    _ = _ := psdKernelOperator_basis hp hs i j
  have hG' (i j : I) : HasSum (fun k => v k i * star (v k j)) (M i j) := by
    rw [← hG]
    refine (b.hasSum_inner_mul_inner (v i) (v j)).congr_fun fun k => ?_
    have h₁ : inner ℂ (v i) (b k) = v k i :=
      (hsymm (b i) (b k)).trans (hcoord _ _)
    have h₂ : inner ℂ (b k) (v j) = star (v k j) :=
      ((hsymm (b k) (b j)).symm.trans (inner_conj_symm _ _).symm).trans
        (congrArg star (hcoord _ _))
    exact (congrArg₂ (· * ·) h₁ h₂).symm
  have hv (i : I) : ‖v i‖ * ‖v i‖ = (M i i).re := by
    have hi : inner ℂ (v i) (v i) = ((‖v i‖ : ℝ) : ℂ)^2 := inner_self_eq_norm_sq_to_K _
    have he := congrArg Complex.re (hi.symm.trans (hG i i))
    simpa only [pow_two,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using he
  let f : ℕ → Hilbert I := Function.extend Encodable.encode v 0
  have hf (i : I) : f (Encodable.encode i) = v i := Function.Injective.extend_apply Encodable.encode_injective _ _ _
  have hzero (k : ℕ) (hk : k ∉ Set.range (Encodable.encode (α := I))) : f k = 0 :=
    Function.extend_apply' _ _ _ hk
  have hsum : HasSum (fun k => ‖f k‖ * ‖f k‖) (realTrace M) := by
    have he (k : ℕ) (hk : k ∉ Set.range (Encodable.encode (α := I))) : ‖f k‖ * ‖f k‖ = 0 := by
      rw [hzero k hk,norm_zero,zero_mul]
    apply (Encodable.encode_injective.hasSum_iff he).mp
    refine hs.hasSum.congr_fun fun i => ?_
    change ‖f (Encodable.encode i)‖ * ‖f (Encodable.encode i)‖ = (M i i).re
    exact (congrArg (fun u : Hilbert I => ‖u‖ * ‖u‖) (hf i)).trans (hv i)
  refine ⟨f,hsum.summable,hsum.tsum_eq,fun i j => ?_⟩
  have hzero' (k : ℕ) (hk : k ∉ Set.range (Encodable.encode (α := I))) : f k i * star (f k j) = 0 := by
    simp [hzero k hk]
  have hsum' : HasSum (fun k => f k i * star (f k j)) (M i j) := by
    apply (Encodable.encode_injective.hasSum_iff hzero').mp
    refine (hG' i j).congr_fun fun k => ?_
    change f (Encodable.encode k) i * star (f (Encodable.encode k) j) = v k i * star (v k j)
    exact congrArg (fun u : Hilbert I => u i * star (u j)) (hf k)
  exact hsum'.tsum_eq.symm

theorem traceClass_of_positive_summable_diag {I : Type} [Countable I] {M : Matrix I I ℂ}
    (hp : IsPosOp M) (hs : Summable (fun i => (M i i).re)) : IsTraceClass M := by
  obtain ⟨f,hf,_,he⟩ := positive_gram_expansion hp hs
  exact ⟨⟨f,f,hf,he⟩⟩

end GaussRepeaterNoGo.BranchVerification

open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (NuclearExpansion IsTraceClass)

namespace GaussRepeaterNoGo.BranchVerification

/-- The coefficient trace of a bounded operator against a trace-class kernel. -/
noncomputable def matrixPairing {I : Type} (E X : Matrix I I ℂ) : ℂ :=
  ∑' i, ∑' j, E i j * X j i

theorem matrixPairing_summable {I : Type} (E : Matrix I I ℂ) (W : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hW : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (W z i))
    {X : Matrix I I ℂ} (hX : IsTraceClass X) :
    (∀ i, Summable fun j => E i j * X j i) ∧ Summable (fun i => ∑' j, E i j * X j i) := by
  obtain ⟨R⟩ := hX
  obtain ⟨h₁,h₂,_,_⟩ := BosonicLearn.effect_trace_pairing E W.toContinuousLinearMap hW X R
  exact ⟨h₁,h₂⟩

theorem matrixPairing_positive_norm_le {I : Type} [Countable I]
    (E : Matrix I I ℂ) (W : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hW : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (W z i))
    {X : Matrix I I ℂ} (hX : IsTraceClass X) (hp : IsPosOp X) :
    ‖matrixPairing E X‖ ≤ realTrace X := by
  obtain ⟨f,hf,ht,he⟩ := positive_gram_expansion hp (sum_reDiag hX)
  let R : NuclearExpansion X := ⟨f,f,hf,he⟩
  obtain ⟨_,_,hs,h⟩ := BosonicLearn.effect_trace_pairing E W.toContinuousLinearMap hW X R
  change matrixPairing E X = ∑' k, inner ℂ (f k) (W (f k)) at h
  change Summable (fun k => inner ℂ (f k) (W (f k))) at hs
  rw [h,← ht]
  refine (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum (fun k => ?_) hf)
  simpa only [LinearIsometry.norm_map] using norm_inner_le_norm (𝕜 := ℂ) (f k) (W (f k))

theorem matrixPairing_add {I : Type} (E : Matrix I I ℂ) (W : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hW : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (W z i))
    {X Y : Matrix I I ℂ} (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    matrixPairing E (X + Y) = matrixPairing E X + matrixPairing E Y := by
  obtain ⟨hX₁,hX₂⟩ := matrixPairing_summable E W hW hX
  obtain ⟨hY₁,hY₂⟩ := matrixPairing_summable E W hW hY
  unfold matrixPairing
  simp only [Matrix.add_apply,mul_add]
  simp_rw [fun i => (hX₁ i).tsum_add (hY₁ i)]
  exact hX₂.tsum_add hY₂

theorem matrixPairing_smul {I : Type} (E : Matrix I I ℂ) (c : ℂ) (X : Matrix I I ℂ) :
    matrixPairing E (c • X) = c * matrixPairing E X := by
  unfold matrixPairing
  simp only [Matrix.smul_apply,smul_eq_mul]
  simp_rw [show ∀ i j, E i j * (c * X j i) = c * (E i j * X j i) from fun i j => by ring,tsum_mul_left]

theorem matrixPairing_sub {I : Type} (E : Matrix I I ℂ) (W : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hW : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (W z i))
    {X Y : Matrix I I ℂ} (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    matrixPairing E (X - Y) = matrixPairing E X - matrixPairing E Y := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ Y,
    matrixPairing_add E W hW hX (traceClass_scalar (-1) hY),matrixPairing_smul]
  ring

end GaussRepeaterNoGo.BranchVerification

open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (NuclearExpansion IsTraceClass)

namespace GaussRepeaterNoGo.BranchVerification

/-- The pairing with a bounded isometry agrees with the reversed order of the
coefficient trace when the adjoint is represented by the inverse isometry. -/
theorem matrixPairing_reverse {I : Type}
    (E F : Matrix I I ℂ) (U V : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hU : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (U z i))
    (hV : ∀ (z : Hilbert I) (i : I), HasSum (fun j => F i j * z j) (V z i))
    (hstar : ∀ i j, star (F i j) = E j i) (hInv : ∀ z, U (V z) = z)
    {X : Matrix I I ℂ} (hX : IsTraceClass X) :
    (∑' i, ∑' j, X i j * E j i) = matrixPairing E X := by
  classical
  obtain ⟨R⟩ := hX
  let Y : Matrix I I ℂ := fun i j => star (X j i)
  let S : NuclearExpansion Y := ⟨R.right,R.left,by simpa [mul_comm] using R.summable,fun i j => by
    change star (X j i) = ∑' n, R.right n i * star (R.left n j)
    rw [R.coefficients j i,tsum_star]
    exact tsum_congr fun n => by rw [star_mul,star_star]⟩
  have he := (BosonicLearn.effect_trace_pairing E U.toContinuousLinearMap hU X R).2.2.2
  have hf := congrArg star (BosonicLearn.effect_trace_pairing F V.toContinuousLinearMap hV Y S).2.2.2
  have hterm (i j : I) : star (F i j * Y j i) = X i j * E j i := by
    change star (F i j * star (X i j)) = X i j * E j i
    rw [star_mul,hstar,star_star]
  simp_rw [tsum_star,hterm] at hf
  change (∑' i, ∑' j, X i j * E j i) = ∑' n, star (inner ℂ (R.left n) (V (R.right n))) at hf
  have hinner (n : ℕ) : star (inner ℂ (R.left n) (V (R.right n))) =
      inner ℂ (R.right n) (U (R.left n)) := calc
    _ = inner ℂ (V (R.right n)) (R.left n) := inner_conj_symm _ _
    _ = inner ℂ (U (V (R.right n))) (U (R.left n)) := (U.inner_map_map _ _).symm
    _ = _ := congrArg (fun x : Hilbert I => inner ℂ x (U (R.left n))) (hInv _)
  exact hf.trans ((tsum_congr hinner).trans he.symm)

end GaussRepeaterNoGo.BranchVerification

open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (productCoeff)

namespace GaussRepeaterNoGo.BranchVerification

private theorem kernel_column_gram {I : Type} [DecidableEq I] (E : Matrix I I ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hU : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (U z i))
    (i j : I) :
    HasSum (fun k => star (E k i) * E k j) (if i = j then 1 else 0) := by
  let b := numberBasis I
  have h := lp.hasSum_inner (𝕜 := ℂ) (U (b i)) (U (b j))
  have hgram : inner ℂ (U (b i)) (U (b j)) = (if i = j then 1 else 0) :=
    (U.inner_map_map (b i) (b j)).trans (orthonormal_iff_ite.mp b.orthonormal i j)
  rw [hgram] at h
  apply h.congr_fun
  intro k
  have hi := matrix_action_on_number E U hU k i
  have hj := matrix_action_on_number E U hU k j
  rw [RCLike.inner_apply]
  change star (E k i) * E k j = U (b j) k * star (U (b i) k)
  exact (congrArg₂ (fun a b : ℂ => star a * b) hi.symm hj.symm).trans (mul_comm _ _)

/-- The product matrix of two isometries defines an isometry on the basis product. -/
theorem product_kernel_isometry {I A : Type}
    (E : Matrix I I ℂ) (G : Matrix A A ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I) (W : Hilbert A →ₗᵢ[ℂ] Hilbert A)
    (hU : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (U z i))
    (hW : ∀ (z : Hilbert A) (i : A), HasSum (fun j => G i j * z j) (W z i)) :
    ∃ UW : Hilbert (I × A) →ₗᵢ[ℂ] Hilbert (I × A),
      ∀ (z : Hilbert (I × A)) (i : I × A), HasSum (fun j => productCoeff E G i j * z j) (UW z i) := by
  classical
  apply kernel_isometry_of_orthonormal_columns
  intro i j
  have H₁ := kernel_column_gram E U hU i.1 j.1
  have H₂ := kernel_column_gram G W hW i.2 j.2
  have hs := summable_mul_of_summable_norm H₁.summable.norm H₂.summable.norm
  have ht := tsum_mul_tsum_of_summable_norm H₁.summable.norm H₂.summable.norm
  rw [H₁.tsum_eq,H₂.tsum_eq] at ht
  have he : (if i.1 = j.1 then (1 : ℂ) else 0) * (if i.2 = j.2 then 1 else 0) = (if i = j then 1 else 0) := by
    simp [Prod.ext_iff]
    split <;> split <;> simp_all
  rw [he] at ht
  have h := ht.symm ▸ hs.hasSum
  exact h.congr_fun fun p => by
    unfold productCoeff
    rw [star_mul]
    ring

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ComplexOrder
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33
  (IsTraceClass State IsTraceClassChannel tensorApply productCoeff IsDensity)

namespace GaussRepeaterNoGo.BranchVerification

private theorem tensorApply_channel_add {I J A : Type} {T : Matrix I I ℂ → Matrix J J ℂ}
    (hT : IsTraceClassChannel T) {X Y : Matrix (I × A) (I × A) ℂ}
    (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    tensorApply T (X + Y) = tensorApply T X + tensorApply T Y := by
  ext ⟨i,a⟩ ⟨j,b⟩
  let e (c : A) (i : I) := (i,c)
  have he (c : A) : Function.Injective (e c) := fun _ _ h => congrArg Prod.fst h
  have h := hT.2.1 (X.submatrix (e a) (e b)) (Y.submatrix (e a) (e b))
    (traceClass_corner hX _ _ (he a) (he b)) (traceClass_corner hY _ _ (he a) (he b))
  exact congrFun (congrFun h i) j

theorem tensorApply_channel_smul {I J A : Type} {T : Matrix I I ℂ → Matrix J J ℂ}
    (hT : IsTraceClassChannel T) (c : ℂ) {X : Matrix (I × A) (I × A) ℂ} (hX : IsTraceClass X) :
    tensorApply T (c • X) = c • tensorApply T X := by
  ext ⟨i,a⟩ ⟨j,b⟩
  let e (c : A) (i : I) := (i,c)
  have he (c : A) : Function.Injective (e c) := fun _ _ h => congrArg Prod.fst h
  exact congrFun (congrFun (hT.2.2.1 c _ (traceClass_corner hX _ _ (he a) (he b))) i) j

private theorem tensorApply_channel_sub {I J A : Type} {T : Matrix I I ℂ → Matrix J J ℂ}
    (hT : IsTraceClassChannel T) {X Y : Matrix (I × A) (I × A) ℂ}
    (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    tensorApply T (X - Y) = tensorApply T X - tensorApply T Y := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ Y,
    tensorApply_channel_add hT hX (traceClass_scalar (-1) hY),tensorApply_channel_smul hT _ hY]
  simp [sub_eq_add_neg]

private theorem amplified_positive_trace {I J A : Type} [Countable J] [Countable A]
    {T : Matrix I I ℂ → Matrix J J ℂ} (hT : IsTraceClassChannel T)
    {X : Matrix (I × A) (I × A) ℂ} (hX : IsTraceClass X) (hp : IsPosOp X) :
    IsTraceClass (tensorApply T X) ∧ IsPosOp (tensorApply T X) ∧
    realTrace (tensorApply T X) = realTrace X := by
  let p := realTrace X
  rcases (realTrace_nonneg hp).eq_or_lt with hz | hpos
  · have hzero := zero_of_positive_trace_zero hX hp hz.symm
    have hz' : (tensorApply T (0 : Matrix (I × A) (I × A) ℂ)) = 0 := by
      ext i j
      change T 0 i.1 j.1 = _
      have h : T 0 = 0 := by simpa using hT.2.2.1 0 0 traceClass_zero
      rw [h]
      rfl
    rw [hzero,hz']
    exact ⟨traceClass_zero,posSemidef_finite_quad PosSemidef.zero,by simp [realTrace]⟩
  · let Z := ((p⁻¹ : ℝ) : ℂ) • X
    have hZ := traceClass_scalar ((p⁻¹ : ℝ) : ℂ) hX
    have hZd : IsDensity Z := ⟨hZ, posOp_real_smul _ (inv_nonneg.mpr hpos.le) hp, sum_reDiag hZ, by
      change realTrace Z = 1
      rw [realTrace_real_smul, inv_mul_cancel₀ hpos.ne']⟩
    have hY := traceClassChannel_map_density_countable_ancilla T hT (⟨Z,hZd⟩ : State (I × A))
    have hYZ : IsDensity (tensorApply T Z) := hY
    have he : (p : ℂ) • Z = X := by
      dsimp [Z]; rw [smul_smul, mul_inv_cancel₀ hpos.ne',one_smul]
    have he' : tensorApply T X = (p : ℂ) • tensorApply T Z := by
      rw [← tensorApply_channel_smul hT (p : ℂ) hZ,he]
    rw [he']
    exact ⟨traceClass_scalar _ hYZ.1,posOp_real_smul _ hpos.le hYZ.2.1,by
      rw [realTrace_real_smul,show realTrace (tensorApply T Z) = 1 from hYZ.2.2.2,mul_one]⟩

theorem matrixPairing_product {I A : Type}
    (E : Matrix I I ℂ) (F : Matrix A A ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I) (V : Hilbert A →ₗᵢ[ℂ] Hilbert A)
    (hU : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (U z i))
    (hV : ∀ (z : Hilbert A) (i : A), HasSum (fun j => F i j * z j) (V z i))
    {X : Matrix I I ℂ} {Y : Matrix A A ℂ} (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    matrixPairing (productCoeff E F) (productCoeff X Y) =
      matrixPairing E X * matrixPairing F Y := by
  obtain ⟨hsx,htx⟩ := matrixPairing_summable E U hU hX
  obtain ⟨hsy,hty⟩ := matrixPairing_summable F V hV hY
  unfold matrixPairing
  have he (p q : I × A) : productCoeff E F p q * productCoeff X Y q p =
      (E p.1 q.1 * X q.1 p.1) * (F p.2 q.2 * Y q.2 p.2) := by unfold productCoeff; ring
  simp_rw [he, ← fun p : I × A =>
    tsum_mul_tsum_of_summable_norm (hsx p.1).norm (hsy p.2).norm]
  exact (tsum_mul_tsum_of_summable_norm htx.norm hty.norm).symm

private theorem tensorApply_product {I J A : Type} {T : Matrix I I ℂ → Matrix J J ℂ}
    (hT : IsTraceClassChannel T) {X : Matrix I I ℂ} (hX : IsTraceClass X) (Y : Matrix A A ℂ) :
    tensorApply T (productCoeff X Y) = productCoeff (T X) Y := by
  ext ⟨i,a⟩ ⟨j,b⟩
  have he : (fun u v => X u v * Y a b : Matrix I I ℂ) = Y a b • X := by
    ext u v
    change X u v * Y a b = Y a b * X u v
    exact mul_comm _ _
  change T (fun u v => X u v * Y a b) i j = T X i j * Y a b
  rw [he,hT.2.2.1 _ _ hX]
  exact mul_comm _ _

private theorem tensorApply_channel_finset_sum {I J A B : Type}
    {T : Matrix I I ℂ → Matrix J J ℂ} (hT : IsTraceClassChannel T)
    (s : Finset B) (M : B → Matrix (I × A) (I × A) ℂ)
    (hM : ∀ i ∈ s, IsTraceClass (M i)) :
    tensorApply T (∑ i ∈ s, M i) = ∑ i ∈ s, tensorApply T (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h : T 0 = 0 := by simpa using hT.2.2.1 0 0 traceClass_zero
    ext i j
    exact congrFun (congrFun h i.1) j.1
  | @insert i s hi ih =>
    have hrest (j : B) (hj : j ∈ s) := hM j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      tensorApply_channel_add hT (hM i (Finset.mem_insert_self _ _)) (traceClass_sum _ _ hrest),
      ih hrest]

theorem matrixPairing_finset_sum {I B : Type} (E : Matrix I I ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hU : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (U z i))
    (s : Finset B) (M : B → Matrix I I ℂ) (hM : ∀ i ∈ s, IsTraceClass (M i)) :
    matrixPairing E (∑ i ∈ s, M i) = ∑ i ∈ s, matrixPairing E (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matrixPairing]
  | @insert i s hi ih =>
    have hrest (j : B) (hj : j ∈ s) := hM j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      matrixPairing_add E U hU (hM i (Finset.mem_insert_self _ _)) (traceClass_sum _ _ hrest),
      ih hrest]

private theorem matrixPairing_amplified_finite {I J A : Type}
    (T : Matrix I I ℂ → Matrix J J ℂ) (hT : IsTraceClassChannel T)
    (E : Matrix I I ℂ) (F : Matrix J J ℂ) (G : Matrix A A ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I) (V : Hilbert J →ₗᵢ[ℂ] Hilbert J)
    (W : Hilbert A →ₗᵢ[ℂ] Hilbert A)
    (UW : Hilbert (I × A) →ₗᵢ[ℂ] Hilbert (I × A))
    (VW : Hilbert (J × A) →ₗᵢ[ℂ] Hilbert (J × A))
    (hU : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (U z i))
    (hV : ∀ (z : Hilbert J) (i : J), HasSum (fun j => F i j * z j) (V z i))
    (hW : ∀ (z : Hilbert A) (i : A), HasSum (fun j => G i j * z j) (W z i))
    (hUW : ∀ (z : Hilbert (I × A)) (i : I × A), HasSum (fun j => productCoeff E G i j * z j) (UW z i))
    (hVW : ∀ (z : Hilbert (J × A)) (i : J × A), HasSum (fun j => productCoeff F G i j * z j) (VW z i))
    (c : ℂ) (h : ∀ Z, IsTraceClass Z → matrixPairing F (T Z) = c * matrixPairing E Z)
    {X : Matrix (I × A) (I × A) ℂ} (hX : IsTraceClass X) (s : Finset A)
    (hXsupport : ∀ i j : I × A, i.2 ∉ s ∨ j.2 ∉ s → X i j = 0) :
    matrixPairing (productCoeff F G) (tensorApply T X) = c * matrixPairing (productCoeff E G) X := by
  classical
  let B (a b : A) := X.submatrix (fun u => (u,a)) (fun v => (v,b))
  let M (a b : A) := productCoeff (B a b) (Matrix.single a b 1)
  let N (a b : A) := productCoeff (T (B a b)) (Matrix.single a b 1)
  have hB (a b : A) : IsTraceClass (B a b) :=
    traceClass_corner hX _ _ (fun _ _ h => congrArg Prod.fst h) (fun _ _ h => congrArg Prod.fst h)
  have hM (a b : A) : IsTraceClass (M a b) := traceClass_tensor (hB a b) (traceClass_single a b 1)
  have hN (a b : A) : IsTraceClass (N a b) := traceClass_tensor (hT.1 _ (hB a b)) (traceClass_single a b 1)
  have hXrep : X = ∑ a ∈ s, ∑ b ∈ s, M a b := by
    ext ⟨i,p⟩ ⟨j,q⟩
    simp only [Matrix.sum_apply, M, productCoeff, Matrix.single_apply]
    have he (a : A) : (∑ b ∈ s, B a b i j * (if a = p ∧ b = q then (1 : ℂ) else 0)) =
        if a = p ∧ q ∈ s then B a q i j else 0 := by
      by_cases hq : q ∈ s <;> by_cases ha : a = p <;>
      simp [hq,ha,Finset.sum_ite_eq']
    simp_rw [he]
    by_cases hp : p ∈ s <;> by_cases hq : q ∈ s
    · simp [hp,hq,Finset.sum_ite_eq',B]
    · simp [hq,hXsupport (i,p) (j,q) (Or.inr hq)]
    · simp [hp,hq,Finset.sum_ite_eq',hXsupport (i,p) (j,q) (Or.inl hp)]
    · simp [hq,hXsupport (i,p) (j,q) (Or.inl hp)]
  have hYrep : tensorApply T X = ∑ a ∈ s, ∑ b ∈ s, N a b := by
    rw [hXrep,tensorApply_channel_finset_sum hT s _ (fun a _ => traceClass_sum _ _ fun b _ => hM a b)]
    exact Finset.sum_congr rfl fun a _ => by
      rw [tensorApply_channel_finset_sum hT s _ (fun b _ => hM a b)]
      exact Finset.sum_congr rfl fun b _ => tensorApply_product hT (hB a b) _
  rw [hYrep, matrixPairing_finset_sum _ VW hVW s _ (fun a _ => traceClass_sum _ _ (fun b _ => hN a b))]
  conv_rhs =>
    rw [hXrep, matrixPairing_finset_sum _ UW hUW s _ (fun a _ => traceClass_sum _ _ (fun b _ => hM a b))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [matrixPairing_finset_sum _ VW hVW s _ (fun b _ => hN a b),
    matrixPairing_finset_sum _ UW hUW s _ (fun b _ => hM a b), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show N a b = productCoeff (T (B a b)) (Matrix.single a b 1) from rfl,
    show M a b = productCoeff (B a b) (Matrix.single a b 1) from rfl,
    matrixPairing_product _ _ V W hV hW (hT.1 _ (hB a b)) (traceClass_single a b 1),
    matrixPairing_product _ _ U W hU hW (hB a b) (traceClass_single a b 1),h _ (hB a b),mul_assoc]

/-- A bounded isometric test identity for a channel survives tensoring with the
identity on a countable reference and evaluating on an arbitrary joint state. -/
theorem matrixPairing_amplified_channel {I J A : Type} [Countable I] [Countable J] [Countable A]
    (T : Matrix I I ℂ → Matrix J J ℂ) (hT : IsTraceClassChannel T)
    (E : Matrix I I ℂ) (F : Matrix J J ℂ) (G : Matrix A A ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I) (V : Hilbert J →ₗᵢ[ℂ] Hilbert J)
    (W : Hilbert A →ₗᵢ[ℂ] Hilbert A)
    (UW : Hilbert (I × A) →ₗᵢ[ℂ] Hilbert (I × A))
    (VW : Hilbert (J × A) →ₗᵢ[ℂ] Hilbert (J × A))
    (hU : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (U z i))
    (hV : ∀ (z : Hilbert J) (i : J), HasSum (fun j => F i j * z j) (V z i))
    (hW : ∀ (z : Hilbert A) (i : A), HasSum (fun j => G i j * z j) (W z i))
    (hUW : ∀ (z : Hilbert (I × A)) (i : I × A), HasSum (fun j => productCoeff E G i j * z j) (UW z i))
    (hVW : ∀ (z : Hilbert (J × A)) (i : J × A), HasSum (fun j => productCoeff F G i j * z j) (VW z i))
    (c : ℂ) (h : ∀ Z, IsTraceClass Z → matrixPairing F (T Z) = c * matrixPairing E Z)
    (ρ : State (I × A)) :
    matrixPairing (productCoeff F G) (tensorApply T ρ.coefficients) =
      c * matrixPairing (productCoeff E G) ρ.coefficients := by
  classical
  let X := ρ.coefficients
  let ϕ := matrixPairing (productCoeff E G)
  let ψ := matrixPairing (productCoeff F G)
  let Φ : Matrix (I × A) (I × A) ℂ → Matrix (J × A) (J × A) ℂ := tensorApply T
  change ψ (Φ X) = c * ϕ X
  by_contra hn
  let r := ‖ψ (Φ X) - c * ϕ X‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let ε := r / (‖c‖ + 1)
  have hε : 0 < ε := div_pos hr (by positivity)
  obtain ⟨s,D,H,hD,hH,hDp,hHp,hrep,ht⟩ := density_finite_corner_positive_error ρ.density ε hε
  let B := finiteFockCorner s X
  have hB : IsTraceClass B := traceClass_finiteFockCorner s ρ.density.1
  have hBp : IsPosOp B := positive_finiteFockCorner s ρ.density.2.1
  have hY := amplified_positive_trace hT hB hBp
  have hTD := amplified_positive_trace hT hD hDp
  have hTH := amplified_positive_trace hT hH hHp
  have hc : ψ (Φ B) = c * ϕ B := by
    refine matrixPairing_amplified_finite T hT E F G U V W UW VW hU hV hW hUW hVW c h hB (s.image Prod.snd) ?_
    intro i j hij
    change finiteFockCorner s X i j = 0
    rw [finiteFockCorner_apply,if_neg]
    exact fun ⟨hi,hj⟩ => hij.elim (fun H => H (Finset.mem_image_of_mem Prod.snd hi))
      (fun H => H (Finset.mem_image_of_mem Prod.snd hj))
  have hdiff : IsTraceClass (D-H) := traceClass_add hD (by simpa using traceClass_scalar (-1) hH)
  have htdiff : IsTraceClass (Φ D - Φ H) := traceClass_add hTD.1 (by simpa using traceClass_scalar (-1) hTH.1)
  have hx : ϕ X = ϕ B + (ϕ D - ϕ H) := by
    change X = B + (D-H) at hrep
    rw [hrep]
    exact (matrixPairing_add _ UW hUW hB hdiff).trans
      (congrArg (ϕ B + ·) (matrixPairing_sub _ UW hUW hD hH))
  have hy : ψ (Φ X) = ψ (Φ B) + (ψ (Φ D) - ψ (Φ H)) := by
    have hre : Φ X = Φ B + (Φ D - Φ H) := by
      change X = B + (D-H) at hrep
      simpa only [Φ,tensorApply_channel_add hT hB hdiff,tensorApply_channel_sub hT hD hH] using congrArg Φ hrep
    rw [hre]
    exact (matrixPairing_add _ VW hVW hY.1 htdiff).trans
      (congrArg (ψ (Φ B) + ·) (matrixPairing_sub _ VW hVW hTD.1 hTH.1))
  have hϕ : ‖ϕ D - ϕ H‖ ≤ realTrace D + realTrace H :=
    (norm_sub_le _ _).trans (add_le_add (matrixPairing_positive_norm_le _ UW hUW hD hDp)
      (matrixPairing_positive_norm_le _ UW hUW hH hHp))
  have hψ : ‖ψ (Φ D) - ψ (Φ H)‖ ≤ realTrace D + realTrace H := by
    rw [← hTD.2.2,← hTH.2.2]
    exact (norm_sub_le _ _).trans (add_le_add (matrixPairing_positive_norm_le _ VW hVW hTD.1 hTD.2.1)
      (matrixPairing_positive_norm_le _ VW hVW hTH.1 hTH.2.1))
  have heq : ψ (Φ X) - c * ϕ X = (ψ (Φ D) - ψ (Φ H)) - c * (ϕ D - ϕ H) := by
    rw [hx,hy,hc]
    ring
  have cmp : r ≤ (‖c‖ + 1) * (realTrace D + realTrace H) := calc
    r = ‖(ψ (Φ D) - ψ (Φ H)) - c * (ϕ D - ϕ H)‖ := congrArg norm heq
    _ ≤ ‖ψ (Φ D) - ψ (Φ H)‖ + ‖c‖ * ‖ϕ D - ϕ H‖ := by simpa [norm_mul] using norm_sub_le (ψ (Φ D) - ψ (Φ H)) (c * (ϕ D - ϕ H))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hϕ (norm_nonneg c)]
  have hlt := (lt_div_iff₀ (show 0 < ‖c‖ + 1 by positivity)).mp ht
  rw [mul_comm] at hlt
  exact (not_lt_of_ge cmp) hlt

end GaussRepeaterNoGo.BranchVerification

open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33
  (IsTraceClass IsDensity State tensorApply productCoeff)
open QAlgorithms.Papers.Independent.Support50.P14
  (OscillatorKernel oscillatorCharacteristic oscillatorWeylKernel)

namespace GaussRepeaterNoGo.BranchVerification

structure WeylKernelAction (I : Type) [Fintype I] where
  apply : (I × Fin 2 → ℝ) → Hilbert (Occupation I) →ₗᵢ[ℂ] Hilbert (Occupation I)
  row : ∀ (ξ : I × Fin 2 → ℝ) (z : Hilbert (Occupation I)) (i : Occupation I),
    HasSum (fun j => oscillatorWeylKernel ξ i j * z j) (apply ξ z i)
  conjugate : ∀ (ξ : I × Fin 2 → ℝ) (i j : Occupation I),
    star (oscillatorWeylKernel (-ξ) i j) = oscillatorWeylKernel ξ j i
  inverse : ∀ (ξ : I × Fin 2 → ℝ) (z : Hilbert (Occupation I)), apply ξ (apply (-ξ) z) = z

open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)

private noncomputable def oscillatorAmp {I : Type} (ξ : I × Fin 2 → ℝ) (i : I) : ℂ :=
  (-(ξ (i,1) : ℂ) + Complex.I * (ξ (i,0) : ℂ)) / (Real.sqrt 2 : ℂ)

/-- Displacement matrix multiplication and the vacuum identity supply the
Weyl action used for the characteristic pairing of arbitrary kernels. -/
theorem nonempty_weyl_kernel_action {I : Type} [Fintype I]
    (hStar : ∀ z u v, displacementMatrix (-z) u v = star (displacementMatrix z v u))
    (hZero : ∀ u v, displacementMatrix 0 u v = if u = v then 1 else 0)
    (hMul : ∀ (a b : I → ℂ) (u v : Occupation I),
      HasSum (fun w => productDisplacement a u w * productDisplacement b w v)
        (∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2) *
          displacementMatrix (a j + b j) (u j) (v j))) :
    Nonempty (WeylKernelAction I) := by
  classical
  obtain ⟨W,hW,hW0,hWW⟩ := product_displacement_weyl_action_core hStar hZero hMul
  have hneg (ξ : I × Fin 2 → ℝ) : oscillatorAmp (-ξ) = - oscillatorAmp ξ := by
    ext i
    simp only [oscillatorAmp, Pi.neg_apply, Complex.ofReal_neg, neg_neg]
    ring
  refine ⟨⟨fun ξ => W (oscillatorAmp ξ),fun ξ => hW (oscillatorAmp ξ),?_,?_⟩⟩
  · intro ξ i j
    change star (productDisplacement (oscillatorAmp (-ξ)) i j) = productDisplacement (oscillatorAmp ξ) j i
    rw [hneg]
    unfold productDisplacement
    simp only [star_prod,Pi.neg_apply,hStar,star_star]
  · intro ξ z
    rw [hneg,hWW (oscillatorAmp ξ) (-oscillatorAmp ξ) z,add_neg_cancel,hW0]
    have hp : displacementPhase (oscillatorAmp ξ) (-oscillatorAmp ξ) = 1 := by
      unfold displacementPhase
      apply Finset.prod_eq_one
      intro j _
      rw [Pi.neg_apply,star_neg]
      convert Complex.exp_zero using 2
      ring
    simp [hp]

theorem oscillator_pairing_eq {I : Type} [Fintype I] (W : WeylKernelAction I)
    (ξ : I × Fin 2 → ℝ) {X : OscillatorKernel I} (hX : IsTraceClass X) :
    oscillatorCharacteristic X ξ = matrixPairing (oscillatorWeylKernel ξ) X :=
  matrixPairing_reverse _ _ (W.apply ξ) (W.apply (-ξ)) (W.row ξ) (W.row (-ξ))
    (W.conjugate ξ) (W.inverse ξ) hX

def disjointPhase {I A : Type} (ξ : I × Fin 2 → ℝ) (η : A × Fin 2 → ℝ) :
    (I ⊕ A) × Fin 2 → ℝ :=
  fun p => Sum.elim (fun i => ξ (i,p.2)) (fun a => η (a,p.2)) p.1

theorem oscillator_pairing_disjoint {I A : Type} [Fintype I] [Fintype A]
    (ξ : I × Fin 2 → ℝ) (η : A × Fin 2 → ℝ) (X : Matrix (Occupation I × Occupation A) (Occupation I × Occupation A) ℂ) :
    matrixPairing (productCoeff (oscillatorWeylKernel ξ) (oscillatorWeylKernel η)) X =
    matrixPairing (oscillatorWeylKernel (disjointPhase ξ η))
      (X.submatrix (Equiv.sumArrowEquivProdArrow I A ℕ) (Equiv.sumArrowEquivProdArrow I A ℕ)) := by
  let e : Occupation (I ⊕ A) ≃ Occupation I × Occupation A := Equiv.sumArrowEquivProdArrow I A ℕ
  have h (u v : Occupation (I ⊕ A)) : oscillatorWeylKernel (disjointPhase ξ η) u v =
      productCoeff (oscillatorWeylKernel ξ) (oscillatorWeylKernel η) (e u) (e v) := by
    unfold oscillatorWeylKernel
    rw [Fintype.prod_sum_type]
    rfl
  unfold matrixPairing
  simp_rw [h, Matrix.submatrix_apply]
  let Q := productCoeff (oscillatorWeylKernel ξ) (oscillatorWeylKernel η)
  change (∑' p, ∑' q, Q p q * X q p) =
    ∑' u : Occupation (I ⊕ A), ∑' v : Occupation (I ⊕ A), Q (e u) (e v) * X (e v) (e u)
  calc
    _ = ∑' u : Occupation (I ⊕ A), ∑' q, Q (e u) q * X q (e u) :=
      (e.tsum_eq (fun p => ∑' q, Q p q * X q p)).symm
    _ = _ := tsum_congr (fun u => (e.tsum_eq (fun q => Q (e u) q * X q (e u))).symm)


/-- The Weyl characteristic law of a Gaussian channel extends to arbitrary joint
Fock densities with a reference on which the channel acts trivially. -/
theorem gaussian_characteristic_with_reference {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    (WI : WeylKernelAction I) (WJ : WeylKernelAction J) (WA : WeylKernelAction A)
    (WIA : WeylKernelAction (I ⊕ A)) (WJA : WeylKernelAction (J ⊕ A))
    (L : Matrix (J × Fin 2) (I × Fin 2) ℝ) (B : Matrix (J × Fin 2) (J × Fin 2) ℝ)
    (d : J × Fin 2 → ℝ) (T : OscillatorKernel I → OscillatorKernel J)
    (hT : IsGaussianChannel L B d T) (ρ : State (Occupation I × Occupation A))
    (ξ : J × Fin 2 → ℝ) (η : A × Fin 2 → ℝ) :
    let eI := Equiv.sumArrowEquivProdArrow I A ℕ
    let eJ := Equiv.sumArrowEquivProdArrow J A ℕ
    oscillatorCharacteristic ((tensorApply T ρ.coefficients).submatrix eJ eJ) (disjointPhase ξ η) =
      oscillatorCharacteristic (ρ.coefficients.submatrix eI eI) (disjointPhase (L.transpose *ᵥ ξ) η) *
      Complex.exp (-(1 / 4 : ℂ) * ((ξ ⬝ᵥ B.mulVec ξ : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξ : ℝ) : ℂ)) := by
  dsimp only
  let eI := Equiv.sumArrowEquivProdArrow I A ℕ
  let eJ := Equiv.sumArrowEquivProdArrow J A ℕ
  let υ := L.transpose *ᵥ ξ
  let c := Complex.exp (-(1 / 4 : ℂ) * ((ξ ⬝ᵥ B.mulVec ξ : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξ : ℝ) : ℂ))
  let X := ρ.coefficients
  let Y := tensorApply T X
  have hY := traceClassChannel_map_density_countable_ancilla T hT.1 ρ
  have hX' : IsTraceClass (X.submatrix eI eI) := traceClass_corner ρ.density.1 _ _ eI.injective eI.injective
  have hY' : IsTraceClass (Y.submatrix eJ eJ) := traceClass_corner hY.1 _ _ eJ.injective eJ.injective
  change oscillatorCharacteristic (Y.submatrix eJ eJ) (disjointPhase ξ η) =
    oscillatorCharacteristic (X.submatrix eI eI) (disjointPhase υ η) * c
  rw [oscillator_pairing_eq WJA _ hY', oscillator_pairing_eq WIA _ hX',
    ← oscillator_pairing_disjoint ξ η Y, ← oscillator_pairing_disjoint υ η X,mul_comm _ c]
  obtain ⟨U,hU⟩ := product_kernel_isometry _ _ (WI.apply υ) (WA.apply η) (WI.row υ) (WA.row η)
  obtain ⟨V,hV⟩ := product_kernel_isometry _ _ (WJ.apply ξ) (WA.apply η) (WJ.row ξ) (WA.row η)
  refine matrixPairing_amplified_channel T hT.1 _ _ _ _ _ _ U V
    (WI.row υ) (WJ.row ξ) (WA.row η) hU hV c (fun Z hZ => ?_) ρ
  rw [← oscillator_pairing_eq WJ _ (hT.1.1 Z hZ), ← oscillator_pairing_eq WI _ hZ, hT.2 Z hZ ξ, mul_comm]

end GaussRepeaterNoGo.BranchVerification

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33
  (IsTraceClass IsDensity State tensorApply productCoeff)

namespace GaussRepeaterNoGo.BranchVerification

theorem ae_tensorApply_instr_add {Ω I J A : Type} [MeasureSpace Ω] [Countable A]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    {X Y : Matrix (I × A) (I × A) ℂ} (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    ∀ᵐ x, tensorApply (T x) (X + Y) = tensorApply (T x) X + tensorApply (T x) Y := by
  let e (a : A) (i : I) := (i,a)
  have he (a : A) : Function.Injective (e a) := fun _ _ h => congrArg Prod.fst h
  have h (a b : A) :=
    hT.map_add (X.submatrix (e a) (e b)) (Y.submatrix (e a) (e b))
      (traceClass_corner hX _ _ (he a) (he b)) (traceClass_corner hY _ _ (he a) (he b))
  filter_upwards [ae_all_iff.mpr (fun a => ae_all_iff.mpr (h a))] with x hx
  ext ⟨i,a⟩ ⟨j,b⟩
  exact congrFun (congrFun (hx a b) i) j

theorem ae_tensorApply_instr_smul {Ω I J A : Type} [MeasureSpace Ω] [Countable A]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    (c : ℂ) {X : Matrix (I × A) (I × A) ℂ} (hX : IsTraceClass X) :
    ∀ᵐ x, tensorApply (T x) (c • X) = c • tensorApply (T x) X := by
  let e (a : A) (i : I) := (i,a)
  have he (a : A) : Function.Injective (e a) := fun _ _ h => congrArg Prod.fst h
  have h (a b : A) := hT.map_smul c _ (traceClass_corner hX _ _ (he a) (he b))
  filter_upwards [ae_all_iff.mpr (fun a => ae_all_iff.mpr (h a))] with x hx
  ext ⟨i,a⟩ ⟨j,b⟩
  exact congrFun (congrFun (hx a b) i) j

private theorem ae_tensorApply_instr_sub {Ω I J A : Type} [MeasureSpace Ω] [Countable A]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    {X Y : Matrix (I × A) (I × A) ℂ} (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    ∀ᵐ x, tensorApply (T x) (X - Y) = tensorApply (T x) X - tensorApply (T x) Y := by
  filter_upwards [ae_tensorApply_instr_add hT hX (traceClass_scalar (-1) hY),
    ae_tensorApply_instr_smul hT (-1) hY] with x hh hys
  rw [sub_eq_add_neg,← neg_one_smul ℂ Y,hh,hys]
  simp [sub_eq_add_neg]

theorem ae_tensorApply_instr_zero {Ω I J A : Type} [MeasureSpace Ω]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T) :
    ∀ᵐ x, tensorApply (T x) (0 : Matrix (I × A) (I × A) ℂ) = 0 := by
  filter_upwards [hT.map_smul 0 (0 : Matrix I I ℂ) traceClass_zero] with x hx
  have he : T x 0 = 0 := by simpa using hx
  ext i j
  exact congrFun (congrFun he i.1) j.1

private theorem amplified_entry_measurable {Ω I J A : Type} [MeasureSpace Ω]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    {X : Matrix (I × A) (I × A) ℂ} (hX : IsTraceClass X) (p q : J × A) :
    Measurable (fun x => tensorApply (T x) X p q) :=
  hT.measurable _ (traceClass_corner hX (fun i => (i,p.2)) (fun j => (j,q.2))
    (fun _ _ h => congrArg Prod.fst h) (fun _ _ h => congrArg Prod.fst h)) p.1 q.1

/-- An amplified instrument preserves the integrated trace of a positive
trace-class input, including inputs of arbitrary finite trace. -/
theorem amplified_instrument_positive_trace {Ω I J A : Type} [MeasureSpace Ω] [Countable J] [Countable A]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    {X : Matrix (I × A) (I × A) ℂ} (hX : IsTraceClass X) (hp : IsPosOp X) :
    (∀ᵐ x, IsTraceClass (tensorApply (T x) X) ∧ IsPosOp (tensorApply (T x) X)) ∧
      Integrable (fun x => realTrace (tensorApply (T x) X)) ∧
      (∫ x, realTrace (tensorApply (T x) X)) = realTrace X := by
  let Φ (x : Ω) := tensorApply (T x) (A := A)
  let p := realTrace X
  rcases (realTrace_nonneg hp).eq_or_lt with hz | hpos
  · have hzero := zero_of_positive_trace_zero hX hp hz.symm
    have ht : (fun x => realTrace (Φ x X)) =ᵐ[volume] (fun _ : Ω => 0) := by
      filter_upwards [ae_tensorApply_instr_zero (A := A) hT] with x hx
      change Φ x 0 = 0 at hx
      simp [hzero,hx,realTrace]
    refine ⟨?_,(integrable_zero Ω ℝ volume).congr ht.symm,?_⟩
    · filter_upwards [ae_tensorApply_instr_zero (A := A) hT] with x hx
      change IsTraceClass (Φ x X) ∧ IsPosOp (Φ x X)
      change Φ x 0 = 0 at hx
      rw [hzero,hx]
      exact ⟨traceClass_zero,posSemidef_finite_quad PosSemidef.zero⟩
    · change (∫ x, realTrace (Φ x X)) = realTrace X
      rw [integral_congr_ae ht,integral_zero,← hz]
  · let Z := ((p⁻¹ : ℝ) : ℂ) • X
    have hZ := traceClass_scalar ((p⁻¹ : ℝ) : ℂ) hX
    have hZd : IsDensity Z := ⟨hZ,posOp_real_smul _ (inv_nonneg.mpr hpos.le) hp,sum_reDiag hZ,by
      change realTrace Z = 1
      rw [realTrace_real_smul,inv_mul_cancel₀ hpos.ne']⟩
    have hrep : (p : ℂ) • Z = X := by
      dsimp [Z]; rw [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]
    have hsc : ∀ᵐ x, Φ x X = (p : ℂ) • Φ x Z := by
      filter_upwards [ae_tensorApply_instr_smul hT (p : ℂ) hZ] with x hx
      change Φ x ((p : ℂ) • Z) = _ at hx
      rwa [hrep] at hx
    obtain ⟨hY,hTz⟩ := instrument_on_density_countable_ancilla hT (⟨Z,hZd⟩ : State (I × A))
    have hY' : ∀ᵐ x, IsTraceClass (Φ x Z) ∧ IsPosOp (Φ x Z) := hY
    have hzmeas : Measurable (fun x => realTrace (Φ x Z)) :=
      Measurable.tsum fun k => Complex.continuous_re.measurable.comp (amplified_entry_measurable hT hZ k k)
    have hzp : 0 ≤ᵐ[volume] fun x => realTrace (Φ x Z) :=
      hY'.mono fun x hx => realTrace_nonneg hx.2
    have hzi : Integrable (fun x => realTrace (Φ x Z)) := by
      refine ⟨hzmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hzp).mpr ?_⟩
      change (∫⁻ x, ENNReal.ofReal (realTrace (Φ x Z))) = 1 at hTz
      rw [hTz]
      exact ENNReal.one_lt_top
    have hzt : (∫ x, realTrace (Φ x Z)) = 1 :=
      ENNReal.ofReal_eq_one.mp ((ofReal_integral_eq_lintegral_ofReal hzi hzp).trans hTz)
    have ht : (fun x => realTrace (Φ x X)) =ᵐ[volume] (fun x => p * realTrace (Φ x Z)) := by
      filter_upwards [hsc] with x hx
      rw [hx,realTrace_real_smul]
    refine ⟨?_,(hzi.const_mul p).congr ht.symm,?_⟩
    · filter_upwards [hsc,hY'] with x hx hy
      change IsTraceClass (Φ x X) ∧ IsPosOp (Φ x X)
      rw [hx]
      exact ⟨traceClass_scalar _ hy.1,posOp_real_smul _ hpos.le hy.2⟩
    · change (∫ x, realTrace (Φ x X)) = p
      rw [integral_congr_ae ht,integral_const_mul,hzt,mul_one]

/-- A bounded output test of a positive amplified instrument input is
integrable, with the original input trace as an integral-norm bound. -/
theorem amplified_instrument_test_bound {Ω I J A : Type} [MeasureSpace Ω] [Countable J] [Countable A]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    (F : Matrix (J × A) (J × A) ℂ) (V : Hilbert (J × A) →ₗᵢ[ℂ] Hilbert (J × A))
    (hV : ∀ (z : Hilbert (J × A)) (i : J × A), HasSum (fun j => F i j * z j) (V z i))
    (ω : Ω → ℂ) (hm : Measurable ω) (hw : ∀ᵐ x, ‖ω x‖ ≤ 1)
    {X : Matrix (I × A) (I × A) ℂ} (hX : IsTraceClass X) (hp : IsPosOp X) :
    Integrable (fun x => ω x * matrixPairing F (tensorApply (T x) X)) ∧
      ‖∫ x, ω x * matrixPairing F (tensorApply (T x) X)‖ ≤ realTrace X := by
  obtain ⟨hTC,hInt,hMean⟩ := amplified_instrument_positive_trace hT hX hp
  have hmeas : Measurable (fun x => matrixPairing F (tensorApply (T x) X)) :=
    Measurable.tsum fun i => Measurable.tsum fun j => measurable_const.mul (amplified_entry_measurable hT hX j i)
  have hle : ∀ᵐ x, ‖ω x * matrixPairing F (tensorApply (T x) X)‖ ≤ realTrace (tensorApply (T x) X) := by
    filter_upwards [hTC,hw] with x hx hω
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hω (norm_nonneg _)).trans
      (by simpa only [one_mul] using matrixPairing_positive_norm_le F V hV hx.1 hx.2)
  exact ⟨hInt.mono' (hm.mul hmeas).aestronglyMeasurable hle,
    (norm_integral_le_of_norm_le hInt hle).trans_eq hMean⟩

/-- An identity for the weighted instrument characteristic tests on finite
corners extends to all joint input densities by positive trace approximation. -/
theorem instrument_test_identity_of_finite_corners {Ω I J A : Type}
    [MeasureSpace Ω] [Countable I] [Countable J] [Countable A] [DecidableEq (I × A)]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    (E : Matrix (I × A) (I × A) ℂ) (U : Hilbert (I × A) →ₗᵢ[ℂ] Hilbert (I × A))
    (hU : ∀ (z : Hilbert (I × A)) (i : I × A), HasSum (fun j => E i j * z j) (U z i))
    (F : Matrix (J × A) (J × A) ℂ) (V : Hilbert (J × A) →ₗᵢ[ℂ] Hilbert (J × A))
    (hV : ∀ (z : Hilbert (J × A)) (i : J × A), HasSum (fun j => F i j * z j) (V z i))
    (ω : Ω → ℂ) (hm : Measurable ω) (hw : ∀ᵐ x, ‖ω x‖ ≤ 1) (c : ℂ)
    (ρ : State (I × A))
    (hFinite : ∀ s : Finset (I × A),
      (∫ x, ω x * matrixPairing F (tensorApply (T x) (finiteFockCorner s ρ.coefficients))) =
        c * matrixPairing E (finiteFockCorner s ρ.coefficients)) :
    Integrable (fun x => ω x * matrixPairing F (tensorApply (T x) ρ.coefficients)) ∧
      (∫ x, ω x * matrixPairing F (tensorApply (T x) ρ.coefficients)) = c * matrixPairing E ρ.coefficients := by
  let X := ρ.coefficients
  let ψ (M : Matrix (I × A) (I × A) ℂ) (x : Ω) := ω x * matrixPairing F (tensorApply (T x) M)
  let φ := matrixPairing E
  have hX := ρ.density
  change Integrable (ψ X) ∧ (∫ x, ψ X x) = c * φ X
  refine ⟨(amplified_instrument_test_bound hT F V hV ω hm hw hX.1 hX.2.1).1,?_⟩
  by_contra hn
  let r := ‖(∫ x, ψ X x) - c * φ X‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let ε := r / (‖c‖ + 1)
  have hε : 0 < ε := div_pos hr (by positivity)
  obtain ⟨s,P,Q,hP,hQ,hPp,hQp,he,ht⟩ := density_finite_corner_positive_error hX ε hε
  let B := finiteFockCorner s X
  have hB := traceClass_finiteFockCorner s hX.1
  have hBp := positive_finiteFockCorner s hX.2.1
  have hDiff : IsTraceClass (P-Q) := traceClass_add hP (by simpa using traceClass_scalar (-1) hQ)
  obtain ⟨hTB,_,_⟩ := amplified_instrument_positive_trace hT hB hBp
  obtain ⟨hTP,_,_⟩ := amplified_instrument_positive_trace hT hP hPp
  obtain ⟨hTQ,_,_⟩ := amplified_instrument_positive_trace hT hQ hQp
  have hΨ : ψ X =ᵐ[volume] fun x => ψ B x + (ψ P x - ψ Q x) := by
    filter_upwards [ae_tensorApply_instr_add hT hB hDiff, ae_tensorApply_instr_sub hT hP hQ,
      hTB,hTP,hTQ] with x hAdd hSub hB' hP' hQ'
    have hdiff' : IsTraceClass (tensorApply (T x) P - tensorApply (T x) Q) :=
      traceClass_add hP'.1 (by simpa using traceClass_scalar (-1) hQ'.1)
    have hX' : tensorApply (T x) X = tensorApply (T x) B +
        (tensorApply (T x) P - tensorApply (T x) Q) := by
      exact (congrArg (tensorApply (T x)) he).trans (hAdd.trans (congrArg (tensorApply (T x) B + ·) hSub))
    have hBtc : IsTraceClass (tensorApply (T x) B) := hB'.1
    change ω x * matrixPairing F (tensorApply (T x) X) =
      ω x * matrixPairing F (tensorApply (T x) B) +
        (ω x * matrixPairing F (tensorApply (T x) P) - ω x * matrixPairing F (tensorApply (T x) Q))
    rw [hX',matrixPairing_add _ V hV hBtc hdiff',matrixPairing_sub _ V hV hP'.1 hQ'.1,mul_add,mul_sub]
  have hφ : φ X = φ B + (φ P - φ Q) := by
    exact (congrArg φ he).trans ((matrixPairing_add _ U hU hB hDiff).trans
      (congrArg (φ B + ·) (matrixPairing_sub _ U hU hP hQ)))
  obtain ⟨hIB,_⟩ := amplified_instrument_test_bound hT F V hV ω hm hw hB hBp
  obtain ⟨hIP,hNP⟩ := amplified_instrument_test_bound hT F V hV ω hm hw hP hPp
  obtain ⟨hIQ,hNQ⟩ := amplified_instrument_test_bound hT F V hV ω hm hw hQ hQp
  have hInt : (∫ x, ψ X x) = c * φ B + ((∫ x, ψ P x) - ∫ x, ψ Q x) := by
    have hiB : Integrable (ψ B) := hIB
    have hiP : Integrable (ψ P) := hIP
    have hiQ : Integrable (ψ Q) := hIQ
    calc
      _ = ∫ x, ψ B x + (ψ P - ψ Q) x := integral_congr_ae hΨ
      _ = (∫ x, ψ B x) + (∫ x, (ψ P - ψ Q) x) := integral_add hiB (hiP.sub hiQ)
      _ = _ := congrArg₂ (· + ·) (hFinite s) (integral_sub hiP hiQ)
  have heq : (∫ x, ψ X x) - c * φ X =
      ((∫ x, ψ P x) - ∫ x, ψ Q x) - c * (φ P - φ Q) := by
    rw [hInt,hφ]
    ring
  have hφb : ‖φ P - φ Q‖ ≤ realTrace P + realTrace Q :=
    (norm_sub_le _ _).trans (add_le_add (matrixPairing_positive_norm_le _ U hU hP hPp)
      (matrixPairing_positive_norm_le _ U hU hQ hQp))
  have hψb : ‖(∫ x, ψ P x) - ∫ x, ψ Q x‖ ≤ realTrace P + realTrace Q :=
    (norm_sub_le _ _).trans (add_le_add hNP hNQ)
  have hb : r ≤ (‖c‖ + 1) * (realTrace P + realTrace Q) := calc
    _ = ‖((∫ x, ψ P x) - ∫ x, ψ Q x) - c * (φ P - φ Q)‖ := congrArg norm heq
    _ ≤ ‖(∫ x, ψ P x) - ∫ x, ψ Q x‖ + ‖c‖ * ‖φ P - φ Q‖ := by simpa only [norm_mul] using norm_sub_le ((∫ x, ψ P x) - ∫ x, ψ Q x) (c * (φ P - φ Q))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hφb (norm_nonneg c)]
  have hlt := (lt_div_iff₀ (show 0 < ‖c‖ + 1 by positivity)).mp ht
  rw [mul_comm] at hlt
  exact (not_lt_of_ge hb) hlt


end GaussRepeaterNoGo.BranchVerification

open MeasureTheory Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass tensorApply productCoeff)

namespace GaussRepeaterNoGo.BranchVerification

private theorem ae_tensorApply_instr_sum {Ω I J A B : Type} [MeasureSpace Ω] [Countable A]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    (s : Finset B) (X : B → Matrix (I × A) (I × A) ℂ)
    (hX : ∀ i ∈ s, IsTraceClass (X i)) :
    ∀ᵐ x, tensorApply (T x) (∑ i ∈ s, X i) = ∑ i ∈ s, tensorApply (T x) (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using ae_tensorApply_instr_zero (A := A) hT
  | @insert i s hi ih =>
    have hr (j : B) (hj : j ∈ s) := hX j (Finset.mem_insert_of_mem hj)
    filter_upwards [ae_tensorApply_instr_add hT (hX i (Finset.mem_insert_self _ _)) (traceClass_sum _ _ hr),
      ih hr] with x hx hy
    rw [Finset.sum_insert hi,Finset.sum_insert hi,hx,hy]

private theorem ae_tensorApply_instr_product {Ω I J A : Type} [MeasureSpace Ω] [Countable A]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    {X : Matrix I I ℂ} (hX : IsTraceClass X) (Y : Matrix A A ℂ) :
    ∀ᵐ x, tensorApply (T x) (productCoeff X Y) = productCoeff (T x X) Y := by
  have hs (a b : A) := hT.map_smul (Y a b) X hX
  filter_upwards [ae_all_iff.mpr (fun a => ae_all_iff.mpr (hs a))] with x hx
  ext ⟨i,a⟩ ⟨j,b⟩
  have he : (fun u v => X u v * Y a b : Matrix I I ℂ) = Y a b • X := by
    ext u v
    change X u v * Y a b = Y a b * X u v
    exact mul_comm _ _
  change T x (fun u v => X u v * Y a b) i j = T x X i j * Y a b
  rw [he,hx a b]
  exact mul_comm _ _

/-- Adding a spectator to a weighted characteristic identity for an instrument
preserves the identity on kernels with finite spectator support. -/
theorem instrument_finite_product_test {Ω I J A : Type} [MeasureSpace Ω] [Countable A]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    (E : Matrix I I ℂ) (F : Matrix J J ℂ) (G : Matrix A A ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I) (V : Hilbert J →ₗᵢ[ℂ] Hilbert J)
    (W : Hilbert A →ₗᵢ[ℂ] Hilbert A)
    (UW : Hilbert (I × A) →ₗᵢ[ℂ] Hilbert (I × A))
    (VW : Hilbert (J × A) →ₗᵢ[ℂ] Hilbert (J × A))
    (hU : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (U z i))
    (hV : ∀ (z : Hilbert J) (i : J), HasSum (fun j => F i j * z j) (V z i))
    (hW : ∀ (z : Hilbert A) (i : A), HasSum (fun j => G i j * z j) (W z i))
    (hUW : ∀ (z : Hilbert (I × A)) (i : I × A), HasSum (fun j => productCoeff E G i j * z j) (UW z i))
    (hVW : ∀ (z : Hilbert (J × A)) (i : J × A), HasSum (fun j => productCoeff F G i j * z j) (VW z i))
    (ω : Ω → ℂ) (c : ℂ)
    (h : ∀ Z, IsTraceClass Z → Integrable (fun x => ω x * matrixPairing F (T x Z)) ∧
      (∫ x, ω x * matrixPairing F (T x Z)) = c * matrixPairing E Z)
    {X : Matrix (I × A) (I × A) ℂ} (hX : IsTraceClass X) (s : Finset A)
    (hXsupport : ∀ i j : I × A, i.2 ∉ s ∨ j.2 ∉ s → X i j = 0) :
    Integrable (fun x => ω x * matrixPairing (productCoeff F G) (tensorApply (T x) X)) ∧
      (∫ x, ω x * matrixPairing (productCoeff F G) (tensorApply (T x) X)) =
        c * matrixPairing (productCoeff E G) X := by
  classical
  let B (a b : A) := X.submatrix (fun u => (u,a)) (fun v => (v,b))
  let M (a b : A) := productCoeff (B a b) (Matrix.single a b 1)
  let N (x : Ω) (a b : A) := productCoeff (T x (B a b)) (Matrix.single a b 1)
  let m (a b : A) := matrixPairing G (Matrix.single a b 1)
  let f (a b : A) (x : Ω) := (ω x * matrixPairing F (T x (B a b))) * m a b
  have hB (a b : A) : IsTraceClass (B a b) :=
    traceClass_corner hX _ _ (fun _ _ h => congrArg Prod.fst h) (fun _ _ h => congrArg Prod.fst h)
  have hM (a b : A) : IsTraceClass (M a b) := traceClass_tensor (hB a b) (traceClass_single a b 1)
  have hN (a b : A) : ∀ᵐ x, IsTraceClass (T x (B a b)) := hT.traceClass _ (hB a b)
  have hEq : X = ∑ a ∈ s, ∑ b ∈ s, M a b := by
    ext ⟨i,p⟩ ⟨j,q⟩
    simp only [Matrix.sum_apply,M,productCoeff,Matrix.single_apply]
    have he (a : A) : (∑ b ∈ s, B a b i j * (if a = p ∧ b = q then (1 : ℂ) else 0)) =
        if a = p ∧ q ∈ s then B a q i j else 0 := by
      by_cases hq : q ∈ s <;> by_cases ha : a = p <;> simp [hq,ha,Finset.sum_ite_eq']
    simp_rw [he]
    by_cases hp : p ∈ s <;> by_cases hq : q ∈ s
    · simp [hp,hq,Finset.sum_ite_eq',B]
    · simp [hq,hXsupport (i,p) (j,q) (Or.inr hq)]
    · simp [hp,hq,Finset.sum_ite_eq',hXsupport (i,p) (j,q) (Or.inl hp)]
    · simp [hq,hXsupport (i,p) (j,q) (Or.inl hp)]
  have hY : ∀ᵐ x, tensorApply (T x) X = ∑ a ∈ s, ∑ b ∈ s, N x a b := by
    have hrows (a : A) := ae_tensorApply_instr_sum hT s (M a) (fun b _ => hM a b)
    have hcols (a b : A) := ae_tensorApply_instr_product hT (hB a b) (Matrix.single a b 1)
    filter_upwards [ae_tensorApply_instr_sum hT s (fun a => ∑ b ∈ s, M a b)
        (fun a _ => traceClass_sum _ _ (fun b _ => hM a b)),
      ae_all_iff.mpr hrows, ae_all_iff.mpr fun a => ae_all_iff.mpr (hcols a)] with x hx hr hc
    rw [hEq,hx]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hr a]
    exact Finset.sum_congr rfl fun b _ => hc a b
  have hCoeff : (fun x => ω x * matrixPairing (productCoeff F G) (tensorApply (T x) X)) =ᵐ[volume]
      fun x => ∑ a ∈ s, ∑ b ∈ s, f a b x := by
    filter_upwards [hY,ae_all_iff.mpr fun a => ae_all_iff.mpr (hN a)] with x hx hy
    rw [hx, matrixPairing_finset_sum _ VW hVW _ _ (fun a _ => traceClass_sum _ _
      (fun b _ => traceClass_tensor (hy a b) (traceClass_single _ _ _))),Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [matrixPairing_finset_sum _ VW hVW _ _ (fun b _ => traceClass_tensor (hy a b) (traceClass_single _ _ _)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    change ω x * matrixPairing (productCoeff F G)
      (productCoeff (T x (B a b)) (Matrix.single a b 1)) = _
    rw [matrixPairing_product _ _ V W hV hW (hy a b) (traceClass_single a b 1)]
    exact (mul_assoc _ _ _).symm
  have hi (a b : A) : Integrable (f a b) := (h _ (hB a b)).1.mul_const _
  have hi' (a : A) : Integrable (fun x => ∑ b ∈ s, f a b x) := integrable_finsetSum _ fun b _ => hi a b
  refine ⟨(integrable_finsetSum _ (fun a _ => hi' a)).congr hCoeff.symm,?_⟩
  rw [integral_congr_ae hCoeff,integral_finsetSum _ (fun a _ => hi' a)]
  conv_rhs =>
    rw [hEq, matrixPairing_finset_sum _ UW hUW _ _ (fun a _ => traceClass_sum _ _ (fun b _ => hM a b))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => hi a b),matrixPairing_finset_sum _ UW hUW _ _ (fun b _ => hM a b),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (∫ x, (ω x * matrixPairing F (T x (B a b))) * m a b) =
    c * matrixPairing (productCoeff E G) (productCoeff (B a b) (Matrix.single a b 1))
  rw [integral_mul_const,(h _ (hB a b)).2,
    matrixPairing_product _ _ U W hU hW (hB a b) (traceClass_single a b 1)]
  exact mul_assoc _ _ _

theorem instrument_product_test {Ω I J A : Type} [MeasureSpace Ω] [Countable I] [Countable J] [Countable A]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    (E : Matrix I I ℂ) (F : Matrix J J ℂ) (G : Matrix A A ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I) (V : Hilbert J →ₗᵢ[ℂ] Hilbert J)
    (W : Hilbert A →ₗᵢ[ℂ] Hilbert A)
    (UW : Hilbert (I × A) →ₗᵢ[ℂ] Hilbert (I × A))
    (VW : Hilbert (J × A) →ₗᵢ[ℂ] Hilbert (J × A))
    (hU : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (U z i))
    (hV : ∀ (z : Hilbert J) (i : J), HasSum (fun j => F i j * z j) (V z i))
    (hW : ∀ (z : Hilbert A) (i : A), HasSum (fun j => G i j * z j) (W z i))
    (hUW : ∀ (z : Hilbert (I × A)) (i : I × A), HasSum (fun j => productCoeff E G i j * z j) (UW z i))
    (hVW : ∀ (z : Hilbert (J × A)) (i : J × A), HasSum (fun j => productCoeff F G i j * z j) (VW z i))
    (ω : Ω → ℂ) (hm : Measurable ω) (hw : ∀ᵐ x, ‖ω x‖ ≤ 1) (c : ℂ)
    (h : ∀ Z, IsTraceClass Z → Integrable (fun x => ω x * matrixPairing F (T x Z)) ∧
      (∫ x, ω x * matrixPairing F (T x Z)) = c * matrixPairing E Z)
    (ρ : QAlgorithms.Papers.Independent.Dependency50.P33.State (I × A)) :
    Integrable (fun x => ω x * matrixPairing (productCoeff F G) (tensorApply (T x) ρ.coefficients)) ∧
      (∫ x, ω x * matrixPairing (productCoeff F G) (tensorApply (T x) ρ.coefficients)) =
        c * matrixPairing (productCoeff E G) ρ.coefficients := by
  classical
  apply instrument_test_identity_of_finite_corners hT _ UW hUW _ VW hVW ω hm hw c ρ
  intro s
  refine (instrument_finite_product_test hT E F G U V W UW VW hU hV hW hUW hVW ω c h
    (traceClass_finiteFockCorner s ρ.density.1) (s.image Prod.snd) ?_).2
  intro i j hs
  rw [finiteFockCorner_apply,if_neg]
  exact fun ⟨hi,hj⟩ => hs.elim (fun H => H (Finset.mem_image_of_mem Prod.snd hi))
    (fun H => H (Finset.mem_image_of_mem Prod.snd hj))


end GaussRepeaterNoGo.BranchVerification

open MeasureTheory
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsTraceClass tensorApply productCoeff)
open QAlgorithms.Papers.Independent.Support50.P14
  (OscillatorKernel oscillatorCharacteristic oscillatorWeylKernel)

namespace GaussRepeaterNoGo.BranchVerification

/-- The homodyne Fourier-characteristic identity remains valid on a joint
trace-class probe with a spectator Fock system. -/
theorem homodyne_characteristic_with_reference {I A : Type} [Fintype I] [Fintype A] [DecidableEq I]
    (WI : WeylKernelAction I) (WA : WeylKernelAction A) (WIA : WeylKernelAction (I ⊕ A))
    (j : I) (H : (Fin 1 → ℝ) → OscillatorKernel I → OscillatorKernel I)
    (hH : IsHomodyneReset j H) (ρ : State (Occupation I × Occupation A))
    (ξ : I × Fin 2 → ℝ) (η : A × Fin 2 → ℝ) (u : ℝ) :
    let e := Equiv.sumArrowEquivProdArrow I A ℕ
    let ξout := disjointPhase ξ η
    let ξin := disjointPhase (setModeX j u ξ) η
    let ω (x : Fin 1 → ℝ) := Complex.exp (Complex.I * ((u * x 0 : ℝ) : ℂ))
    let c := Complex.exp (-(1 / 4 : ℂ) * (((ξ (j,0))^2 + (ξ (j,1))^2 : ℝ) : ℂ))
    Integrable (fun x => ω x *
      oscillatorCharacteristic ((tensorApply (H x) ρ.coefficients).submatrix e e) ξout) ∧
      (∫ x, ω x * oscillatorCharacteristic ((tensorApply (H x) ρ.coefficients).submatrix e e) ξout) =
        oscillatorCharacteristic (ρ.coefficients.submatrix e e) ξin * c := by
  classical
  dsimp only
  let e := Equiv.sumArrowEquivProdArrow I A ℕ
  let ζ := setModeX j u ξ
  let F := oscillatorWeylKernel ξ
  let E := oscillatorWeylKernel ζ
  let G := oscillatorWeylKernel η
  let ω (x : Fin 1 → ℝ) := Complex.exp (Complex.I * ((u * x 0 : ℝ) : ℂ))
  let c := Complex.exp (-(1 / 4 : ℂ) * (((ξ (j,0))^2 + (ξ (j,1))^2 : ℝ) : ℂ))
  let X := ρ.coefficients
  let Y (x : Fin 1 → ℝ) := tensorApply (H x) X
  have hω : Measurable ω := by unfold ω; fun_prop
  have hω₀ : ∀ᵐ x, ‖ω x‖ ≤ 1 := by simp [ω,Complex.norm_exp,Complex.mul_re]
  have hBase (Z : OscillatorKernel I) (hZ : IsTraceClass Z) :
      Integrable (fun x => ω x * matrixPairing F (H x Z)) ∧
        (∫ x, ω x * matrixPairing F (H x Z)) = c * matrixPairing E Z := by
    have hh := hH.2 Z hZ ξ u
    have he : (fun x => ω x * matrixPairing F (H x Z)) =ᵐ[volume]
        fun x => ω x * oscillatorCharacteristic (H x Z) ξ := by
      filter_upwards [hH.1.traceClass Z hZ] with x hx
      exact congrArg (ω x * ·) (oscillator_pairing_eq WI ξ hx).symm
    refine ⟨hh.1.congr he.symm,?_⟩
    rw [integral_congr_ae he]
    exact hh.2.trans (by rw [oscillator_pairing_eq WI ζ hZ,mul_comm])
  obtain ⟨U,hU⟩ := product_kernel_isometry E G (WI.apply ζ) (WA.apply η) (WI.row ζ) (WA.row η)
  obtain ⟨V,hV⟩ := product_kernel_isometry F G (WI.apply ξ) (WA.apply η) (WI.row ξ) (WA.row η)
  have hi := instrument_product_test hH.1 E F G _ _ _ U V
    (WI.row ζ) (WI.row ξ) (WA.row η) hU hV ω hω hω₀ c hBase ρ
  have hInput : IsTraceClass (X.submatrix e e) :=
    traceClass_corner ρ.density.1 _ _ e.injective e.injective
  have hOutput := (instrument_on_density_countable_ancilla hH.1 ρ).1
  have hY : (fun x => ω x * oscillatorCharacteristic ((Y x).submatrix e e) (disjointPhase ξ η)) =ᵐ[volume]
      fun x => ω x * matrixPairing (productCoeff F G) (Y x) := by
    filter_upwards [hOutput] with x hx
    have hYtr : IsTraceClass ((Y x).submatrix e e) := traceClass_corner hx.1 _ _ e.injective e.injective
    exact congrArg (ω x * ·) ((oscillator_pairing_eq WIA _ hYtr).trans
      (oscillator_pairing_disjoint ξ η (Y x)).symm)
  change Integrable (fun x => ω x * oscillatorCharacteristic ((Y x).submatrix e e) (disjointPhase ξ η)) ∧
    (∫ x, ω x * oscillatorCharacteristic ((Y x).submatrix e e) (disjointPhase ξ η)) =
      oscillatorCharacteristic (X.submatrix e e) (disjointPhase ζ η) * c
  refine ⟨hi.1.congr hY.symm,?_⟩
  rw [integral_congr_ae hY]
  exact hi.2.trans (by rw [oscillator_pairing_eq WIA _ hInput,← oscillator_pairing_disjoint ζ η X,mul_comm])

end GaussRepeaterNoGo.BranchVerification

open Matrix

namespace GaussRepeaterNoGo.BranchVerification

private abbrev Quad (I : Type) := I × Fin 2

/-- Only the two quadratures of the detected mode are removed from a probe. -/
def eraseHomodyne {I : Type} [DecidableEq I] (j : I) (ξ : Quad I → ℝ) : Quad I → ℝ :=
  fun a => if a.1 = j then 0 else ξ a

private theorem replace_mode_eq {I : Type} [DecidableEq I] (j : I) (u : ℝ) (ξ : Quad I → ℝ) :
    (fun a : Quad I => if a.1 = j then (if a.2 = 0 then u else 0) else ξ a) =
      eraseHomodyne j ξ + u • Pi.single (j,0) 1 := by
  funext ⟨a,k⟩
  by_cases ha : a = j
  · subst a
    fin_cases k <;> simp [eraseHomodyne]
  · simp [eraseHomodyne, ha, Prod.ext_iff]

private theorem dotProduct_col_row {S : Type} [Fintype S] (V : Matrix S S ℝ) (hV : V.transpose = V)
    (k : S) (ξ : S → ℝ) : ξ ⬝ᵥ V.col k = (V *ᵥ ξ) k := by
  simp only [dotProduct, Matrix.col, Matrix.mulVec]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hV,mul_comm]

private theorem homodyne_probe_quad {I : Type} [Fintype I] [DecidableEq I]
    (V : Matrix (Quad I) (Quad I) ℝ) (hV : V.transpose = V) (j : I) (u : ℝ) (ξ : Quad I → ℝ) :
    let ξu : Quad I → ℝ := fun a => if a.1 = j then (if a.2 = 0 then u else 0) else ξ a
    let w := eraseHomodyne j ξ
    ξu ⬝ᵥ (V *ᵥ ξu) = w ⬝ᵥ (V *ᵥ w) + 2 * u * (V *ᵥ w) (j,0) + u^2 * V (j,0) (j,0) := by
  dsimp only
  rw [replace_mode_eq]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one, add_dotProduct,
    dotProduct_add, dotProduct_smul, smul_dotProduct, single_dotProduct, smul_eq_mul]
  rw [dotProduct_col_row V hV]
  simp only [Matrix.col, hV]
  ring

private theorem homodyne_probe_mean {I : Type} [Fintype I] [DecidableEq I]
    (d : Quad I → ℝ) (j : I) (u : ℝ) (ξ : Quad I → ℝ) :
    let ξu : Quad I → ℝ := fun a => if a.1 = j then (if a.2 = 0 then u else 0) else ξ a
    d ⬝ᵥ ξu = d ⬝ᵥ eraseHomodyne j ξ + u * d (j,0) := by
  dsimp only
  rw [replace_mode_eq, dotProduct_add, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]

/-- The Gaussian characteristic exponent for the homodyne probe separates into a scalar Fourier Gaussian and the retained-mode terms. -/
theorem homodyne_joint_gaussian_exponent {I : Type} [Fintype I] [DecidableEq I]
    (V : Matrix (Quad I) (Quad I) ℝ) (hV : V.transpose = V) (d : Quad I → ℝ)
    (j : I) (u : ℝ) (ξ : Quad I → ℝ) :
    let ξu : Quad I → ℝ := fun a => if a.1 = j then (if a.2 = 0 then u else 0) else ξ a
    let w := eraseHomodyne j ξ
    (-(1/4 : ℂ) * ((ξu ⬝ᵥ (V *ᵥ ξu) : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξu : ℝ) : ℂ)) +
      -(1/4 : ℂ) * (((ξ (j,0))^2 + (ξ (j,1))^2 : ℝ) : ℂ) =
    -((V (j,0) (j,0) : ℂ) / 4) * u^2 + (-((V *ᵥ w) (j,0) : ℂ) / 2 + Complex.I * (d (j,0) : ℂ)) * u +
      (-(1/4 : ℂ) * (((w ⬝ᵥ (V *ᵥ w)) + (ξ (j,0))^2 + (ξ (j,1))^2 : ℝ) : ℂ) +
        Complex.I * ((d ⬝ᵥ w : ℝ) : ℂ)) := by
  dsimp only
  rw [homodyne_probe_quad V hV j u ξ, homodyne_probe_mean d j u ξ]
  push_cast
  ring

end GaussRepeaterNoGo.BranchVerification

open MeasureTheory
open scoped ENNReal

namespace GaussRepeaterNoGo.BranchVerification

private noncomputable def homPhase (t x : ℝ) : ℂ := Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)

private theorem phase_cont (t : ℝ) : Continuous (homPhase t) := by unfold homPhase; fun_prop

private theorem phase_norm (t x : ℝ) : ‖homPhase t x‖ = 1 := by
  simp [homPhase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem phase_integrable (t : ℝ) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (fun x => homPhase t x * f x) :=
  hf.bdd_mul (phase_cont t).aestronglyMeasurable (Filter.Eventually.of_forall (fun x => le_of_eq (phase_norm t x)))

private theorem positive_parts (x : ℝ) : max x 0 - max (-x) 0 = x := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · have hx' := (not_le.mp hx).le
    rw [max_eq_right hx', max_eq_left (neg_nonneg.mpr hx'), zero_sub, neg_neg]

/-- A real integrable signed density is determined by the characteristic function of its signed measure. -/
private theorem real_transform_zero {f : ℝ → ℝ} (hf : Integrable f)
    (hchar : ∀ t, (∫ x, homPhase t x * (f x : ℂ)) = 0) : f =ᵐ[volume] 0 := by
  let p (x : ℝ) := ENNReal.ofReal (f x)
  let q (x : ℝ) := ENNReal.ofReal (-f x)
  let μ := volume.withDensity p
  let ν := volume.withDensity q
  have hp : AEMeasurable p volume := hf.aemeasurable.ennreal_ofReal
  have hq : AEMeasurable q volume := hf.neg.aemeasurable.ennreal_ofReal
  letI : IsFiniteMeasure μ := ⟨by
    change (volume.withDensity p) Set.univ < ⊤
    rw [withDensity_apply p MeasurableSet.univ, Measure.restrict_univ]
    exact lt_of_le_of_lt (lintegral_mono fun x => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _))
      hf.hasFiniteIntegral⟩
  letI : IsFiniteMeasure ν := ⟨by
    change (volume.withDensity q) Set.univ < ⊤
    rw [withDensity_apply q MeasurableSet.univ, Measure.restrict_univ]
    exact lt_of_le_of_lt (lintegral_mono fun x => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (neg_le_abs _))
      hf.hasFiniteIntegral⟩
  have hμν : μ = ν := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply_real, charFun_apply_real]
    change (∫ x, homPhase t x ∂volume.withDensity p) = ∫ x, homPhase t x ∂volume.withDensity q
    rw [integral_withDensity_eq_integral_toReal_smul₀ hp (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ hq (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [p, q, Complex.real_smul]
    change (∫ x, ((max (f x) 0 : ℝ) : ℂ) * homPhase t x) =
      (∫ x, ((max (-f x) 0 : ℝ) : ℂ) * homPhase t x)
    have hp' : Integrable (fun x => ((max (f x) 0 : ℝ) : ℂ) * homPhase t x) := by
      have H := phase_integrable t (Complex.ofRealCLM.integrable_comp (hf.sup (integrable_zero ℝ ℝ volume)))
      exact H.congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
    have hq' : Integrable (fun x => ((max (-f x) 0 : ℝ) : ℂ) * homPhase t x) := by
      have H := phase_integrable t (Complex.ofRealCLM.integrable_comp (hf.neg.sup (integrable_zero ℝ ℝ volume)))
      exact H.congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
    apply sub_eq_zero.mp
    rw [← integral_sub hp' hq']
    calc
      _ = ∫ x, homPhase t x * (f x : ℂ) := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [← sub_mul, ← Complex.ofReal_sub, positive_parts]
        exact mul_comm _ _
      _ = 0 := hchar t
  have he : p =ᵐ[volume] q := (withDensity_eq_iff_of_sigmaFinite hp hq).mp hμν
  filter_upwards [he] with x hx
  have hr := congrArg ENNReal.toReal hx
  change max (f x) 0 = max (-f x) 0 at hr
  change f x = 0
  rw [← positive_parts (f x), hr, sub_self]

private theorem phase_conj (t x : ℝ) : star (homPhase t x) = homPhase (-t) x := by
  rw [homPhase, homPhase, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring_nf

private theorem transform_conj_zero {F : ℝ → ℂ} (hF : Integrable F)
    (h : ∀ t, (∫ x, homPhase t x * F x) = 0) (t : ℝ) :
    (∫ x, homPhase t x * star (F x)) = 0 := by
  have hEq : (∫ x, homPhase t x * star (F x)) = Complex.conjCLE (∫ x, homPhase (-t) x * F x) := by
    rw [← Complex.conjCLE.integral_comp_comm]
    apply integral_congr_ae
    filter_upwards [] with x
    change homPhase t x * star (F x) = star (homPhase (-t) x * F x)
    rw [star_mul, phase_conj, neg_neg, mul_comm]
  rw [hEq,h,map_zero]

/-- Equality of the real-frequency Fourier integrals of two L¹ complex functions implies almost-everywhere equality. -/
theorem homodyne_fourier_ae_unique (f g : ℝ → ℂ) (hf : Integrable f) (hg : Integrable g)
    (he : ∀ t : ℝ, (∫ x, homPhase t x * f x) = ∫ x, homPhase t x * g x) :
    f =ᵐ[volume] g := by
  let F (x : ℝ) := f x - g x
  have hF : Integrable F := hf.sub hg
  have h (t : ℝ) : (∫ x, homPhase t x * F x) = 0 := by
    simp only [F, mul_sub, integral_sub (phase_integrable t hf) (phase_integrable t hg), he t, sub_self]
  have hc (t : ℝ) := transform_conj_zero hF h t
  have hconj : Integrable (fun x => star (F x)) := Complex.conjCLE.toContinuousLinearMap.integrable_comp hF
  have hre (t : ℝ) : (∫ x, homPhase t x * ((F x).re : ℂ)) = 0 := by
    have hz : (∫ x, homPhase t x * (F x + star (F x))) = 0 := by
      simp only [mul_add, integral_add (phase_integrable t hF) (phase_integrable t hconj), h t, hc t, add_zero]
    have heq (x : ℝ) : F x + star (F x) = 2 * ((F x).re : ℂ) := by
      apply Complex.ext <;> simp [Complex.star_def] <;> ring
    simp_rw [heq, ← mul_left_comm (2 : ℂ), integral_const_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  have him (t : ℝ) : (∫ x, homPhase t x * ((F x).im : ℂ)) = 0 := by
    have hz : (∫ x, homPhase t x * (F x - star (F x))) = 0 := by
      simp only [mul_sub, integral_sub (phase_integrable t hF) (phase_integrable t hconj), h t, hc t, sub_self]
    have heq (x : ℝ) : F x - star (F x) = (2 * Complex.I) * ((F x).im : ℂ) := by
      apply Complex.ext <;> simp [Complex.star_def, Complex.mul_re, Complex.mul_im] <;> ring
    simp_rw [heq, ← mul_left_comm (2 * Complex.I), integral_const_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have hr := real_transform_zero (Complex.reCLM.integrable_comp hF) hre
  have hi := real_transform_zero (Complex.imCLM.integrable_comp hF) him
  filter_upwards [hr,hi] with x hrx hix
  apply sub_eq_zero.mp
  exact Complex.ext hrx hix

end GaussRepeaterNoGo.BranchVerification

open MeasureTheory Matrix

namespace GaussRepeaterNoGo.BranchVerification

/-- The scalar inversion kernel that arises when a joint Gaussian characteristic function is conditioned on a homodyne record. -/
theorem gaussian_homodyne_fourier_identity (a : ℝ) (ha : 0 < a) (b c : ℂ) (u : ℝ) :
    (∫ x : ℝ, Complex.exp (Complex.I * u * x) *
      Complex.exp (((b - Complex.I * x) ^ 2) / (4 * (a : ℂ)) + c)) =
    ((Real.pi : ℂ) / (1 / (4 * (a : ℂ)))) ^ (1 / 2 : ℂ) *
      Complex.exp (-(a : ℂ) * u ^ 2 + b * u + c) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  let A : ℂ := -(1 / (4 * (a : ℂ)))
  let B : ℂ := Complex.I * u - Complex.I * b / (2 * (a : ℂ))
  let C : ℂ := b ^ 2 / (4 * (a : ℂ)) + c
  have hA : A.re < 0 := by
    dsimp [A]
    have ht : 0 < 1 / (4 * a) := by positivity
    exact_mod_cast (neg_lt_zero.mpr ht : -(1 / (4 * a)) < 0)
  have he (x : ℝ) : Complex.exp (Complex.I * u * x) *
      Complex.exp (((b - Complex.I * x) ^ 2) / (4 * (a : ℂ)) + c) =
        Complex.exp (A * x ^ 2 + B * x + C) := by
    rw [← Complex.exp_add]
    congr 1
    dsimp [A,B,C]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [he]
  rw [integral_cexp_quadratic hA B C]
  dsimp [A,B,C]
  rw [neg_neg]
  congr 1
  congr 1
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The quadratic form in a Gaussian channel's characteristic-function action transforms by covariance congruence. -/
theorem gaussian_channel_quadratic {I O : Type} [Fintype I] [Fintype O]
    (X : Matrix O I ℝ) (V : Matrix I I ℝ) (Y : Matrix O O ℝ) (u : O → ℝ) :
    (X.transpose *ᵥ u) ⬝ᵥ (V *ᵥ (X.transpose *ᵥ u)) + u ⬝ᵥ (Y *ᵥ u) =
      u ⬝ᵥ ((X * V * X.transpose + Y) *ᵥ u) := by
  rw [Matrix.add_mulVec, dotProduct_add]
  congr 1
  calc
    _ = (u ᵥ* X) ⬝ᵥ (V *ᵥ (X.transpose *ᵥ u)) := by
      rw [Matrix.mulVec_transpose X u]
    _ = u ⬝ᵥ (X *ᵥ (V *ᵥ (X.transpose *ᵥ u))) := (Matrix.dotProduct_mulVec u X _).symm
    _ = _ := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

end GaussRepeaterNoGo.BranchVerification


open MeasureTheory

namespace GaussRepeaterNoGo.BranchVerification

/-- The Gaussian form of a homodyne outcome density follows almost everywhere from its joint characteristic function. -/
theorem gaussian_homodyne_ae_profile (a : ℝ) (ha : 0 < a) (b c : ℂ)
    (f : ℝ → ℂ) (hf : Integrable f)
    (hchar : ∀ u : ℝ, (∫ x : ℝ, Complex.exp (Complex.I * u * x) * f x) =
      Complex.exp (-(a : ℂ) * u ^ 2 + b * u + c)) :
    f =ᵐ[volume] fun x => (((Real.pi : ℂ) / (1 / (4 * (a : ℂ)))) ^ (1 / 2 : ℂ))⁻¹ *
      Complex.exp (((b - Complex.I * x) ^ 2) / (4 * (a : ℂ)) + c) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  let N := ((Real.pi : ℂ) / (1 / (4 * (a : ℂ)))) ^ (1 / 2 : ℂ)
  have hn : N ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero
    (by exact_mod_cast Real.pi_ne_zero) (one_div_ne_zero (mul_ne_zero (by norm_num) ha'))))
  let F (x : ℝ) := N⁻¹ * Complex.exp (((b - Complex.I * x) ^ 2) / (4 * (a : ℂ)) + c)
  change f =ᵐ[volume] F
  have hF : Integrable F := by
    let A : ℂ := -(1 / (4 * (a : ℂ)))
    let B : ℂ := -Complex.I * b / (2 * (a : ℂ))
    let C : ℂ := b ^ 2 / (4 * (a : ℂ)) + c
    have hA : A.re < 0 := by
      dsimp [A]
      have ht : 0 < 1 / (4 * a) := by positivity
      exact_mod_cast (neg_lt_zero.mpr ht : -(1 / (4 * a)) < 0)
    refine ((integrable_cexp_quadratic' hA B C).const_mul N⁻¹).congr ?_
    filter_upwards [] with x
    dsimp [F]
    congr 2
    dsimp [A,B,C]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  apply homodyne_fourier_ae_unique f F hf hF
  intro t
  have hφ (x : ℝ) : homPhase t x = Complex.exp (Complex.I * t * x) := by
    unfold homPhase
    congr 1
    ring
  simp_rw [hφ, hchar]
  trans N⁻¹ * (N * Complex.exp (-(a : ℂ) * t ^ 2 + b * t + c))
  · rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  · simp only [F]
    simp_rw [mul_left_comm (Complex.exp (Complex.I * t * (_ : ℝ))) N⁻¹]
    rw [integral_const_mul]
    rw [gaussian_homodyne_fourier_identity a ha b c t]

/-- Dividing the joint Gaussian density by the record marginal leaves the Schur-complement variance and the conditional mean. -/
theorem homodyne_schur_exponent (v α q m z x : ℝ) (hv : v ≠ 0) :
    (((-(α : ℂ) / 2 + Complex.I * (z : ℂ) - Complex.I * (x : ℂ)) ^ 2) / (v : ℂ) -
      (q : ℂ) / 4 + Complex.I * (m : ℂ)) =
    ((Complex.I * (z : ℂ) - Complex.I * (x : ℂ)) ^ 2) / (v : ℂ) -
      ((q : ℂ) - (α : ℂ)^2 / (v : ℂ)) / 4 +
      Complex.I * ((m : ℂ) + (α : ℂ) * ((x : ℂ) - (z : ℂ)) / (v : ℂ)) := by
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv
  field_simp
  ring

end GaussRepeaterNoGo.BranchVerification


open MeasureTheory

namespace GaussRepeaterNoGo.BranchVerification

/-- The same conditional characteristic-function profile with the published one-coordinate record type. -/
theorem gaussian_homodyne_fin_one_profile (a : ℝ) (ha : 0 < a) (b c : ℂ)
    (f : (Fin 1 → ℝ) → ℂ) (hf : Integrable f)
    (hchar : ∀ u : ℝ, (∫ x : Fin 1 → ℝ, Complex.exp (Complex.I * ((u * x 0 : ℝ) : ℂ)) * f x) =
      Complex.exp (-(a : ℂ) * u ^ 2 + b * u + c)) :
    f =ᵐ[volume] fun x => (((Real.pi : ℂ) / (1 / (4 * (a : ℂ)))) ^ (1 / 2 : ℂ))⁻¹ *
      Complex.exp (((b - Complex.I * x 0) ^ 2) / (4 * (a : ℂ)) + c) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hes := he.symm e
  let g (x : ℝ) := f (e.symm x)
  have hg : Integrable g := hes.integrable_comp_of_integrable hf
  have hgchar (t : ℝ) : (∫ x : ℝ, Complex.exp (Complex.I * t * x) * g x) =
      Complex.exp (-(a : ℂ) * t ^ 2 + b * t + c) := by
    have h := hes.integral_comp' (fun y : Fin 1 → ℝ => Complex.exp (Complex.I * ((t * y 0 : ℝ) : ℂ)) * f y)
    simpa [g, e, Complex.ofReal_mul, mul_assoc] using h.trans (hchar t)
  have hr := gaussian_homodyne_ae_profile a ha b c g hg hgchar
  filter_upwards [he.quasiMeasurePreserving.ae_eq_comp hr] with x hx
  simp only [Function.comp_def, g, MeasurableEquiv.symm_apply_apply] at hx
  exact hx

end GaussRepeaterNoGo.BranchVerification

open MeasureTheory
open Filter Set
open scoped Topology

namespace GaussRepeaterNoGo.BranchVerification

/-- The Husimi characteristic formula gives continuity of the Weyl characteristic function. -/
theorem continuous_of_husimi_characteristic {J : Type} [Fintype J] (Q : (J → ℝ) → ℝ)
    (hQ : Integrable Q) (χ : (J → ℝ) → ℂ)
    (hχ : ∀ t, (∫ β : J → ℝ, Complex.exp (Complex.I * ((∑ j, t j * β j : ℝ) : ℂ)) * (Q β : ℂ)) =
      (Real.exp (-(∑ j, t j ^ 2) / 4) : ℂ) * χ t) : Continuous χ := by
  let F (t β : J → ℝ) := Complex.exp (Complex.I * ((∑ j, t j * β j : ℝ) : ℂ)) * (Q β : ℂ)
  have hc : Continuous fun t => ∫ β, F t β := by
    refine continuous_of_dominated (bound := fun β => ‖Q β‖) (fun t => ?_) (fun t => ?_) hQ.norm ?_
    · have ht : Continuous fun β : J → ℝ => Complex.exp (Complex.I * ((∑ j, t j * β j : ℝ) : ℂ)) := by fun_prop
      exact ht.aestronglyMeasurable.mul (Complex.ofRealCLM.integrable_comp hQ).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun β => by
        dsimp [F]
        simp [norm_mul, Complex.norm_exp, Complex.mul_re])
    · exact Filter.Eventually.of_forall (fun β => by unfold F; fun_prop)
  let g (t : J → ℝ) : ℂ := Real.exp (-(∑ j, t j ^ 2) / 4)
  have hg : Continuous g := by unfold g; fun_prop
  have hgn (t : J → ℝ) : g t ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have H : χ = fun t => (∫ β, F t β) / g t := by
    funext t
    rw [show (∫ β, F t β) = g t * χ t from hχ t, mul_comm, mul_div_cancel_right₀ (χ t) (hgn t)]
  rw [H]
  exact hc.div hg hgn

/-- Pointwise almost-everywhere equality upgrades to simultaneous equality when both profiles are continuous almost everywhere. -/
theorem ae_continuous_profiles_eq {Ω J : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype J] {f g : Ω → (J → ℝ) → ℂ}
    (hf : ∀ᵐ x ∂μ, Continuous (f x)) (hg : ∀ᵐ x ∂μ, Continuous (g x))
    (h : ∀ t, ∀ᵐ x ∂μ, f x t = g x t) : ∀ᵐ x ∂μ, ∀ t, f x t = g x t := by
  classical
  let q : (J → ℚ) → (J → ℝ) := fun x j => x j
  have hd : DenseRange q := DenseRange.piMap fun _ => Rat.denseRange_cast
  have hq : ∀ᵐ x ∂μ, ∀ t : J → ℚ, f x (q t) = g x (q t) :=
    ae_all_iff.mpr (fun t => h (q t))
  filter_upwards [hf,hg,hq] with x hfx hgx hqx
  exact congrFun (hd.equalizer hfx hgx (funext hqx))

end GaussRepeaterNoGo.BranchVerification

open MeasureTheory Matrix

namespace GaussRepeaterNoGo.BranchVerification

private abbrev ConditionalPhase (I : Type) := I × Fin 2

/-- The marginal density of a homodyne outcome at mean `z` and covariance entry `v`. -/
noncomputable def homodyneWeight (v z x : ℝ) : ℝ :=
  (Real.sqrt (Real.pi * v))⁻¹ * Real.exp (-(x - z)^2 / v)

lemma homodyneWeight_pos {v : ℝ} (hv : 0 < v) (z x : ℝ) : 0 < homodyneWeight v z x := by
  unfold homodyneWeight
  positivity

/-- The characteristic exponent after homodyne conditioning and resetting the measured mode to vacuum. -/
noncomputable def homodyneExponent {I : Type} [Fintype I] [DecidableEq I]
    (V : Matrix (ConditionalPhase I) (ConditionalPhase I) ℝ) (d : ConditionalPhase I → ℝ) (j : I) (x : ℝ) (ξ : ConditionalPhase I → ℝ) : ℂ :=
  let k : ConditionalPhase I := (j,0)
  let w := eraseHomodyne j ξ
  let α := (V *ᵥ w) k
  let v := V k k
  (-( ((w ⬝ᵥ (V *ᵥ w) + ξ (j,0)^2 + ξ (j,1)^2 - α^2 / v) : ℝ) : ℂ) / 4 +
    Complex.I * (((d ⬝ᵥ w + α * (x - d k) / v) : ℝ) : ℂ))

private theorem homodyneNormalizer (v : ℝ) (hv : 0 < v) :
    ((Real.pi : ℂ) / (1 / (4 * ((v / 4 : ℝ) : ℂ)))) ^ (1 / 2 : ℂ) =
      (Real.sqrt (Real.pi * v) : ℂ) := by
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have h : (Real.pi : ℂ) / (1 / (4 * ((v / 4 : ℝ) : ℂ))) = ((Real.pi * v : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [h, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
  rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

private theorem homodyneMarginalExponent (v z x : ℝ) :
    (Complex.I * (z : ℂ) - Complex.I * (x : ℂ))^2 / (v : ℂ) = ((-(x - z)^2 / v : ℝ) : ℂ) := by
  push_cast
  congr 1
  rw [← mul_sub, mul_pow, Complex.I_sq]
  ring

/-- Fourier inversion determines the record density at each fixed characteristic probe. -/
theorem homodyne_joint_to_conditional_fixed {I : Type} [Fintype I] [DecidableEq I]
    (V : Matrix (ConditionalPhase I) (ConditionalPhase I) ℝ) (hV : V.transpose = V) (d : ConditionalPhase I → ℝ)
    (j : I) (hv : 0 < V (j,0) (j,0))
    (F : (Fin 1 → ℝ) → (ConditionalPhase I → ℝ) → ℂ)
    (ξ : ConditionalPhase I → ℝ) (hF : Integrable (fun x => F x ξ))
    (h : ∀ u : ℝ,
      let ξu : ConditionalPhase I → ℝ := fun a => if a.1 = j then (if a.2 = 0 then u else 0) else ξ a
      (∫ x, Complex.exp (Complex.I * ((u * x 0 : ℝ) : ℂ)) * F x ξ) =
        Complex.exp (-(1/4 : ℂ) * ((ξu ⬝ᵥ (V *ᵥ ξu) : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξu : ℝ) : ℂ)) *
        Complex.exp (-(1/4 : ℂ) * (((ξ (j,0))^2 + (ξ (j,1))^2 : ℝ) : ℂ)))
    : ∀ᵐ x, F x ξ = (homodyneWeight (V (j,0) (j,0)) (d (j,0)) (x 0) : ℂ) *
      Complex.exp (homodyneExponent V d j (x 0) ξ) := by
  let k : ConditionalPhase I := (j,0)
  let v := V k k
  let w := eraseHomodyne j ξ
  let α := (V *ᵥ w) k
  let q := w ⬝ᵥ (V *ᵥ w) + ξ (j,0)^2 + ξ (j,1)^2
  let m := d ⬝ᵥ w
  let b : ℂ := -(α : ℂ) / 2 + Complex.I * (d k : ℂ)
  let c : ℂ := -(1/4 : ℂ) * (q : ℂ) + Complex.I * (m : ℂ)
  have h' : ∀ u : ℝ, (∫ x : Fin 1 → ℝ, Complex.exp (Complex.I * ((u * x 0 : ℝ) : ℂ)) * F x ξ) =
      Complex.exp (-((v / 4 : ℝ) : ℂ) * u^2 + b*u+c) := by
    intro u
    rw [h u, ← Complex.exp_add, homodyne_joint_gaussian_exponent V hV d j u ξ]
    dsimp only [b,c,k,v,α,q,m,w]
    push_cast
    ring_nf
  have he := gaussian_homodyne_fin_one_profile (v / 4) (div_pos hv (by norm_num)) b c (fun x => F x ξ) hF h'
  filter_upwards [he] with x hx
  rw [hx, homodyneNormalizer v hv]
  have hden : 4 * ((v / 4 : ℝ) : ℂ) = (v : ℂ) := by push_cast; ring
  rw [hden]
  have harg : ((b - Complex.I * (x 0 : ℂ))^2) / (v : ℂ) + c =
      ((-(x 0 - d k)^2 / v : ℝ) : ℂ) + homodyneExponent V d j (x 0) ξ := by
    calc
      _ = ((-(α : ℂ)/2 + Complex.I * (d k : ℂ) - Complex.I * (x 0 : ℂ))^2) / (v : ℂ) -
        (q : ℂ)/4 + Complex.I * (m : ℂ) := by unfold b c; ring
      _ = _ := by
        rw [homodyne_schur_exponent v α q m (d k) (x 0) hv.ne',homodyneMarginalExponent]
        simp only [homodyneExponent, k, v, w, α, q, m]
        push_cast
        ring
  rw [harg,Complex.exp_add,← mul_assoc]
  simp [homodyneWeight, k, v, Complex.ofReal_mul]

/-- The homodyne input-output Fourier law determines a simultaneous conditional characteristic profile. -/
theorem homodyne_joint_to_conditional {I : Type} [Fintype I] [DecidableEq I]
    (V : Matrix (ConditionalPhase I) (ConditionalPhase I) ℝ) (hV : V.transpose = V) (d : ConditionalPhase I → ℝ)
    (j : I) (hv : 0 < V (j,0) (j,0))
    (F : (Fin 1 → ℝ) → (ConditionalPhase I → ℝ) → ℂ)
    (hF : ∀ ξ, Integrable (fun x => F x ξ))
    (h : ∀ (ξ : ConditionalPhase I → ℝ) (u : ℝ),
      let ξu : ConditionalPhase I → ℝ := fun a => if a.1 = j then (if a.2 = 0 then u else 0) else ξ a
      (∫ x, Complex.exp (Complex.I * ((u * x 0 : ℝ) : ℂ)) * F x ξ) =
        Complex.exp (-(1/4 : ℂ) * ((ξu ⬝ᵥ (V *ᵥ ξu) : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξu : ℝ) : ℂ)) *
        Complex.exp (-(1/4 : ℂ) * (((ξ (j,0))^2 + (ξ (j,1))^2 : ℝ) : ℂ)))
    (hc : ∀ᵐ x, Continuous (F x)) :
    ∀ᵐ x, ∀ ξ, F x ξ = (homodyneWeight (V (j,0) (j,0)) (d (j,0)) (x 0) : ℂ) *
      Complex.exp (homodyneExponent V d j (x 0) ξ) := by
  apply ae_continuous_profiles_eq hc
  · exact Filter.Eventually.of_forall fun x => by
      unfold homodyneExponent
      have hw : Continuous (eraseHomodyne j : (ConditionalPhase I → ℝ) → (ConditionalPhase I → ℝ)) := by
        exact continuous_pi fun a => by by_cases H : a.1 = j <;> simp [eraseHomodyne,H] <;> fun_prop
      dsimp only
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
  · exact fun ξ => homodyne_joint_to_conditional_fixed V hV d j hv F ξ (hF ξ) (h ξ)

end GaussRepeaterNoGo.BranchVerification

open MeasureTheory Matrix Filter
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity State tensorApply)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14
  (OscillatorKernel oscillatorCharacteristic oscillatorWeylKernel)

namespace GaussRepeaterNoGo.BranchVerification

theorem characteristic_zero {I : Type} [Fintype I] (M : OscillatorKernel I)
    (hZ : ∀ m n, displacementMatrix 0 m n = if m = n then 1 else 0) :
    oscillatorCharacteristic M 0 = ∑' u, M u u := by
  classical
  have hW (u v : Occupation I) : oscillatorWeylKernel 0 v u = (if v = u then 1 else 0) := by
    simp only [oscillatorWeylKernel, Pi.zero_apply, Complex.ofReal_zero, neg_zero, mul_zero, add_zero, zero_div, hZ]
    by_cases huv : v = u
    · subst v
      simp
    · obtain ⟨i,hi⟩ : ∃ i, v i ≠ u i := by simpa [funext_iff] using huv
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).trans (if_neg huv).symm
  unfold oscillatorCharacteristic
  apply tsum_congr
  intro u
  simp_rw [hW]
  rw [tsum_eq_single u]
  · simp
  · intro v hv
    simp [hv]

theorem characteristic_smul {I : Type} [Fintype I] (M : OscillatorKernel I) (c : ℂ)
    (ξ : I × Fin 2 → ℝ) : oscillatorCharacteristic (c • M) ξ = c * oscillatorCharacteristic M ξ := by
  unfold oscillatorCharacteristic
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

theorem scaled_density {I : Type} {M : Matrix I I ℂ} (hM : IsTraceClass M) (hp : IsPosOp M)
    {p : ℝ} (hp' : 0 < p) (htrace : (∑' i, M i i) = (p : ℂ)) : IsDensity ((p⁻¹ : ℝ) • M) := by
  have hc : ((p⁻¹ : ℝ) • M) = ((p⁻¹ : ℝ) : ℂ) • M := by ext; rfl
  have hs := traceClass_scalar ((p⁻¹ : ℝ) : ℂ) hM
  rw [← hc] at hs
  have hsum : Summable (fun i => (((p⁻¹ : ℝ) • M) i i).re) :=
    Complex.reCLM.summable (diagonal_summable hs)
  refine ⟨hs,?_,hsum,?_⟩
  · intro s z
    have h : (∑ i ∈ s, ∑ j ∈ s, star (z i) * ((p⁻¹ : ℝ) • M) i j * z j) =
        ((p⁻¹ : ℝ) : ℂ) * (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j) := by
      simp only [Matrix.smul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change star (z i) * (((p⁻¹ : ℝ) : ℂ) * M i j) * z j = _
      ring
    rw [h, Complex.im_ofReal_mul, Complex.re_ofReal_mul, (hp s z).1, mul_zero]
    exact ⟨rfl, mul_nonneg (inv_nonneg.mpr hp'.le) (hp s z).2⟩
  · change (∑' i, Complex.reCLM (((p⁻¹ : ℝ) • M) i i)) = 1
    rw [← Complex.reCLM.map_tsum (diagonal_summable hs), hc]
    simp [Matrix.smul_apply, smul_eq_mul, tsum_mul_left, htrace, inv_mul_cancel₀ hp'.ne']

/-- The conditional Gaussian law only needs the Fourier identity on the
given input and positivity and trace-class values of its outcome kernels. -/
theorem homodyne_normalized_from_profile {I : Type} [Fintype I] [DecidableEq I] (j : I)
    (M : (Fin 1 → ℝ) → OscillatorKernel I)
    (hM : ∀ᵐ x, IsTraceClass (M x) ∧ IsPosOp (M x))
    (V : Matrix (I × Fin 2) (I × Fin 2) ℝ) (hV : V.transpose = V)
    (d : I × Fin 2 → ℝ) (hv : 0 < V (j,0) (j,0))
    (hF : ∀ ξ, Integrable (fun x => oscillatorCharacteristic (M x) ξ))
    (hjoint : ∀ (ξ : I × Fin 2 → ℝ) (u : ℝ),
      let ξu := setModeX j u ξ
      (∫ x : Fin 1 → ℝ, Complex.exp (Complex.I * ((u * x 0 : ℝ) : ℂ)) *
        oscillatorCharacteristic (M x) ξ) =
        Complex.exp (-(1/4 : ℂ) * ((ξu ⬝ᵥ (V *ᵥ ξu) : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξu : ℝ) : ℂ)) *
        Complex.exp (-(1/4 : ℂ) * (((ξ (j,0))^2 + (ξ (j,1))^2 : ℝ) : ℂ)))
    (hContinuous : ∀ σ : State (Occupation I), Continuous (oscillatorCharacteristic σ.coefficients))
    (hZero : ∀ m n, displacementMatrix 0 m n = if m = n then 1 else 0) :
    ∀ᵐ x : Fin 1 → ℝ,
      let p := homodyneWeight (V (j,0) (j,0)) (d (j,0)) (x 0)
      IsDensity (p⁻¹ • M x) ∧
      ∀ ξ, oscillatorCharacteristic (p⁻¹ • M x) ξ = Complex.exp (homodyneExponent V d j (x 0) ξ) := by
  let F (x : Fin 1 → ℝ) := oscillatorCharacteristic (M x)
  let p (x : Fin 1 → ℝ) := homodyneWeight (V (j,0) (j,0)) (d (j,0)) (x 0)
  have hp (x : Fin 1 → ℝ) : 0 < p x := homodyneWeight_pos hv _ _
  have hz := homodyne_joint_to_conditional_fixed V hV d j hv F 0 (hF 0) (hjoint 0)
  have htrace : ∀ᵐ x, (∑' i, M x i i) = (p x : ℂ) := by
    filter_upwards [hz] with x hx
    rw [← characteristic_zero _ hZero]
    change F x 0 = (p x : ℂ)
    have he0 : homodyneExponent V d j (x 0) 0 = 0 := by
      unfold homodyneExponent
      have hw : eraseHomodyne j (0 : I × Fin 2 → ℝ) = 0 := by ext; simp [eraseHomodyne]
      simp [hw]
    simpa [p, he0] using hx
  have hD : ∀ᵐ x, IsDensity ((p x)⁻¹ • M x) := by
    filter_upwards [hM, htrace] with x hx htr
    exact scaled_density hx.1 hx.2 (hp x) htr
  have hc : ∀ᵐ x, Continuous (F x) := by
    filter_upwards [hD] with x hx
    have hn (ξ : I × Fin 2 → ℝ) : F x ξ = (p x : ℂ) *
        oscillatorCharacteristic ((p x)⁻¹ • M x) ξ := by
      rw [show ((p x)⁻¹ • M x) = (((p x)⁻¹ : ℝ) : ℂ) • M x by ext; rfl,
        characteristic_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (hp x).ne', Complex.ofReal_one, one_mul]
    rw [show F x = _ from funext hn]
    exact continuous_const.mul (hContinuous ⟨_,hx⟩)
  have hcond := homodyne_joint_to_conditional V hV d j hv F hF hjoint hc
  filter_upwards [hD,hcond] with x hx he
  refine ⟨hx,fun ξ => ?_⟩
  rw [show ((p x)⁻¹ • M x) = (((p x)⁻¹ : ℝ) : ℂ) • M x by ext; rfl, characteristic_smul]
  change _ * F x ξ = _
  rw [he, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (hp x).ne', Complex.ofReal_one, one_mul]

end GaussRepeaterNoGo.BranchVerification

open MeasureTheory Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsTraceClass IsDensity tensorApply)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel oscillatorCharacteristic)

namespace GaussRepeaterNoGo.BranchVerification

/-- Homodyne conditioning of one part of a joint Gaussian probe gives the
usual conditional Gaussian law on both parts, including the Fock reference. -/
theorem homodyne_reference_gaussian_conditioning {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (WI : WeylKernelAction I) (WA : WeylKernelAction A) (WIA : WeylKernelAction (I ⊕ A))
    (j : I) (H : (Fin 1 → ℝ) → OscillatorKernel I → OscillatorKernel I)
    (hH : IsHomodyneReset j H) (ρ : State (Occupation I × Occupation A))
    (V : Matrix ((I ⊕ A) × Fin 2) ((I ⊕ A) × Fin 2) ℝ) (hV : V.transpose = V)
    (d : (I ⊕ A) × Fin 2 → ℝ) (hv : 0 < V (Sum.inl j,0) (Sum.inl j,0))
    (hρ : ∀ ξ, oscillatorCharacteristic
      (ρ.coefficients.submatrix (Equiv.sumArrowEquivProdArrow I A ℕ) (Equiv.sumArrowEquivProdArrow I A ℕ)) ξ =
        Complex.exp (-(1/4 : ℂ) * ((ξ ⬝ᵥ (V *ᵥ ξ) : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξ : ℝ) : ℂ)))
    (hContinuous : ∀ σ : State (Occupation (I ⊕ A)), Continuous (oscillatorCharacteristic σ.coefficients))
    (hZero : ∀ m n, displacementMatrix 0 m n = if m = n then 1 else 0) :
    ∀ᵐ x : Fin 1 → ℝ,
      let e := Equiv.sumArrowEquivProdArrow I A ℕ
      let p := homodyneWeight (V (Sum.inl j,0) (Sum.inl j,0)) (d (Sum.inl j,0)) (x 0)
      let M := (tensorApply (H x) ρ.coefficients).submatrix e e
      IsDensity (p⁻¹ • M) ∧
      ∀ ξ, oscillatorCharacteristic (p⁻¹ • M) ξ =
        Complex.exp (homodyneExponent V d (Sum.inl j) (x 0) ξ) := by
  let e := Equiv.sumArrowEquivProdArrow I A ℕ
  let M (x : Fin 1 → ℝ) : OscillatorKernel (I ⊕ A) :=
    (tensorApply (H x) ρ.coefficients).submatrix e e
  have hM : ∀ᵐ x, IsTraceClass (M x) ∧ IsPosOp (M x) := by
    filter_upwards [(instrument_on_density_countable_ancilla hH.1 ρ).1] with x hx
    exact ⟨traceClass_corner hx.1 _ _ e.injective e.injective,
      posSemidef_finite_quad ((finite_quad_posSemidef hx.2).submatrix e)⟩
  have hh (z : (I ⊕ A) × Fin 2 → ℝ) (u : ℝ) :
      let z₁ : I × Fin 2 → ℝ := fun p => z (Sum.inl p.1,p.2)
      let ω (x : Fin 1 → ℝ) := Complex.exp (Complex.I * ((u * x 0 : ℝ) : ℂ))
      let c := Complex.exp (-(1/4 : ℂ) * (((z₁ (j,0))^2 + (z₁ (j,1))^2 : ℝ) : ℂ))
      Integrable (fun x => ω x * oscillatorCharacteristic (M x) z) ∧
      (∫ x, ω x * oscillatorCharacteristic (M x) z) =
        oscillatorCharacteristic (ρ.coefficients.submatrix e e) (setModeX (Sum.inl j) u z) * c := by
    dsimp only
    let ξ : I × Fin 2 → ℝ := fun p => z (Sum.inl p.1,p.2)
    let η : A × Fin 2 → ℝ := fun p => z (Sum.inr p.1,p.2)
    have h1 : disjointPhase ξ η = z := by
      funext ⟨p,i⟩
      cases p <;> rfl
    have h2 : disjointPhase (setModeX j u ξ) η = setModeX (Sum.inl j) u z := by
      funext ⟨p,i⟩
      cases p <;> simp [disjointPhase,setModeX,ξ,η]
    have h := homodyne_characteristic_with_reference WI WA WIA j H hH ρ ξ η u
    dsimp only at h
    rw [h1,h2] at h
    exact h
  refine homodyne_normalized_from_profile (Sum.inl j) M hM V hV d hv ?_ ?_ hContinuous hZero
  · intro z
    simpa using (hh z 0).1
  · intro z u
    exact (hh z u).2.trans (congrArg (· * Complex.exp
      (-(1/4 : ℂ) * (((z (Sum.inl j,0))^2 + (z (Sum.inl j,1))^2 : ℝ) : ℂ))) (hρ _))

end GaussRepeaterNoGo.BranchVerification

open Matrix
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel oscillatorCharacteristic)

namespace GaussRepeaterNoGo.BranchVerification

def phaseJoin {I A : Type} (x : I × Fin 2 → ℝ) (y : A × Fin 2 → ℝ) :
    (I ⊕ A) × Fin 2 → ℝ := fun p => Sum.elim (fun i => x (i,p.2)) (fun a => y (a,p.2)) p.1

private def phaseLeft {I A : Type} (x : (I ⊕ A) × Fin 2 → ℝ) : I × Fin 2 → ℝ :=
  fun p => x (Sum.inl p.1,p.2)

private def phaseRight {I A : Type} (x : (I ⊕ A) × Fin 2 → ℝ) : A × Fin 2 → ℝ :=
  fun p => x (Sum.inr p.1,p.2)

theorem phaseJoin_split {I A : Type} (x : (I ⊕ A) × Fin 2 → ℝ) :
    phaseJoin (phaseLeft x) (phaseRight x) = x := by
  funext p
  rcases p with ⟨i,j⟩
  cases i <;> rfl

/-- Extend a pair of phase-space matrices to block-diagonal action on the
disjoint union of the two mode families. -/
def referenceBlock {I J A : Type} (L : Matrix (J × Fin 2) (I × Fin 2) ℝ)
    (C : Matrix (A × Fin 2) (A × Fin 2) ℝ) :
    Matrix ((J ⊕ A) × Fin 2) ((I ⊕ A) × Fin 2) ℝ :=
  fun i j => match i.1,j.1 with
    | Sum.inl u,Sum.inl v => L (u,i.2) (v,j.2)
    | Sum.inr u,Sum.inr v => C (u,i.2) (v,j.2)
    | _,_ => 0

private theorem referenceBlock_transpose {I J A : Type}
    (L : Matrix (J × Fin 2) (I × Fin 2) ℝ) (C : Matrix (A × Fin 2) (A × Fin 2) ℝ) :
    (referenceBlock L C).transpose = referenceBlock L.transpose C.transpose := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases i <;> cases j <;> rfl

private theorem referenceBlock_mulVec_join {I J A : Type} [Fintype I] [Fintype A]
    (L : Matrix (J × Fin 2) (I × Fin 2) ℝ) (C : Matrix (A × Fin 2) (A × Fin 2) ℝ)
    (x : I × Fin 2 → ℝ) (y : A × Fin 2 → ℝ) :
    referenceBlock L C *ᵥ phaseJoin x y = phaseJoin (L *ᵥ x) (C *ᵥ y) := by
  funext ⟨i,q⟩
  cases i <;> simp [Matrix.mulVec,dotProduct,referenceBlock,phaseJoin,Fintype.sum_prod_type,Fintype.sum_sum_type,Finset.sum_add_distrib]

theorem phaseJoin_dot {I A : Type} [Fintype I] [Fintype A]
    (x u : I × Fin 2 → ℝ) (y v : A × Fin 2 → ℝ) :
    phaseJoin x y ⬝ᵥ phaseJoin u v = x ⬝ᵥ u + y ⬝ᵥ v := by
  simp [dotProduct,phaseJoin,Fintype.sum_prod_type,Fintype.sum_sum_type,Finset.sum_add_distrib]
  ring

/-- The joint Gaussian covariance and displacement evolve by block-diagonal
congruence when a Gaussian channel acts on one part of a state. -/
theorem gaussian_channel_reference_covariance {I J A : Type} [Fintype I] [Fintype J] [Fintype A] [DecidableEq A]
    (WI : WeylKernelAction I) (WJ : WeylKernelAction J) (WA : WeylKernelAction A)
    (WIA : WeylKernelAction (I ⊕ A)) (WJA : WeylKernelAction (J ⊕ A))
    (L : Matrix (J × Fin 2) (I × Fin 2) ℝ) (B : Matrix (J × Fin 2) (J × Fin 2) ℝ)
    (d : J × Fin 2 → ℝ) (T : OscillatorKernel I → OscillatorKernel J)
    (hT : IsGaussianChannel L B d T) (ρ : State (Occupation I × Occupation A))
    (V : Matrix ((I ⊕ A) × Fin 2) ((I ⊕ A) × Fin 2) ℝ) (m : (I ⊕ A) × Fin 2 → ℝ)
    (hρ : ∀ u, oscillatorCharacteristic
      (ρ.coefficients.submatrix (Equiv.sumArrowEquivProdArrow I A ℕ) (Equiv.sumArrowEquivProdArrow I A ℕ)) u =
      Complex.exp (-(1 / 4 : ℂ) * ((u ⬝ᵥ V.mulVec u : ℝ) : ℂ) + Complex.I * ((m ⬝ᵥ u : ℝ) : ℂ))) :
    let e := Equiv.sumArrowEquivProdArrow J A ℕ
    let L' := referenceBlock (A := A) L 1
    let B' := referenceBlock (A := A) B 0
    let d' : (J ⊕ A) × Fin 2 → ℝ := phaseJoin d (0 : A × Fin 2 → ℝ)
    ∀ u, oscillatorCharacteristic ((tensorApply T ρ.coefficients).submatrix e e) u =
      Complex.exp (-(1 / 4 : ℂ) * ((u ⬝ᵥ ((L' * V * L'.transpose + B') *ᵥ u) : ℝ) : ℂ) +
        Complex.I * (((L' *ᵥ m + d') ⬝ᵥ u : ℝ) : ℂ)) := by
  classical
  dsimp only
  intro u
  let L' := referenceBlock (A := A) L 1
  let B' := referenceBlock (A := A) B 0
  let d' : (J ⊕ A) × Fin 2 → ℝ := phaseJoin d (0 : A × Fin 2 → ℝ)
  let ξ := phaseLeft u
  let η := phaseRight u
  let e := Equiv.sumArrowEquivProdArrow J A ℕ
  let eI := Equiv.sumArrowEquivProdArrow I A ℕ
  let X := ρ.coefficients.submatrix eI eI
  have hu : phaseJoin ξ η = u := phaseJoin_split u
  have htrans : L'.transpose *ᵥ u = phaseJoin (L.transpose *ᵥ ξ) η := by
    change (referenceBlock L (1 : Matrix (A × Fin 2) (A × Fin 2) ℝ)).transpose *ᵥ u = _
    rw [referenceBlock_transpose, ← hu,referenceBlock_mulVec_join,transpose_one,one_mulVec]
  have hnoise : u ⬝ᵥ (B' *ᵥ u) = ξ ⬝ᵥ (B *ᵥ ξ) := by
    change u ⬝ᵥ (referenceBlock B (0 : Matrix (A × Fin 2) (A × Fin 2) ℝ) *ᵥ u) = _
    rw [← hu,referenceBlock_mulVec_join,zero_mulVec,phaseJoin_dot,dotProduct_zero,add_zero]
  have hshift : d' ⬝ᵥ u = d ⬝ᵥ ξ := by
    change phaseJoin d (0 : A × Fin 2 → ℝ) ⬝ᵥ u = _
    rw [← hu,phaseJoin_dot,zero_dotProduct,add_zero]
  have h := gaussian_characteristic_with_reference WI WJ WA WIA WJA L B d T hT ρ ξ η
  change oscillatorCharacteristic ((tensorApply T ρ.coefficients).submatrix e e) (phaseJoin ξ η) =
    oscillatorCharacteristic X (phaseJoin (L.transpose *ᵥ ξ) η) *
      Complex.exp (-(1 / 4 : ℂ) * ((ξ ⬝ᵥ B.mulVec ξ : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξ : ℝ) : ℂ)) at h
  rw [hu,← htrans,← hnoise,← hshift,hρ,← Complex.exp_add] at h
  change oscillatorCharacteristic ((tensorApply T ρ.coefficients).submatrix e e) u = _
  refine h.trans ?_
  have hm : m ⬝ᵥ (L'.transpose *ᵥ u) = (L' *ᵥ m) ⬝ᵥ u := by
    rw [Matrix.dotProduct_transpose_mulVec,dotProduct_comm]
  congr 1
  rw [← gaussian_channel_quadratic L' V B' u,add_dotProduct,hm]
  push_cast
  ring

end GaussRepeaterNoGo.BranchVerification

open Matrix

namespace GaussRepeaterNoGo.BranchVerification

private def homodyneEraseMatrix {I : Type} [DecidableEq I] (j : I) :
    Matrix (I × Fin 2) (I × Fin 2) ℝ :=
  diagonal (fun a => if a.1 = j then 0 else 1)

private def homodyneVacuumMatrix {I : Type} [DecidableEq I] (j : I) :
    Matrix (I × Fin 2) (I × Fin 2) ℝ :=
  diagonal (fun a => if a.1 = j then 1 else 0)

private theorem eraseHomodyne_matrix {I : Type} [Fintype I] [DecidableEq I]
    (j : I) (ξ : I × Fin 2 → ℝ) : homodyneEraseMatrix j *ᵥ ξ = eraseHomodyne j ξ := by
  ext a
  rw [homodyneEraseMatrix,mulVec_diagonal]
  by_cases h : a.1 = j <;> simp [eraseHomodyne,h]

/-- The conditional covariance is a Schur complement on the unmeasured modes
and the vacuum covariance on the reset mode. -/
noncomputable def homodyneResetCovariance {I : Type} [Fintype I] [DecidableEq I]
    (j : I) (V : Matrix (I × Fin 2) (I × Fin 2) ℝ) :
    Matrix (I × Fin 2) (I × Fin 2) ℝ :=
  let k := (j, (0 : Fin 2))
  let q := fun a => V k a
  let L := homodyneEraseMatrix j
  L * (V - (V k k)⁻¹ • vecMulVec q q) * L + homodyneVacuumMatrix j

/-- The conditional displacement is obtained by Gaussian linear regression
and vanishes on the reset mode. -/
noncomputable def homodyneResetMean {I : Type} [Fintype I] [DecidableEq I]
    (j : I) (V : Matrix (I × Fin 2) (I × Fin 2) ℝ) (d : I × Fin 2 → ℝ) (x : ℝ) :
    I × Fin 2 → ℝ :=
  let k := (j,(0 : Fin 2))
  homodyneEraseMatrix j *ᵥ (d + ((x - d k) / V k k) • (fun a => V k a))

theorem homodyneResetCovariance_symmetric {I : Type} [Fintype I] [DecidableEq I]
    (j : I) (V : Matrix (I × Fin 2) (I × Fin 2) ℝ) (hV : V.transpose = V) :
    (homodyneResetCovariance j V).transpose = homodyneResetCovariance j V := by
  let k := (j, (0 : Fin 2))
  let q := fun a => V k a
  let L := homodyneEraseMatrix j
  have hL : L.transpose = L := Matrix.diagonal_transpose _
  have hD : (homodyneVacuumMatrix j).transpose = homodyneVacuumMatrix j := Matrix.diagonal_transpose _
  have hq : (vecMulVec q q).transpose = vecMulVec q q := by ext a b; exact mul_comm _ _
  change (L * (V - (V k k)⁻¹ • vecMulVec q q) * L + homodyneVacuumMatrix j).transpose = _
  simp only [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_sub,Matrix.transpose_smul,hL,hD,hq,hV,Matrix.mul_assoc]
  simp only [homodyneResetCovariance,L,k,q,Matrix.mul_assoc]

/-- The conditional characteristic exponent is the standard Gaussian
exponent with the updated covariance and mean. -/
theorem homodyneExponent_eq_gaussian {I : Type} [Fintype I] [DecidableEq I]
    (j : I) (V : Matrix (I × Fin 2) (I × Fin 2) ℝ) (d : I × Fin 2 → ℝ)
    (x : ℝ) (ξ : I × Fin 2 → ℝ) :
    homodyneExponent V d j x ξ =
      -(1/4 : ℂ) * ((ξ ⬝ᵥ (homodyneResetCovariance j V *ᵥ ξ) : ℝ) : ℂ) +
        Complex.I * ((homodyneResetMean j V d x ⬝ᵥ ξ : ℝ) : ℂ) := by
  let k := (j, (0 : Fin 2))
  let q := fun a => V k a
  let w := eraseHomodyne j ξ
  let L := homodyneEraseMatrix j
  have hL : L.transpose = L := Matrix.diagonal_transpose _
  have hLξ : L *ᵥ ξ = w := eraseHomodyne_matrix _ _
  have hVac : ξ ⬝ᵥ (homodyneVacuumMatrix j *ᵥ ξ) = ξ (j,0)^2 + ξ (j,1)^2 := by
    simp [homodyneVacuumMatrix,dotProduct,mulVec_diagonal,Fintype.sum_prod_type,Fin.sum_univ_two,
      Finset.sum_add_distrib,Finset.sum_ite_eq',pow_two,mul_ite]
  have hpair (z : I × Fin 2 → ℝ) : ξ ⬝ᵥ (L *ᵥ z) = w ⬝ᵥ z := by
    rw [dotProduct_mulVec, ← mulVec_transpose,hL,hLξ]
  have hQ : w ⬝ᵥ (vecMulVec q q *ᵥ w) = (q ⬝ᵥ w)^2 := by
    rw [vecMulVec_mulVec,dotProduct_smul,pow_two,dotProduct_comm w q,op_smul_eq_mul]
  have hcov : ξ ⬝ᵥ (homodyneResetCovariance j V *ᵥ ξ) =
      w ⬝ᵥ (V *ᵥ w) + ξ (j,0)^2 + ξ (j,1)^2 - ((V *ᵥ w) k)^2 / V k k := by
    change ξ ⬝ᵥ ((L * (V - (V k k)⁻¹ • vecMulVec q q) * L + homodyneVacuumMatrix j) *ᵥ ξ) = _
    rw [Matrix.add_mulVec,dotProduct_add,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hLξ,hpair,hVac,
      Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,hQ]
    change _ = w ⬝ᵥ (V *ᵥ w) + ξ (j,0)^2 + ξ (j,1)^2 - (q ⬝ᵥ w)^2 / V k k
    rw [div_eq_mul_inv]
    ring
  have hmean : homodyneResetMean j V d x ⬝ᵥ ξ =
      d ⬝ᵥ w + (V *ᵥ w) k * (x - d k) / V k k := by
    change (L *ᵥ (d + ((x-d k) / V k k) • q)) ⬝ᵥ ξ = _
    rw [dotProduct_comm _ ξ,hpair,dotProduct_add,dotProduct_smul,dotProduct_comm w d,dotProduct_comm w q]
    change _ = d ⬝ᵥ w + (q ⬝ᵥ w) * (x - d k) / V k k
    ring
  rw [hcov,hmean]
  change -((w ⬝ᵥ (V *ᵥ w) + ξ (j,0)^2 + ξ (j,1)^2 - ((V *ᵥ w) k)^2 / V k k : ℝ) : ℂ)/4 +
      Complex.I * ((d ⬝ᵥ w + (V *ᵥ w) k * (x - d k) / V k k : ℝ) : ℂ) = _
  ring

end GaussRepeaterNoGo.BranchVerification

open MeasureTheory Matrix
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel oscillatorCharacteristic)

namespace GaussRepeaterNoGo.BranchVerification

/-- Null sets can be removed at each measurement round before considering any
joint measurability of the protocol's adaptive choices. -/
def NestedRecordAE : (k : ℕ) → ((Fin k → ℝ) → Prop) → Prop
  | 0, f => f 0
  | k+1, f => NestedRecordAE k (fun past =>
      ∀ᵐ x : Fin 1 → ℝ, f (Fin.snoc past (x 0)))

theorem NestedRecordAE.mono {k : ℕ} {f g : (Fin k → ℝ) → Prop}
    (h : NestedRecordAE k f) (imp : ∀ x, f x → g x) : NestedRecordAE k g := by
  induction k with
  | zero => exact imp 0 h
  | succ k ih =>
    exact ih h (fun past hp => hp.mono fun x hx => imp (Fin.snoc past (x 0)) hx)

/-- Once the normalized joint state property is stable under local channels
and each homodyne step, it holds along the adaptive protocol, one almost-everywhere
quantifier for each outcome. The property applies to the unnormalized kernel. -/
theorem glocc_reference_preserves_nested {I A : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (own : I → Option (Fin r))
    (good : Matrix (Occupation I × Occupation A) (Occupation I × Occupation A) ℂ → Prop)
    (hChannel : ∀ (G : OscillatorKernel I → OscillatorKernel I) (p : Fin r),
      IsLocalGaussianChannel own (some p) G → ∀ X, good X → good (tensorApply G X))
    (hHomodyne : ∀ j : I, own j ≠ none →
      ∀ H : (Fin 1 → ℝ) → OscillatorKernel I → OscillatorKernel I,
        IsHomodyneReset j H → ∀ X, good X →
          ∀ᵐ x : Fin 1 → ℝ, good (tensorApply (H x) X))
    {k : ℕ} {T : (Fin k → ℝ) → OscillatorKernel I → OscillatorKernel I} (hT : IsGLOCC own k T)
    {X : Matrix (Occupation I × Occupation A) (Occupation I × Occupation A) ℂ} (hX : good X) :
    NestedRecordAE k (fun x => good (tensorApply (T x) X)) := by
  induction hT with
  | nil => exact hX
  | @channel K T G hT hG ih =>
    refine ih.mono fun x hx => ?_
    obtain ⟨p,hp⟩ := hG x
    exact hChannel (G x) p hp (tensorApply (T x) X) hx
  | @homodyne K T j H hT hj hH ih =>
    simp only [NestedRecordAE,Fin.init_snoc,Fin.snoc_last]
    refine ih.mono fun past hp => ?_
    filter_upwards [hHomodyne (j past) (hj past) (H past) (hH past) _ hp] with x hx
    have he : (fun _ : Fin 1 => x 0) = x := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi]
    rw [he]
    exact hx

end GaussRepeaterNoGo.BranchVerification

open MeasureTheory Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33
  (State IsDensity IsTraceClass tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel oscillatorCharacteristic)

namespace GaussRepeaterNoGo.BranchVerification

abbrev JointQuadrature (I A : Type) := (I ⊕ A) × Fin 2

noncomputable def gaussianWeylProfile {J : Type} [Fintype J] (V : Matrix J J ℝ)
    (m z : J → ℝ) : ℂ :=
  Complex.exp (-(1/4 : ℂ) * ((z ⬝ᵥ (V *ᵥ z) : ℝ) : ℂ) + Complex.I * ((m ⬝ᵥ z : ℝ) : ℂ))

def joinedKernel {I A : Type} (X : Matrix (Occupation I × Occupation A) (Occupation I × Occupation A) ℂ) :
    OscillatorKernel (I ⊕ A) :=
  let e := Equiv.sumArrowEquivProdArrow I A ℕ
  X.submatrix e e

structure JointGaussianData {I A : Type} [Fintype I] [Fintype A]
    (X : Matrix (Occupation I × Occupation A) (Occupation I × Occupation A) ℂ) where
  mass : ℝ
  mass_pos : 0 < mass
  state : State (Occupation I × Occupation A)
  covariance : Matrix (JointQuadrature I A) (JointQuadrature I A) ℝ
  mean : JointQuadrature I A → ℝ
  symmetric : covariance.transpose = covariance
  kernel : X = (mass : ℂ) • state.coefficients
  profile : ∀ z, oscillatorCharacteristic (joinedKernel state.coefficients) z =
    gaussianWeylProfile covariance mean z

private noncomputable def symmetricPart {J : Type} (M : Matrix J J ℝ) : Matrix J J ℝ :=
  (1 / 2 : ℝ) • (M + M.transpose)

private theorem symmetricPart_transpose {J : Type} (M : Matrix J J ℝ) :
    (symmetricPart M).transpose = symmetricPart M := by
  rw [symmetricPart, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,add_comm]

private theorem symmetricPart_profile {J : Type} [Fintype J]
    (M : Matrix J J ℝ) (m z : J → ℝ) :
    gaussianWeylProfile (symmetricPart M) m z = gaussianWeylProfile M m z := by
  have ht : z ⬝ᵥ (M.transpose *ᵥ z) = z ⬝ᵥ (M *ᵥ z) := by
    rw [Matrix.dotProduct_transpose_mulVec,dotProduct_comm]
  unfold gaussianWeylProfile
  have he : z ⬝ᵥ (symmetricPart M *ᵥ z) = z ⬝ᵥ (M *ᵥ z) := by
    rw [symmetricPart,Matrix.smul_mulVec,Matrix.add_mulVec,dotProduct_smul,dotProduct_add,ht]
    change (1 / 2 : ℝ) * (z ⬝ᵥ (M *ᵥ z) + z ⬝ᵥ (M *ᵥ z)) = _
    ring
  rw [he]

/-- Acting by a Gaussian channel on the first part preserves the Gaussian
profile and the mass of a joint branch. -/
noncomputable def gaussian_reference_branch_channel {I J A : Type}
    [Fintype I] [Fintype J] [Fintype A] [DecidableEq A]
    (WI : WeylKernelAction I) (WJ : WeylKernelAction J) (WA : WeylKernelAction A)
    (WIA : WeylKernelAction (I ⊕ A)) (WJA : WeylKernelAction (J ⊕ A))
    (L : Matrix (J × Fin 2) (I × Fin 2) ℝ) (B : Matrix (J × Fin 2) (J × Fin 2) ℝ)
    (d : J × Fin 2 → ℝ) (G : OscillatorKernel I → OscillatorKernel J) (hG : IsGaussianChannel L B d G)
    {X : Matrix (Occupation I × Occupation A) (Occupation I × Occupation A) ℂ}
    (hX : JointGaussianData X) :
    JointGaussianData (tensorApply G X) := by
  let Y := tensorApply G hX.state.coefficients
  let L' := referenceBlock (A := A) L 1
  let B' := referenceBlock (A := A) B 0
  let d' : JointQuadrature J A → ℝ := phaseJoin d (0 : A × Fin 2 → ℝ)
  let M := L' * hX.covariance * L'.transpose + B'
  let m := L' *ᵥ hX.mean + d'
  have hY : IsDensity Y := traceClassChannel_map_density_countable_ancilla G hG.1 hX.state
  have he : tensorApply G X = (hX.mass : ℂ) • Y := by
    exact (congrArg (tensorApply G) hX.kernel).trans
      (tensorApply_channel_smul hG.1 _ hX.state.density.1)
  refine ⟨hX.mass,hX.mass_pos,⟨Y,hY⟩,symmetricPart M,m,symmetricPart_transpose M,he,fun z => ?_⟩
  change oscillatorCharacteristic (joinedKernel Y) z = gaussianWeylProfile (symmetricPart M) m z
  rw [symmetricPart_profile]
  exact gaussian_channel_reference_covariance WI WJ WA WIA WJA L B d G hG hX.state
    hX.covariance hX.mean hX.profile z

private theorem reindex_density_on_equiv {I J : Type} {X : Matrix I I ℂ} (hX : IsDensity X)
    (e : J ≃ I) : IsDensity (X.submatrix e e) := by
  refine ⟨traceClass_corner hX.1 e e e.injective e.injective,
    posSemidef_finite_quad ((finite_quad_posSemidef hX.2.1).submatrix e),e.summable_iff.mpr hX.2.2.1,?_⟩
  exact (e.tsum_eq (fun i => (X i i).re)).trans hX.2.2.2

/-- Almost every homodyne outcome of a joint Gaussian branch is Gaussian,
with the same joint covariance update as the finite phase-space calculation. -/
theorem gaussian_reference_branch_homodyne {I A : Type}
    [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (WI : WeylKernelAction I) (WA : WeylKernelAction A) (WIA : WeylKernelAction (I ⊕ A))
    (j : I) (H : (Fin 1 → ℝ) → OscillatorKernel I → OscillatorKernel I)
    (hH : IsHomodyneReset j H)
    (hC : ∀ σ : State (Occupation (I ⊕ A)), Continuous (oscillatorCharacteristic σ.coefficients))
    (hZero : ∀ m n, displacementMatrix 0 m n = if m = n then 1 else 0)
    {X : Matrix (Occupation I × Occupation A) (Occupation I × Occupation A) ℂ}
    (hX : JointGaussianData X) (hv : 0 < hX.covariance (Sum.inl j,0) (Sum.inl j,0)) :
    ∀ᵐ x, Nonempty (JointGaussianData (tensorApply (H x) X)) := by
  let k := ((Sum.inl j : I ⊕ A), (0 : Fin 2))
  let p (x : Fin 1 → ℝ) := homodyneWeight (hX.covariance k k) (hX.mean k) (x 0)
  let Y (x : Fin 1 → ℝ) := tensorApply (H x) hX.state.coefficients
  let e := Equiv.sumArrowEquivProdArrow I A ℕ
  have hsc := ae_tensorApply_instr_smul hH.1 (hX.mass : ℂ) hX.state.density.1
  have hCond := homodyne_reference_gaussian_conditioning WI WA WIA j H hH hX.state hX.covariance
    hX.symmetric hX.mean hv hX.profile hC hZero
  filter_upwards [hCond,hsc] with x hout hsc
  let Z₀ : OscillatorKernel (I ⊕ A) := (p x)⁻¹ • (Y x).submatrix e e
  let Z := Z₀.submatrix e.symm e.symm
  have hZd : IsDensity Z := reindex_density_on_equiv hout.1 e.symm
  have hZeq : Z = (p x)⁻¹ • Y x := by
    ext i l
    simp [Z,Z₀,Matrix.submatrix_apply,Matrix.smul_apply]
  have hpx : 0 < p x := homodyneWeight_pos hv _ _
  have hmass : tensorApply (H x) X = ((hX.mass * p x : ℝ) : ℂ) • Z := calc
    _ = tensorApply (H x) ((hX.mass : ℂ) • hX.state.coefficients) := congrArg (tensorApply (H x)) hX.kernel
    _ = (hX.mass : ℂ) • Y x := hsc
    _ = _ := by
      rw [hZeq,show ((p x)⁻¹ : ℝ) • Y x = (((p x)⁻¹ : ℝ) : ℂ) • Y x from rfl,smul_smul,
        ← Complex.ofReal_mul,mul_assoc,mul_inv_cancel₀ hpx.ne',mul_one]
  refine ⟨⟨hX.mass * p x,mul_pos hX.mass_pos hpx,⟨Z,hZd⟩,
    homodyneResetCovariance (Sum.inl j) hX.covariance,
    homodyneResetMean (Sum.inl j) hX.covariance hX.mean (x 0),
    homodyneResetCovariance_symmetric _ _ hX.symmetric,hmass,fun z => ?_⟩⟩
  have hkernel : joinedKernel Z = Z₀ := by
    ext i l
    simp [joinedKernel,Z,e,Matrix.submatrix_apply]
  change oscillatorCharacteristic (joinedKernel Z) z = _
  rw [hkernel]
  exact (hout.2 z).trans (congrArg Complex.exp (homodyneExponent_eq_gaussian _ _ _ _ _))

end GaussRepeaterNoGo.BranchVerification

open MeasureTheory Set

namespace GaussRepeaterNoGo.BranchVerification

private def appendRecord (k : ℕ) : ((Fin k → ℝ) × (Fin 1 → ℝ)) ≃ᵐ (Fin (k+1) → ℝ) :=
  (((MeasurableEquiv.refl (Fin k → ℝ)).prodCongr (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ))).trans
    MeasurableEquiv.prodComm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) (Fin.last k)).symm

private theorem appendRecord_apply (k : ℕ) (x : (Fin k → ℝ) × (Fin 1 → ℝ)) :
    appendRecord k x = Fin.snoc x.1 (x.2 0) := by
  simp [appendRecord,MeasurableEquiv.piFinSuccAbove,MeasurableEquiv.piUnique,Fin.insertNthEquiv_last]
  rfl

private theorem appendRecord_preserving (k : ℕ) :
    MeasurePreserving (appendRecord k) ((volume : Measure (Fin k → ℝ)).prod (volume : Measure (Fin 1 → ℝ))) volume := by
  have h₁ : MeasurePreserving (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)) volume volume :=
    volume_preserving_piUnique _
  have h₂ : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) (Fin.last k))
      (volume : Measure (Fin (k+1) → ℝ)) ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))) :=
    volume_preserving_piFinSuccAbove _ _
  exact (h₂.symm (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) (Fin.last k))).comp
    (Measure.measurePreserving_swap.comp ((MeasurePreserving.id volume).prod h₁))

/-- A measurable property of the full record holds under Lebesgue product
measure whenever it holds after removing a null set at each successive round. -/
theorem NestedRecordAE.ae_of_measurable {k : ℕ} {f : (Fin k → ℝ) → Prop}
    (h : NestedRecordAE k f) (hm : MeasurableSet {x | f x}) : ∀ᵐ x, f x := by
  induction k with
  | zero =>
    apply Filter.Eventually.of_forall
    intro x
    have he : x = 0 := by funext i; exact Fin.elim0 i
    rw [he]
    exact h
  | succ k ih =>
    let e := appendRecord k
    let P : (Fin k → ℝ) × (Fin 1 → ℝ) → Prop := fun x => f (e x)
    have hP : MeasurableSet {x | P x} := hm.preimage e.measurable
    have hbad : MeasurableSet {x | ¬P x} := hP.compl
    have hFib : MeasurableSet {past : Fin k → ℝ | ∀ᵐ x : Fin 1 → ℝ, P (past,x)} := by
      have he : {past : Fin k → ℝ | ∀ᵐ x : Fin 1 → ℝ, P (past,x)} =
          {past | (volume : Measure (Fin 1 → ℝ)) ((fun x => (past,x)) ⁻¹' {x | ¬P x}) = 0} := by
        ext past
        rw [Set.mem_ofPred_eq, ae_iff]
        rfl
      rw [he]
      exact (measurableSet_singleton 0).preimage (measurable_measure_prodMk_left hbad)
    have hn : NestedRecordAE k (fun past => ∀ᵐ x : Fin 1 → ℝ, P (past,x)) := by
      simpa only [NestedRecordAE,P,e,appendRecord_apply] using h
    have ha := (Measure.ae_prod_iff_ae_ae hP).mpr (ih hn hFib)
    rw [← (appendRecord_preserving k).map_eq]
    exact (ae_map_iff e.measurable.aemeasurable hm).mpr ha

end GaussRepeaterNoGo.BranchVerification

open MeasureTheory Matrix
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass State tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel oscillatorCharacteristic oscillatorWeylKernel)

namespace GaussRepeaterNoGo.BranchVerification

/-- The characteristic function at each fixed phase-space argument is a
measurable function of the classical record. -/
theorem instrument_characteristic_measurable {O I : Type} [MeasureSpace O]
    [Fintype I] {T : O → OscillatorKernel I → OscillatorKernel I}
    (hT : IsInstrument T) {X : OscillatorKernel I} (hX : IsTraceClass X)
    (ξ : I × Fin 2 → ℝ) : Measurable (fun x => oscillatorCharacteristic (T x X) ξ) := by
  unfold oscillatorCharacteristic
  exact Measurable.tsum fun i => Measurable.tsum fun j => (hT.measurable X hX i j).mul measurable_const

/-- Characteristic functions of record-conditioned joint probes are measurable
after applying the instrument to the first mode block. -/
theorem instrument_reference_characteristic_measurable {O I J A : Type}
    [MeasureSpace O] [Fintype J] [Fintype A]
    {T : O → OscillatorKernel I → OscillatorKernel J} (hT : IsInstrument T)
    (ρ : State (Occupation I × Occupation A)) (ξ : (J ⊕ A) × Fin 2 → ℝ) :
    let e := Equiv.sumArrowEquivProdArrow J A ℕ
    Measurable (fun x => oscillatorCharacteristic ((tensorApply (T x) ρ.coefficients).submatrix e e) ξ) := by
  dsimp only
  let e := Equiv.sumArrowEquivProdArrow J A ℕ
  unfold oscillatorCharacteristic
  apply Measurable.tsum
  intro u
  apply Measurable.tsum
  intro v
  let p := e u
  let q := e v
  let M := ρ.coefficients.submatrix (fun j => (j,p.2)) (fun j => (j,q.2))
  have hM : IsTraceClass M := traceClass_corner ρ.density.1 _ _
    (fun _ _ h => congrArg Prod.fst h) (fun _ _ h => congrArg Prod.fst h)
  exact (hT.measurable M hM p.1 q.1).mul measurable_const

noncomputable def covarianceFromProfile {J : Type} [DecidableEq J] (χ : (J → ℝ) → ℂ) : Matrix J J ℝ :=
  fun i j =>
    -2 * Real.log (‖χ (Pi.single i 1 + Pi.single j 1)‖ / ‖χ 0‖) +
    2 * Real.log (‖χ (Pi.single i 1)‖ / ‖χ 0‖) +
    2 * Real.log (‖χ (Pi.single j 1)‖ / ‖χ 0‖)

theorem covarianceFromProfile_measurable {O J : Type} [MeasurableSpace O] [DecidableEq J]
    {χ : O → (J → ℝ) → ℂ} (hχ : ∀ ξ, Measurable (fun x => χ x ξ)) (i j : J) :
    Measurable (fun x => covarianceFromProfile (χ x) i j) := by
  let f (ξ : J → ℝ) (x : O) := Real.log (‖χ x ξ‖ / ‖χ x 0‖)
  have hf (ξ : J → ℝ) : Measurable (f ξ) :=
    Real.measurable_log.comp ((hχ ξ).norm.div (hχ 0).norm)
  exact ((measurable_const.mul (hf (Pi.single i 1 + Pi.single j 1))).add
    (measurable_const.mul (hf (Pi.single i 1)))).add (measurable_const.mul (hf (Pi.single j 1)))

private theorem covariance_profile_basis {I : Type} [Fintype I] [DecidableEq I]
    (V : Matrix I I ℝ) (i j : I) :
    Pi.single i 1 ⬝ᵥ (V *ᵥ Pi.single j 1) = V i j := by
  simp [Matrix.mulVec,dotProduct,Pi.single_apply,Finset.sum_ite_eq']

/-- A Gaussian profile with positive mass determines its covariance from
finitely many values, regardless of its phase-space displacement. -/
theorem covarianceFromProfile_gaussian {J : Type} [Fintype J] [DecidableEq J]
    (χ : (J → ℝ) → ℂ) (p : ℝ) (hp : 0 < p)
    (V : Matrix J J ℝ) (hV : V.transpose = V) (m : J → ℝ)
    (hχ : ∀ ξ, χ ξ = (p : ℂ) *
      Complex.exp (-(1 / 4 : ℂ) * ((ξ ⬝ᵥ (V *ᵥ ξ) : ℝ) : ℂ) + Complex.I * ((m ⬝ᵥ ξ : ℝ) : ℂ))) :
    covarianceFromProfile χ = V := by
  have h0 : ‖χ 0‖ = p := by simp [hχ,Real.norm_eq_abs,abs_of_pos hp]
  have hmod (ξ : J → ℝ) : Real.log (‖χ ξ‖ / ‖χ 0‖) = -(1/4 : ℝ) * (ξ ⬝ᵥ (V *ᵥ ξ)) := by
    rw [hχ,h0,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,Complex.norm_exp]
    rw [mul_div_cancel_left₀ _ hp.ne',Real.log_exp]
    simp [Complex.add_re,Complex.mul_re]
  ext i j
  have hs : V j i = V i j := congrFun (congrFun hV i) j
  unfold covarianceFromProfile
  simp only [hmod,Matrix.mulVec_add,dotProduct_add,add_dotProduct,covariance_profile_basis,hs]
  ring

end GaussRepeaterNoGo.BranchVerification

open Matrix MeasureTheory Filter
open scoped Topology

namespace GaussRepeaterNoGo.BranchVerification

private noncomputable def meanProbe (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private theorem meanProbe_pos (k : ℕ) : 0 < meanProbe k := by unfold meanProbe; positivity

/-- Recover a Gaussian branch displacement from the imaginary slopes of its
characteristic function along a deterministic sequence of probes. -/
noncomputable def meanFromProfile {J : Type} [DecidableEq J] (χ : (J → ℝ) → ℂ) (i : J) : ℝ :=
  Filter.limsup (fun k : ℕ => (χ (Pi.single i (meanProbe k))).im / (‖χ 0‖ * meanProbe k)) atTop

theorem meanFromProfile_measurable {Ω J : Type} [MeasurableSpace Ω] [DecidableEq J]
    {χ : Ω → (J → ℝ) → ℂ} (hχ : ∀ ξ, Measurable (fun x => χ x ξ)) (i : J) :
    Measurable (fun x => meanFromProfile (χ x) i) := by
  unfold meanFromProfile
  exact Measurable.limsup fun k =>
    (Complex.continuous_im.measurable.comp (hχ (Pi.single i (meanProbe k)))).div
      ((hχ 0).norm.mul measurable_const)

private theorem gaussian_coordinate_probe {J : Type} [Fintype J] [DecidableEq J]
    (V : Matrix J J ℝ) (m : J → ℝ) (i : J) (t : ℝ) :
    (Pi.single i t ⬝ᵥ (V *ᵥ Pi.single i t)) = t^2 * V i i ∧
      m ⬝ᵥ Pi.single i t = m i * t := by
  constructor
  · simp [dotProduct,Matrix.mulVec,Pi.single_apply,Finset.sum_ite_eq',pow_two,mul_assoc,mul_comm,mul_left_comm]
  · simp [dotProduct,Pi.single_apply,Finset.sum_ite_eq']

theorem meanFromProfile_gaussian {J : Type} [Fintype J] [DecidableEq J]
    (χ : (J → ℝ) → ℂ) (p : ℝ) (hp : 0 < p)
    (V : Matrix J J ℝ) (m : J → ℝ)
    (hχ : ∀ ξ, χ ξ = (p : ℂ) *
      Complex.exp (-(1/4 : ℂ) * ((ξ ⬝ᵥ (V *ᵥ ξ) : ℝ) : ℂ) + Complex.I * ((m ⬝ᵥ ξ : ℝ) : ℂ))) :
    meanFromProfile χ = m := by
  have h0 : ‖χ 0‖ = p := by simp [hχ,Real.norm_eq_abs,abs_of_pos hp]
  funext i
  let a : ℂ := -(1/4 : ℂ) * (V i i : ℂ)
  let b : ℂ := Complex.I * (m i : ℂ)
  let F (t : ℝ) := Complex.exp (a * (t : ℂ)^2 + b * (t : ℂ))
  have hFn : F 0 = 1 := by simp [F]
  have hd : HasDerivAt F b 0 := by
    have hh : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 :=
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    simpa [F] using (((hh.pow 2).const_mul a).add (hh.const_mul b)).cexp
  have hτ : Tendsto meanProbe atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,?_⟩
    exact Eventually.of_forall meanProbe_pos
  have hl := hd.tendsto_slope_zero_right.comp hτ
  have hIm := (Complex.continuous_im.tendsto b).comp hl
  have hb : b.im = m i := by simp [b,Complex.mul_im]
  rw [hb] at hIm
  apply Filter.Tendsto.limsup_eq
  refine hIm.congr (fun k => ?_)
  change (((meanProbe k)⁻¹ : ℝ) • (F (0 + meanProbe k) - F 0)).im =
    (χ (Pi.single i (meanProbe k))).im / (‖χ 0‖ * meanProbe k)
  have he : χ (Pi.single i (meanProbe k)) = (p : ℂ) * F (meanProbe k) := by
    have hh := gaussian_coordinate_probe V m i (meanProbe k)
    rw [hχ,hh.1,hh.2]
    unfold F
    congr 2
    push_cast
    dsimp [a,b]
    ring
  rw [h0,he,zero_add,hFn,Complex.real_smul,Complex.mul_im,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.sub_im,Complex.one_im,zero_mul,add_zero,sub_zero]
  field_simp [(meanProbe_pos k).ne',hp.ne']
  simp [mul_comm]

end GaussRepeaterNoGo.BranchVerification

open MeasureTheory Matrix Filter
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity IsTraceClass tensorApply)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel oscillatorCharacteristic)

namespace GaussRepeaterNoGo.BranchVerification

set_option maxHeartbeats 700000 in
/-- Gaussianity of the final branch is an almost-everywhere property of the
joint record. Adaptive intermediate operations need only satisfy the nested
outcome laws. The final instrument makes the characteristic probes measurable. -/
theorem nested_gaussian_instrument_branches {I J A : Type} [Fintype J] [Fintype A]
    (k : ℕ) (T : (Fin k → ℝ) → OscillatorKernel I → OscillatorKernel J)
    (hT : IsInstrument T) (ρ : State (Occupation I × Occupation A))
    (hg : NestedRecordAE k (fun x => Nonempty (JointGaussianData (tensorApply (T x) ρ.coefficients))))
    (hC : ∀ σ : State (Occupation (J ⊕ A)), Continuous (oscillatorCharacteristic σ.coefficients))
    (hZero : ∀ m n, displacementMatrix 0 m n = if m = n then 1 else 0) :
    ∀ᵐ x, Nonempty (JointGaussianData (tensorApply (T x) ρ.coefficients)) := by
  classical
  let B := JointQuadrature J A
  let Y (x : Fin k → ℝ) := tensorApply (T x) ρ.coefficients
  let M (x : Fin k → ℝ) := joinedKernel (Y x)
  let F (x : Fin k → ℝ) := oscillatorCharacteristic (M x)
  let p (x : Fin k → ℝ) := ‖F x 0‖
  let V (x : Fin k → ℝ) := covarianceFromProfile (F x)
  let m (x : Fin k → ℝ) := meanFromProfile (F x)
  let q : (B → ℚ) → (B → ℝ) := fun u i => u i
  let Good (x : Fin k → ℝ) : Prop :=
    0 < p x ∧ (∀ i j, V x j i = V x i j) ∧
      ∀ t : B → ℚ, F x (q t) = (p x : ℂ) * gaussianWeylProfile (V x) (m x) (q t)
  have hFm (z : B → ℝ) : Measurable (fun x => F x z) :=
    instrument_reference_characteristic_measurable hT ρ z
  have hPm : Measurable p := (hFm 0).norm
  have hVm (i j : B) : Measurable (fun x => V x i j) := covarianceFromProfile_measurable hFm i j
  have hmm (i : B) : Measurable (fun x => m x i) := meanFromProfile_measurable hFm i
  have hGood : MeasurableSet {x | Good x} := by
    let P : Set (Fin k → ℝ) := {x | 0 < p x}
    let Sym : Set (Fin k → ℝ) := ⋂ i : B, ⋂ j : B, {x | V x j i = V x i j}
    let Law : Set (Fin k → ℝ) := ⋂ t : B → ℚ, {x | F x (q t) =
      (p x : ℂ) * gaussianWeylProfile (V x) (m x) (q t)}
    have he : {x | Good x} = P ∩ (Sym ∩ Law) := by ext x; simp only [Good,P,Sym,Law,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter] <;> rfl
    rw [he]
    refine (measurableSet_lt measurable_const hPm).inter
      ((MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => measurableSet_eq_fun (hVm j i) (hVm i j)).inter ?_)
    refine MeasurableSet.iInter fun t => measurableSet_eq_fun (hFm (q t)) ?_
    have hform : Measurable (fun x => (q t) ⬝ᵥ (V x *ᵥ (q t))) := by
      unfold dotProduct Matrix.mulVec
      exact Finset.measurable_sum _ fun i _ => measurable_const.mul
        (Finset.measurable_sum _ fun j _ => (hVm i j).mul measurable_const)
    have hmean : Measurable (fun x => m x ⬝ᵥ q t) := by
      unfold dotProduct
      exact Finset.measurable_sum _ fun i _ => (hmm i).mul measurable_const
    have he (x : Fin k → ℝ) : gaussianWeylProfile (V x) (m x) (q t) =
        Complex.exp (-(1/4 : ℂ) * (((q t) ⬝ᵥ (V x *ᵥ (q t)) : ℝ) : ℂ) +
          Complex.I * (((m x) ⬝ᵥ (q t) : ℝ) : ℂ)) := rfl
    simp_rw [he]
    exact (Complex.continuous_ofReal.measurable.comp hPm).mul
      (Complex.continuous_exp.measurable.comp
        ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hform)).add
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hmean))))
  have hAE : ∀ᵐ x, Good x := NestedRecordAE.ae_of_measurable (hg.mono (fun x hx => by
    obtain ⟨hx⟩ := hx
    have hfx (z : B → ℝ) : F x z = (hx.mass : ℂ) * gaussianWeylProfile hx.covariance hx.mean z := by
      change oscillatorCharacteristic (joinedKernel (Y x)) z = _
      rw [show Y x = (hx.mass : ℂ) • hx.state.coefficients from hx.kernel]
      change oscillatorCharacteristic ((hx.mass : ℂ) • joinedKernel hx.state.coefficients) z = _
      rw [characteristic_smul,hx.profile]
    have hp : p x = hx.mass := by
      change ‖F x 0‖ = _
      rw [hfx]
      simp [gaussianWeylProfile,Real.norm_eq_abs,abs_of_pos hx.mass_pos]
    have hv : V x = hx.covariance :=
      covarianceFromProfile_gaussian (F x) hx.mass hx.mass_pos hx.covariance hx.symmetric hx.mean hfx
    have hm' : m x = hx.mean :=
      meanFromProfile_gaussian (F x) hx.mass hx.mass_pos hx.covariance hx.mean hfx
    exact ⟨hp.symm ▸ hx.mass_pos,fun i j => by
      rw [hv]
      exact congrFun (congrFun hx.symmetric i) j,
      fun t => by rw [hp,hv,hm',hfx]⟩)) hGood
  have hCp := (instrument_on_density_countable_ancilla hT ρ).1
  filter_upwards [hAE,hCp] with x hx hx'
  let e := Equiv.sumArrowEquivProdArrow J A ℕ
  have hPos : IsPosOp (M x) := posSemidef_finite_quad ((finite_quad_posSemidef hx'.2).submatrix e)
  have hTrace : IsTraceClass (M x) := traceClass_corner hx'.1 e e e.injective e.injective
  have hDiag (i : Occupation (J ⊕ A)) : (M x i i).im = 0 :=
    (RCLike.nonneg_iff.mp ((finite_quad_posSemidef hPos).diag_nonneg (i := i))).2
  have hTraceComplex : (∑' i, M x i i) = (p x : ℂ) := by
    have hz : F x 0 = ∑' i, M x i i := characteristic_zero _ hZero
    have hSum : Summable (fun i => M x i i) := diagonal_summable hTrace
    have hi : (∑' i, M x i i).im = 0 := by
      change Complex.imCLM (∑' i, M x i i) = _
      rw [Complex.imCLM.map_tsum hSum]
      simpa [hDiag]
    have hre : 0 ≤ (∑' i, M x i i).re := by
      change 0 ≤ Complex.reCLM (∑' i, M x i i)
      rw [Complex.reCLM.map_tsum hSum]
      exact tsum_nonneg (posOp_diag_nonneg hPos)
    have hreal : (∑' i, M x i i) = (((∑' i, M x i i).re : ℝ) : ℂ) :=
      Complex.ext rfl (hi.trans (Complex.ofReal_im _).symm)
    change _ = (‖F x 0‖ : ℂ)
    rw [hz, hreal]
    simp [Real.norm_eq_abs,abs_of_nonneg hre]
  have hp0 : 0 < p x := hx.1
  let Z : OscillatorKernel (J ⊕ A) := (p x)⁻¹ • M x
  have hZ : IsDensity Z := scaled_density hTrace hPos hp0 hTraceComplex
  have hNorm (z : B → ℝ) : oscillatorCharacteristic Z z = ((p x)⁻¹ : ℂ) * F x z := by
    have hc : Z = (((p x)⁻¹ : ℝ) : ℂ) • M x := by ext i j; rfl
    change oscillatorCharacteristic Z z = ((p x)⁻¹ : ℂ) * oscillatorCharacteristic (M x) z
    rw [hc, characteristic_smul, Complex.ofReal_inv]
  have hR (t : B → ℚ) : oscillatorCharacteristic Z (q t) = gaussianWeylProfile (V x) (m x) (q t) := by
    rw [hNorm,hx.2.2 t,← mul_assoc,← Complex.ofReal_inv,← Complex.ofReal_mul,inv_mul_cancel₀ hp0.ne',Complex.ofReal_one,one_mul]
  have hdq : DenseRange q := DenseRange.piMap fun _ => Rat.denseRange_cast
  have hG : Continuous (gaussianWeylProfile (V x) (m x)) := by
    unfold gaussianWeylProfile dotProduct Matrix.mulVec
    fun_prop
  have hReal (z : B → ℝ) : oscillatorCharacteristic Z z = gaussianWeylProfile (V x) (m x) z :=
    congrFun (hdq.equalizer (hC ⟨Z,hZ⟩) hG (funext hR)) z
  let Z' := Z.submatrix e.symm e.symm
  have he : joinedKernel Z' = Z := by ext i j; simp [joinedKernel,Z',e]
  have hd : IsDensity Z' := ⟨traceClass_corner hZ.1 _ _ e.symm.injective e.symm.injective,
    posSemidef_finite_quad ((finite_quad_posSemidef hZ.2.1).submatrix e.symm),
    e.symm.summable_iff.mpr hZ.2.2.1, (e.symm.tsum_eq (fun i => (Z i i).re)).trans hZ.2.2.2⟩
  have hK : Y x = (p x : ℂ) • Z' := by
    have hZ' : Z' = ((p x)⁻¹ : ℝ) • Y x := by ext i j; simp [Z',Z,M,joinedKernel,e,Matrix.smul_apply]
    rw [hZ',show ((p x)⁻¹ : ℝ) • Y x = (((p x)⁻¹ : ℝ) : ℂ) • Y x from rfl,
      smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ hp0.ne',Complex.ofReal_one,one_smul]
  refine ⟨⟨p x,hp0,⟨Z',hd⟩,V x,m x,funext fun i => funext fun j => hx.2.1 i j,hK,?_⟩⟩
  intro z
  change oscillatorCharacteristic (joinedKernel Z') z = _
  rw [he]
  exact hReal z

end GaussRepeaterNoGo.BranchVerification

open Matrix Filter
open scoped Topology ComplexOrder

namespace GaussRepeaterNoGo.BranchVerification

noncomputable def gaussianDifferenceGram {I : Type} (V Ω : Matrix I I ℝ) (t : ℝ) :
    Matrix I I ℂ :=
  fun i j => Complex.exp ((t : ℂ) * (-((V i i + V j j - 2 * V i j : ℝ) : ℂ) / 4 +
      Complex.I * (Ω i j : ℂ) / 2)) -
    Complex.exp ((t : ℂ) * (-((V i i : ℝ) : ℂ) / 4)) -
    Complex.exp ((t : ℂ) * (-((V j j : ℝ) : ℂ) / 4)) + 1

private theorem gaussianDifferenceGram_derivative {I : Type} (V Ω : Matrix I I ℝ) (i j : I) :
    HasDerivAt (fun t => gaussianDifferenceGram V Ω t i j)
      ((((V i j : ℝ) : ℂ) + Complex.I * (Ω i j : ℂ)) / 2) 0 := by
  have hexp (c : ℂ) : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * c)) c 0 := by
    have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    simpa only [Complex.ofReal_zero,zero_mul,one_mul,Complex.exp_zero] using (ht.mul_const c).cexp
  let a : ℂ := -((V i i + V j j - 2 * V i j : ℝ) : ℂ) / 4 + Complex.I * (Ω i j : ℂ) / 2
  let b : ℂ := -((V i i : ℝ) : ℂ) / 4
  let c : ℂ := -((V j j : ℝ) : ℂ) / 4
  have h := (((hexp a).sub (hexp b)).sub (hexp c)).add_const (1 : ℂ)
  have he : a - b - c = ((((V i j : ℝ) : ℂ) + Complex.I * (Ω i j : ℂ)) / 2) := by
    dsimp [a,b,c]
    push_cast
    ring
  rw [he] at h
  exact h


theorem isClosed_posSemidef_complex {I : Type} [Fintype I] :
    IsClosed {M : Matrix I I ℂ | M.PosSemidef} := by
  classical
  rw [show {M : Matrix I I ℂ | M.PosSemidef} =
    {M | ∀ i j, star (M j i) = M i j} ∩ ⋂ z : I → ℂ, {M | 0 ≤ star z ⬝ᵥ (M *ᵥ z)} from by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, posSemidef_iff_dotProduct_mulVec]
      constructor
      · intro hm
        exact ⟨fun i j => congrFun (congrFun hm.1 i) j, hm.2⟩
      · intro hm
        exact ⟨funext fun i => funext fun j => hm.1 i j, hm.2⟩]
  apply IsClosed.inter
  · rw [show {M : Matrix I I ℂ | ∀ i j, star (M j i) = M i j} =
      ⋂ i : I, ⋂ j : I, {M | star (M j i) = M i j} from by ext; simp]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ ?_
    · fun_prop
    · fun_prop
  · refine isClosed_iInter fun z => ?_
    have hquad : Continuous (fun M : Matrix I I ℂ => star z ⬝ᵥ (M *ᵥ z)) := by
      unfold Matrix.mulVec dotProduct
      fun_prop
    have he : {M : Matrix I I ℂ | 0 ≤ star z ⬝ᵥ (M *ᵥ z)} =
        {M | 0 ≤ (star z ⬝ᵥ (M *ᵥ z)).re} ∩ {M | (star z ⬝ᵥ (M *ᵥ z)).im = 0} := by
      ext M
      change (0 : ℂ) ≤ star z ⬝ᵥ (M *ᵥ z) ↔
        0 ≤ (star z ⬝ᵥ (M *ᵥ z)).re ∧ (star z ⬝ᵥ (M *ᵥ z)).im = 0
      exact RCLike.nonneg_iff (K := ℂ)
    rw [he]
    exact (isClosed_le continuous_const (Complex.continuous_re.comp hquad)).inter
      (isClosed_eq (Complex.continuous_im.comp hquad) continuous_const)

/-- The Gaussian uncertainty matrix is the limit of rescaled positive Weyl
difference Gram matrices. The exponent uses the squared Weyl displacement. -/
theorem uncertainty_from_gaussian_difference_gram {I : Type} [Fintype I]
    (V Ω : Matrix I I ℝ) (h : ∀ t > 0, (gaussianDifferenceGram V Ω t).PosSemidef) :
    (show Matrix I I ℂ from fun i j => ((V i j : ℝ) : ℂ) + Complex.I * (Ω i j : ℂ)).PosSemidef := by
  classical
  let M : Matrix I I ℂ := fun i j => ((V i j : ℝ) : ℂ) + Complex.I * (Ω i j : ℂ)
  have hlim (i j : I) : Tendsto (fun s : ℝ => (2 / s : ℂ) * gaussianDifferenceGram V Ω s i j)
      (𝓝[>] 0) (𝓝 (M i j)) := by
    have hd := (gaussianDifferenceGram_derivative V Ω i j).tendsto_slope_zero_right
    have he (s : ℝ) : s⁻¹ • (gaussianDifferenceGram V Ω (0+s) i j - gaussianDifferenceGram V Ω 0 i j) =
        (s : ℂ)⁻¹ * gaussianDifferenceGram V Ω s i j := by
      have hz : gaussianDifferenceGram V Ω 0 i j = 0 := by simp [gaussianDifferenceGram]
      rw [zero_add,hz,sub_zero,Complex.real_smul,Complex.ofReal_inv]
    simp_rw [he] at hd
    have hh := hd.const_mul (2 : ℂ)
    convert hh using 1
    · ext s
      push_cast
      ring
    · congr 1
      change M i j = 2 * (M i j / 2)
      ring
  have fullLim : Tendsto (fun s : ℝ => (2 / s : ℂ) • gaussianDifferenceGram V Ω s) (𝓝[>] 0) (𝓝 M) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact hlim i j
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, ((2 / s : ℂ) • gaussianDifferenceGram V Ω s).PosSemidef := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    have hnonneg : 0 ≤ (2 / (s : ℂ)) := by
      have H : 0 ≤ (2 / s : ℝ) := by positivity
      exact_mod_cast H
    exact (h s hs').smul hnonneg
  exact isClosed_posSemidef_complex.mem_of_tendsto fullLim hp

end GaussRepeaterNoGo.BranchVerification

open Matrix Filter
open scoped ComplexOrder Topology
open QAlgorithms.RealRegisters (Hilbert)

namespace GaussRepeaterNoGo.BranchVerification

private theorem posSemidef_tsum_entries {I : Type} [Fintype I]
    (M : ℕ → Matrix I I ℂ) (hp : ∀ k, (M k).PosSemidef)
    (hS : ∀ i j, Summable (fun k => M k i j)) :
    (show Matrix I I ℂ from fun i j => ∑' k, M k i j).PosSemidef := by
  let Q : Matrix I I ℂ := fun i j => ∑' k, M k i j
  have h : Tendsto (fun s : Finset ℕ => ∑ k ∈ s, M k) atTop (𝓝 Q) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have hz := (hS i j).hasSum
    change Tendsto (fun s : Finset ℕ => ∑ k ∈ s, M k i j) atTop (𝓝 (Q i j)) at hz
    simpa only [Matrix.sum_apply] using hz
  exact isClosed_posSemidef_complex.mem_of_tendsto h
    (Eventually.of_forall (fun s => Matrix.posSemidef_sum s (fun k _ => hp k)))

/-- A Gaussian characteristic profile and the Weyl relation on the coordinate
directions identify the Gaussian difference matrix as a sum of Gram matrices. -/
theorem gaussian_difference_gram_positive {I J : Type} [Fintype J]
    (V Ω : Matrix J J ℝ) (t : ℝ) (f : ℕ → Hilbert I) (U : J → Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hs : Summable (fun k => ‖f k‖ * ‖f k‖)) (hn : (∑' k, ‖f k‖ * ‖f k‖) = 1)
    (hSingle : ∀ i, (∑' k, inner ℂ (f k) (U i (f k))) =
      Complex.exp ((t : ℂ) * (-((V i i : ℝ) : ℂ) / 4)))
    (hPair : ∀ i j, (∑' k, inner ℂ (U i (f k)) (U j (f k))) =
      Complex.exp ((t : ℂ) * (-((V i i + V j j - 2 * V i j : ℝ) : ℂ) / 4 +
        Complex.I * (Ω i j : ℂ) / 2))) : (gaussianDifferenceGram V Ω t).PosSemidef := by
  let g (k : ℕ) (i : J) := U i (f k) - f k
  let G (k : ℕ) := Matrix.gram ℂ (g k)
  have bound (k : ℕ) (i : J) : ‖g k i‖ ≤ ‖f k‖ + ‖f k‖ := by
    simpa [g] using norm_sub_le (U i (f k)) (f k)
  have hsum (i j : J) : Summable (fun k => G k i j) := by
    refine Summable.of_norm_bounded (hs.mul_left 4) fun k => ?_
    change ‖inner ℂ (g k i) (g k j)‖ ≤ 4 * (‖f k‖ * ‖f k‖)
    calc
      _ ≤ ‖g k i‖ * ‖g k j‖ := norm_inner_le_norm _ _
      _ ≤ (‖f k‖ + ‖f k‖) * (‖f k‖ + ‖f k‖) :=
        mul_le_mul (bound k i) (bound k j) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hG := posSemidef_tsum_entries G (fun k => Matrix.posSemidef_gram ℂ (g k)) hsum
  have hpp (i j : J) : Summable (fun k => inner ℂ (U i (f k)) (U j (f k))) :=
    Summable.of_norm_bounded hs (fun k => by simpa only [LinearIsometry.norm_map] using
      (norm_inner_le_norm (𝕜 := ℂ) (U i (f k)) (U j (f k))))
  have hpm (i : J) : Summable (fun k => inner ℂ (U i (f k)) (f k)) :=
    Summable.of_norm_bounded hs (fun k => by simpa only [LinearIsometry.norm_map] using
      (norm_inner_le_norm (𝕜 := ℂ) (U i (f k)) (f k)))
  have hmp (j : J) : Summable (fun k => inner ℂ (f k) (U j (f k))) :=
    Summable.of_norm_bounded hs (fun k => by simpa only [LinearIsometry.norm_map] using
      (norm_inner_le_norm (𝕜 := ℂ) (f k) (U j (f k))))
  have hnn : HasSum (fun k => inner ℂ (f k) (f k)) 1 := by
    have h := Complex.ofRealCLM.hasSum (hn ▸ hs.hasSum)
    refine h.congr_fun (fun k => ?_)
    rw [inner_self_eq_norm_sq_to_K,pow_two]
    exact (Complex.ofReal_mul _ _).symm
  have hpm' (i : J) : (∑' k, inner ℂ (U i (f k)) (f k)) =
      Complex.exp ((t : ℂ) * (-((V i i : ℝ) : ℂ) / 4)) := by
    have he := congrArg star (hSingle i)
    have hstar (k : ℕ) : star (inner ℂ (f k) (U i (f k))) =
        inner ℂ (U i (f k)) (f k) := inner_conj_symm _ _
    simp_rw [tsum_star,hstar] at he
    refine he.trans ?_
    rw [Complex.star_def,← Complex.exp_conj]
    congr 1
    simp only [map_mul,map_div₀,map_neg,Complex.conj_ofReal,Complex.conj_ofNat]
  have heq : (show Matrix J J ℂ from fun i j => ∑' k, G k i j) = gaussianDifferenceGram V Ω t := by
    ext i j
    change (∑' k, inner ℂ (g k i) (g k j)) = _
    have he (k : ℕ) : inner ℂ (g k i) (g k j) =
        (inner ℂ (U i (f k)) (U j (f k)) - inner ℂ (U i (f k)) (f k)) -
          inner ℂ (f k) (U j (f k)) + inner ℂ (f k) (f k) := by
      dsimp [g]
      simp only [inner_sub_left,inner_sub_right]
      ring
    rw [tsum_congr he]
    rw [((hpp i j).sub (hpm i) |>.sub (hmp j)).tsum_add hnn.summable,
      ((hpp i j).sub (hpm i)).tsum_sub (hmp j), (hpp i j).tsum_sub (hpm i),
      hPair, hpm', hSingle, hnn.tsum_eq]
    rfl
  exact heq ▸ hG

end GaussRepeaterNoGo.BranchVerification

open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (NuclearExpansion rankOne State)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Support50.P14 (oscillatorCharacteristic oscillatorWeylKernel)

namespace GaussRepeaterNoGo.BranchVerification

abbrev GroupPhase (n : ℕ) := Fin n ⊕ Fin n

noncomputable def groupAmp {n : ℕ} (t : GroupPhase n → ℝ) (j : Fin n) : ℂ :=
    (-(t (Sum.inr j) : ℂ) + Complex.I * (t (Sum.inl j) : ℂ)) / (Real.sqrt 2 : ℂ)

theorem groupAmp_add {n : ℕ} (x y : GroupPhase n → ℝ) : groupAmp (x+y) = groupAmp x + groupAmp y := by
  funext j
  simp only [groupAmp,Pi.add_apply]
  push_cast
  ring

theorem groupAmp_neg {n : ℕ} (x : GroupPhase n → ℝ) : groupAmp (-x) = -groupAmp x := by
  funext j
  simp only [groupAmp,Pi.neg_apply]
  push_cast
  ring

private theorem groupAmp_zero {n : ℕ} : groupAmp (0 : GroupPhase n → ℝ) = 0 := by
  funext j
  simp [groupAmp]

private theorem groupAmp_surjective (n : ℕ) : Function.Surjective (groupAmp (n := n)) := by
  intro a
  refine ⟨Sum.elim (fun i => Real.sqrt 2 * (a i).im) (fun i => -(Real.sqrt 2 * (a i).re)), ?_⟩
  funext j
  unfold groupAmp
  simp only [Sum.elim_inl,Sum.elim_inr,Complex.ofReal_neg,Complex.ofReal_mul,neg_neg]
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  apply (div_eq_iff h2).2
  calc
    _ = ((a j).re + Complex.I * (a j).im) * (Real.sqrt 2 : ℂ) := by ring
    _ = _ := by rw [mul_comm Complex.I, Complex.re_add_im]

noncomputable def groupOmega (n : ℕ) : Matrix (GroupPhase n) (GroupPhase n) ℝ :=
  Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0

private theorem groupOmega_mulVec {n : ℕ} (y : GroupPhase n → ℝ) :
    groupOmega n *ᵥ y = Sum.elim (fun i => y (Sum.inr i)) (fun i => -y (Sum.inl i)) := by
  funext i
  cases i with
  | inl i => simp [groupOmega,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply,Matrix.zero_apply]
  | inr i => simp [groupOmega,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply,Matrix.zero_apply]

theorem groupPhase_formula {n : ℕ} (x y : GroupPhase n → ℝ) :
    displacementPhase (groupAmp x) (groupAmp y) =
      Complex.exp (-(Complex.I / 2) * ((x ⬝ᵥ (groupOmega n *ᵥ y) : ℝ) : ℂ)) := by
  unfold displacementPhase
  rw [← Complex.exp_sum]
  congr 1
  have hphase (j : Fin n) : (groupAmp x j * star (groupAmp y j) - star (groupAmp x j) * groupAmp y j) / 2 =
      -(Complex.I / 2) * (((x (Sum.inl j)*y (Sum.inr j) - x (Sum.inr j)*y (Sum.inl j)) : ℝ) : ℂ) := by
    have hn : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
    have h2 : (Real.sqrt 2 : ℂ)^2 = 2 := by rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num),Complex.ofReal_ofNat]
    simp only [groupAmp, Complex.star_def,map_div₀,map_add,map_neg,map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    field_simp
    rw [h2]
    ring
  simp_rw [hphase, ← Finset.mul_sum, ← Complex.ofReal_sum]
  congr 2
  rw [groupOmega_mulVec]
  simp only [dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr, mul_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib,sub_eq_add_neg]

private theorem grouped_symplectic_preserves_phase {n : ℕ} (T : Matrix (GroupPhase n) (GroupPhase n) ℝ)
    (hT : T.transpose * groupOmega n * T = groupOmega n) (x y : GroupPhase n → ℝ) :
    displacementPhase (groupAmp (T *ᵥ x)) (groupAmp (T *ᵥ y)) = displacementPhase (groupAmp x) (groupAmp y) := by
  rw [groupPhase_formula, groupPhase_formula]
  congr 2
  have h : (T *ᵥ x) ⬝ᵥ (groupOmega n *ᵥ (T *ᵥ y)) = x ⬝ᵥ (groupOmega n *ᵥ y) := by
    rw [← Matrix.vecMul_transpose T x, ← Matrix.dotProduct_mulVec]
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hT]
  exact_mod_cast h

def groupedProbe {n : ℕ} (t : GroupPhase n → ℝ) : Fin n × Fin 2 → ℝ :=
  fun a => if a.2 = 0 then t (Sum.inl a.1) else t (Sum.inr a.1)

theorem grouped_productDisplacement {n : ℕ} (t : GroupPhase n → ℝ) :
    productDisplacement (groupAmp t) = oscillatorWeylKernel (groupedProbe t) := by
  funext u v
  unfold productDisplacement oscillatorWeylKernel
  apply Finset.prod_congr rfl
  intro j _
  simp [groupAmp,groupedProbe]

theorem displacementPhase_opposite {n : ℕ} (a : Fin n → ℂ) : displacementPhase a (-a) = 1 := by
  unfold displacementPhase
  apply Finset.prod_eq_one
  intro j _
  have h : (a j * star (-a j) - star (a j) * -a j) / 2 = 0 := by rw [star_neg]; ring
  rw [Pi.neg_apply,h,Complex.exp_zero]


end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ComplexOrder
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State NuclearExpansion)
open QAlgorithms.Papers.Independent.Support50.P14 (oscillatorCharacteristic)

namespace GaussRepeaterNoGo.BranchVerification

private theorem quadratic_single_pair {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (r s : ℝ) (i j : I) :
    Pi.single i r ⬝ᵥ (M *ᵥ Pi.single j s) = r * M i j * s := by
  simp [dotProduct,Matrix.mulVec,Pi.single_apply,Finset.sum_ite_eq',mul_assoc]

/-- A Gaussian Weyl profile of a genuine density has a physical
covariance. The argument uses finite Weyl Gram matrices, so it requires no
additional assumption about unbounded moments of the density. -/
theorem physical_covariance_of_gaussian_characteristic {n : ℕ}
    (W : (Fin n → ℂ) → Hilbert (Occupation (Fin n)) →ₗᵢ[ℂ] Hilbert (Occupation (Fin n)))
    (hAct : ∀ a x i, HasSum (fun j => productDisplacement a i j * x j) (W a x i))
    (hzero : W 0 = LinearIsometry.id)
    (hMul : ∀ a b x, W a (W b x) = displacementPhase a b • W (a+b) x)
    (hStar : ∀ (a : Fin n → ℂ) i j, star (productDisplacement (-a) i j) = productDisplacement a j i)
    (ρ : State (Occupation (Fin n))) (V : Matrix (GroupPhase n) (GroupPhase n) ℝ)
    (hSym : V.transpose = V) (m : GroupPhase n → ℝ)
    (hχ : ∀ t : GroupPhase n → ℝ, oscillatorCharacteristic ρ.coefficients (groupedProbe t) =
      Complex.exp (-(1 / 4 : ℂ) * ((t ⬝ᵥ (V *ᵥ t) : ℝ) : ℂ) + Complex.I * ((m ⬝ᵥ t : ℝ) : ℂ))) :
    (show Matrix (GroupPhase n) (GroupPhase n) ℂ from
      fun i j => ((V i j : ℝ) : ℂ) + Complex.I * (groupOmega n i j : ℂ)).PosSemidef := by
  classical
  obtain ⟨f,hf,hft,he⟩ := positive_gram_expansion ρ.density.2.1 (sum_reDiag ρ.density.1)
  let R : NuclearExpansion ρ.coefficients := ⟨f,f,hf,he⟩
  have hN : (∑' k, ‖f k‖ * ‖f k‖) = 1 := hft.trans ρ.density.2.2.2
  have hInv (a : Fin n → ℂ) (x : Hilbert (Occupation (Fin n))) : W a (W (-a) x) = x := by
    rw [hMul,displacementPhase_opposite,add_neg_cancel,hzero,one_smul]
    rfl
  have htest (u : GroupPhase n → ℝ) :
      (∑' k, inner ℂ (f k) (W (groupAmp u) (f k))) =
        Complex.exp (-(1 / 4 : ℂ) * ((u ⬝ᵥ (V *ᵥ u) : ℝ) : ℂ) + Complex.I * ((m ⬝ᵥ u : ℝ) : ℂ)) := by
    have hw := (BosonicLearn.effect_trace_pairing _ (W (groupAmp u)).toContinuousLinearMap
      (hAct (groupAmp u)) ρ.coefficients R).2.2.2
    have hh' : oscillatorCharacteristic ρ.coefficients (groupedProbe u) =
        matrixPairing (productDisplacement (groupAmp u)) ρ.coefficients := by
      unfold oscillatorCharacteristic
      rw [← grouped_productDisplacement]
      exact matrixPairing_reverse _ _ (W (groupAmp u)) (W (-(groupAmp u)))
        (hAct _) (hAct _) (hStar _) (hInv _) ρ.density.1
    exact hw.symm.trans (hh'.symm.trans (hχ u))
  let phase (u : GroupPhase n → ℝ) : ℂ :=
    Complex.exp (-Complex.I * ((m ⬝ᵥ u : ℝ) : ℂ))
  have hnorm (u : GroupPhase n → ℝ) : ‖phase u‖ = 1 := by simp [phase,Complex.norm_exp,Complex.mul_re]
  have hCancel (u : GroupPhase n → ℝ) : phase u *
      (∑' k, inner ℂ (f k) (W (groupAmp u) (f k))) =
      Complex.exp (-(1 / 4 : ℂ) * ((u ⬝ᵥ (V *ᵥ u) : ℝ) : ℂ)) := by
    rw [htest]
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    ring
  have hPhaseSub (u v : GroupPhase n → ℝ) : star (phase u) * phase v = phase (v - u) := by
    unfold phase
    rw [Complex.star_def,← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    rw [dotProduct_sub]
    simp only [map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_sub]
    ring
  apply uncertainty_from_gaussian_difference_gram V (groupOmega n)
  intro t ht
  let r : ℝ := Real.sqrt t
  let e (i : GroupPhase n) : GroupPhase n → ℝ := Pi.single i r
  let U (i : GroupPhase n) : Hilbert (Occupation (Fin n)) →ₗᵢ[ℂ] Hilbert (Occupation (Fin n)) :=
    { toLinearMap := phase (e i) • (W (groupAmp (e i))).toLinearMap
      norm_map' := fun v => by
        change ‖phase (e i) • W (groupAmp (e i)) v‖ = ‖v‖
        rw [norm_smul,hnorm,LinearIsometry.norm_map,one_mul] }
  have hr : r * r = t := Real.mul_self_sqrt ht.le
  have hsym (i j) : V j i = V i j := congrFun (congrFun hSym i) j
  refine gaussian_difference_gram_positive V (groupOmega n) t f U hf hN ?_ ?_
  · intro i
    change (∑' k, inner ℂ (f k) (phase (e i) • W (groupAmp (e i)) (f k))) = _
    simp only [inner_smul_right,tsum_mul_left,hCancel]
    change Complex.exp (-(1/4 : ℂ) * ((Pi.single i r ⬝ᵥ (V *ᵥ Pi.single i r) : ℝ) : ℂ)) = _
    rw [quadratic_single_pair V r r i i,show r * V i i * r = t * V i i by
      calc
        _ = (r * r) * V i i := by ring
        _ = _ := by rw [hr]]
    congr 1
    push_cast
    ring
  · intro i j
    let a := groupAmp (e i)
    let b := groupAmp (e j)
    have hrel (k : ℕ) : inner ℂ (U i (f k)) (U j (f k)) =
        displacementPhase (-a) b * (phase (e j - e i) * inner ℂ (f k) (W (groupAmp (e j - e i)) (f k))) := by
      change inner ℂ (phase (e i) • W a (f k)) (phase (e j) • W b (f k)) = _
      rw [inner_smul_left,inner_smul_right,← mul_assoc]
      change star (phase (e i)) * phase (e j) * inner ℂ (W a (f k)) (W b (f k)) = _
      rw [hPhaseSub]
      have hleft : W (-a) (W a (f k)) = f k := by simpa only [neg_neg] using hInv (-a) (f k)
      have heq : -a + b = groupAmp (e j - e i) := by
        rw [sub_eq_add_neg,groupAmp_add,groupAmp_neg]
        exact add_comm _ _
      have hl : inner ℂ (W a (f k)) (W b (f k)) =
          displacementPhase (-a) b * inner ℂ (f k) (W (groupAmp (e j - e i)) (f k)) := calc
        _ = inner ℂ (W (-a) (W a (f k))) (W (-a) (W b (f k))) := ((W (-a)).inner_map_map _ _).symm
        _ = _ := by rw [hleft,hMul,heq,inner_smul_right]
      rw [hl]
      ring
    simp_rw [hrel,tsum_mul_left,hCancel]
    have hphase : displacementPhase (-a) b = Complex.exp ((t : ℂ) *
        (Complex.I * (groupOmega n i j : ℂ) / 2)) := by
      rw [show -a = groupAmp (-e i) from (groupAmp_neg _).symm, show b = groupAmp (e j) from rfl,groupPhase_formula]
      rw [neg_dotProduct,quadratic_single_pair (groupOmega n) r r i j]
      congr 1
      push_cast
      rw [show ((t : ℝ) : ℂ) = (r : ℂ) * (r : ℂ) from by exact_mod_cast hr.symm]
      ring
    have hquad : (e j - e i) ⬝ᵥ (V *ᵥ (e j - e i)) = t * (V i i + V j j - 2 * V i j) := by
      rw [Matrix.mulVec_sub,dotProduct_sub,sub_dotProduct,sub_dotProduct]
      simp only [e,quadratic_single_pair, hsym]
      calc
        _ = (r * r) * (V i i + V j j - 2 * V i j) := by ring
        _ = _ := by rw [hr]
    rw [hphase,hquad,← Complex.exp_add]
    congr 1
    push_cast
    ring

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ComplexOrder
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity)
open QAlgorithms.Papers.Independent.Support50.P14
  (OscillatorKernel oscillatorCharacteristic oscillatorWeylKernel)

namespace GaussRepeaterNoGo.BranchVerification

private def groupedPhaseEquiv (n : ℕ) : GroupPhase n ≃ Fin n × Fin 2 where
  toFun := Sum.elim (fun i => (i,0)) (fun i => (i,1))
  invFun := fun a => if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1
  left_inv := fun t => by cases t <;> rfl
  right_inv := fun ⟨i,j⟩ => by fin_cases j <;> rfl

private theorem grouped_covariance_diagonal_positive {n : ℕ}
    (V : Matrix (GroupPhase n) (GroupPhase n) ℝ)
    (hV : (show Matrix (GroupPhase n) (GroupPhase n) ℂ from
      fun i j => (V i j : ℂ) + Complex.I * (groupOmega n i j : ℂ)).PosSemidef) :
    ∀ i, 0 < V i i := by
  let M : Matrix (GroupPhase n) (GroupPhase n) ℂ :=
    fun i j => (V i j : ℂ) + Complex.I * (groupOmega n i j : ℂ)
  have hp : IsPosOp M := posSemidef_finite_quad hV
  intro i
  have hd (a b) : (M a b).re = V a b := by simp [M,Complex.add_re,Complex.mul_re]
  have hi (a b) : (M a b).im = groupOmega n a b := by simp [M,Complex.add_im,Complex.mul_im]
  have hh := posOp_diag_nonneg hp i
  rw [hd] at hh
  by_contra h
  have h0 : V i i = 0 := le_antisymm (not_lt.mp h) hh
  let other : GroupPhase n → GroupPhase n := Sum.elim Sum.inr Sum.inl
  have he := entry_sq_le_diag hp i (other i)
  rw [hd,hd,h0,zero_mul] at he
  have hz : M i (other i) = 0 := norm_eq_zero.mp (by nlinarith)
  have hIm := congrArg Complex.im hz
  rw [hi,Complex.zero_im] at hIm
  cases i <;> simpa [other,groupOmega] using hIm

private theorem gaussian_probe_reindex_quadratic {I J : Type} [Fintype I] [Fintype J]
    (e : J ≃ I) (V : Matrix I I ℝ) (z : J → ℝ) :
    (z ∘ e.symm) ⬝ᵥ (V *ᵥ (z ∘ e.symm)) = z ⬝ᵥ ((V.submatrix e e) *ᵥ z) := by
  simp only [dotProduct,Matrix.mulVec,Function.comp_apply,Matrix.submatrix_apply]
  rw [← e.sum_comp (fun i => z (e.symm i) * (∑ j, V i j * z (e.symm j)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e.symm_apply_apply, ← e.sum_comp (fun j => V (e i) j * z (e.symm j))]
  simp

private theorem gaussian_probe_reindex_dot {I J : Type} [Fintype I] [Fintype J]
    (e : J ≃ I) (m : I → ℝ) (z : J → ℝ) : m ⬝ᵥ (z ∘ e.symm) = (m ∘ e) ⬝ᵥ z := by
  unfold dotProduct
  rw [← e.sum_comp (fun i => m i * (z ∘ e.symm) i)]
  simp

/-- The standard symplectic form with the positions and momenta interleaved. -/
def interleavedOmega (I : Type) [DecidableEq I] :
    Matrix (I × Fin 2) (I × Fin 2) ℝ :=
  fun a b => if a.1 = b.1 then
    (if a.2 = 0 ∧ b.2 = 1 then 1 else if a.2 = 1 ∧ b.2 = 0 then -1 else 0) else 0

/-- The Gaussian characteristic law of a genuine density implies the
uncertainty inequality in arbitrary interleaved mode coordinates. -/
theorem gaussian_characteristic_physical_matrix {I : Type} [Fintype I] [DecidableEq I]
    (hGrouped : ∀ {n : ℕ} (ρ : State (Occupation (Fin n)))
      (V : Matrix (GroupPhase n) (GroupPhase n) ℝ) (hSym : V.transpose = V)
      (m : GroupPhase n → ℝ),
      (∀ t : GroupPhase n → ℝ, oscillatorCharacteristic ρ.coefficients (groupedProbe t) =
        Complex.exp (-(1/4 : ℂ) * ((t ⬝ᵥ (V *ᵥ t) : ℝ) : ℂ) + Complex.I * ((m ⬝ᵥ t : ℝ) : ℂ))) →
      (show Matrix (GroupPhase n) (GroupPhase n) ℂ from
        fun i j => (V i j : ℂ) + Complex.I * (groupOmega n i j : ℂ)).PosSemidef)
    (ρ : State (Occupation I)) (V : Matrix (I × Fin 2) (I × Fin 2) ℝ)
    (hV : V.transpose = V) (m : I × Fin 2 → ℝ)
    (hχ : ∀ z, oscillatorCharacteristic ρ.coefficients z =
      Complex.exp (-(1/4 : ℂ) * ((z ⬝ᵥ (V *ᵥ z) : ℝ) : ℂ) + Complex.I * ((m ⬝ᵥ z : ℝ) : ℂ))) :
    (show Matrix (I × Fin 2) (I × Fin 2) ℂ from fun i j =>
      (V i j : ℂ) + Complex.I * (interleavedOmega I i j : ℂ)).PosSemidef := by
  classical
  let n := Fintype.card I
  let e : Fin n ≃ I := (Fintype.equivFin I).symm
  let eOcc : Occupation (Fin n) ≃ Occupation I := Equiv.arrowCongr e (Equiv.refl ℕ)
  let ePhase : GroupPhase n ≃ I × Fin 2 := (groupedPhaseEquiv n).trans (Equiv.prodCongr e (Equiv.refl (Fin 2)))
  let X := ρ.coefficients
  let X' := X.submatrix eOcc eOcc
  have hXd : IsDensity X' := ⟨traceClass_corner ρ.density.1 eOcc eOcc eOcc.injective eOcc.injective,
    posSemidef_finite_quad ((finite_quad_posSemidef ρ.density.2.1).submatrix eOcc),
    eOcc.summable_iff.mpr ρ.density.2.2.1, (eOcc.tsum_eq (fun i => (X i i).re)).trans ρ.density.2.2.2⟩
  let V' := V.submatrix ePhase ePhase
  have hV' : V'.transpose = V' := by
    change (V.submatrix ePhase ePhase).transpose = _
    rw [Matrix.transpose_submatrix,hV]
  have hχ' (t : GroupPhase n → ℝ) : oscillatorCharacteristic X' (groupedProbe t) =
        Complex.exp (-(1/4 : ℂ) * ((t ⬝ᵥ (V' *ᵥ t) : ℝ) : ℂ) +
          Complex.I * ((((m ∘ ePhase) ⬝ᵥ t) : ℝ) : ℂ)) := by
    let z : I × Fin 2 → ℝ := t ∘ ePhase.symm
    have hz (i : Fin n) (k : Fin 2) : z (e i,k) = groupedProbe t (i,k) := by
      fin_cases k <;>
        simp [z,Function.comp_def,ePhase,groupedPhaseEquiv,groupedProbe]
    have hW (u v : Occupation (Fin n)) : oscillatorWeylKernel (groupedProbe t) u v =
        oscillatorWeylKernel z (eOcc u) (eOcc v) := by
      unfold oscillatorWeylKernel
      rw [← e.prod_comp (fun a => _)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hz i 0,hz i 1]
      simp [eOcc,Equiv.arrowCongr_apply]
    have rr : oscillatorCharacteristic X' (groupedProbe t) =
        oscillatorCharacteristic X z := by
      change (∑' u : Occupation (Fin n), ∑' v : Occupation (Fin n), X (eOcc u) (eOcc v) *
          oscillatorWeylKernel (groupedProbe t) v u) = _
      simp_rw [hW]
      change (∑' u : Occupation (Fin n), ∑' v : Occupation (Fin n), X (eOcc u) (eOcc v) *
          oscillatorWeylKernel z (eOcc v) (eOcc u)) =
        ∑' u : Occupation I, ∑' v : Occupation I, X u v * oscillatorWeylKernel z v u
      calc
        _ = ∑' u : Occupation (Fin n), ∑' v : Occupation I, X (eOcc u) v * oscillatorWeylKernel z v (eOcc u) :=
          tsum_congr (fun u => eOcc.tsum_eq (fun v => X (eOcc u) v * oscillatorWeylKernel z v (eOcc u)))
        _ = _ := eOcc.tsum_eq (fun u : Occupation I => ∑' v : Occupation I, X u v * oscillatorWeylKernel z v u)
    rw [rr,hχ]
    dsimp only [z,V']
    rw [gaussian_probe_reindex_quadratic,gaussian_probe_reindex_dot]
  have h := hGrouped ⟨X',hXd⟩ V' hV' (m ∘ ePhase) hχ'
  have hΩ (i j : GroupPhase n) : groupOmega n i j = interleavedOmega I (ePhase i) (ePhase j) := by
    cases i <;> cases j <;>
      simp [ePhase,groupedPhaseEquiv,groupOmega,interleavedOmega,Matrix.one_apply,e.injective.eq_iff]
    split <;> simp_all
  convert h.submatrix ePhase.symm using 1
  ext i j
  change (V i j : ℂ) + Complex.I * (interleavedOmega I i j : ℂ) =
    (V' (ePhase.symm i) (ePhase.symm j) : ℂ) + Complex.I * (groupOmega n (ePhase.symm i) (ePhase.symm j) : ℂ)
  rw [hΩ]
  simp [V',Matrix.submatrix_apply]

/-- The uncertainty matrix forces strictly positive coordinate variances. -/
theorem interleaved_physical_diagonal_positive {I : Type} [Fintype I] [DecidableEq I]
    (V : Matrix (I × Fin 2) (I × Fin 2) ℝ)
    (hV : (show Matrix (I × Fin 2) (I × Fin 2) ℂ from fun i j =>
      (V i j : ℂ) + Complex.I * (interleavedOmega I i j : ℂ)).PosSemidef) :
    ∀ i, 0 < V i i := by
  let M : Matrix (I × Fin 2) (I × Fin 2) ℂ :=
    fun i j => (V i j : ℂ) + Complex.I * (interleavedOmega I i j : ℂ)
  have hp : IsPosOp M := posSemidef_finite_quad hV
  intro i
  have hd (a b) : (M a b).re = V a b := by simp [M,Complex.add_re,Complex.mul_re]
  have hi (a b) : (M a b).im = interleavedOmega I a b := by simp [M,Complex.add_im,Complex.mul_im]
  have hh := posOp_diag_nonneg hp i
  rw [hd] at hh
  by_contra h
  have h0 : V i i = 0 := le_antisymm (not_lt.mp h) hh
  let other : I × Fin 2 := (i.1,if i.2 = 0 then 1 else 0)
  have he := entry_sq_le_diag hp i other
  rw [hd,hd,h0,zero_mul] at he
  have hz : M i other = 0 := norm_eq_zero.mp (by nlinarith)
  have hIm := congrArg Complex.im hz
  rw [hi,Complex.zero_im] at hIm
  rcases i with ⟨i,j⟩
  fin_cases j <;> simp [other,interleavedOmega] at hIm

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)

namespace GaussRepeaterNoGo.BranchVerification

private theorem displacement_star_product {I : Type} [Fintype I]
    (hStar : ∀ z u v, displacementMatrix (-z) u v = star (displacementMatrix z v u))
    (a : I → ℂ) (i j : Occupation I) :
    star (productDisplacement (-a) i j) = productDisplacement a j i := by
  unfold productDisplacement
  simp only [star_prod,Pi.neg_apply,hStar,star_star]

/-- Conditional Gaussian covariance matrices have physical uncertainty matrices because their normalized kernels are genuine densities. -/
theorem joint_gaussian_physical {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (hStar : ∀ z u v, displacementMatrix (-z) u v = star (displacementMatrix z v u))
    (hZero : ∀ u v, displacementMatrix 0 u v = if u = v then 1 else 0)
    (hMul : ∀ {n : ℕ} (a b : Fin n → ℂ) (u v : Occupation (Fin n)),
      HasSum (fun w => productDisplacement a u w * productDisplacement b w v)
        (∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2) *
          displacementMatrix (a j + b j) (u j) (v j)))
    {X : Matrix (Occupation I × Occupation A) (Occupation I × Occupation A) ℂ}
    (hX : JointGaussianData X) :
    (show Matrix (JointQuadrature I A) (JointQuadrature I A) ℂ from fun i j =>
      (hX.covariance i j : ℂ) + Complex.I * (interleavedOmega (I ⊕ A) i j : ℂ)).PosSemidef := by
  classical
  let e := Equiv.sumArrowEquivProdArrow I A ℕ
  let M := joinedKernel hX.state.coefficients
  have hM : QAlgorithms.Papers.Independent.Dependency50.P33.IsDensity M := by
    change QAlgorithms.Papers.Independent.Dependency50.P33.IsDensity (hX.state.coefficients.submatrix e e)
    refine ⟨traceClass_corner hX.state.density.1 e e e.injective e.injective,
      posSemidef_finite_quad ((finite_quad_posSemidef hX.state.density.2.1).submatrix e),
      e.summable_iff.mpr hX.state.density.2.2.1, ?_⟩
    exact (e.tsum_eq (fun i => (hX.state.coefficients i i).re)).trans hX.state.density.2.2.2
  apply gaussian_characteristic_physical_matrix _ (⟨M,hM⟩ : State (Occupation (I ⊕ A)))
    hX.covariance hX.symmetric hX.mean hX.profile
  intro n ρ V hV m hρ
  obtain ⟨W,hW,hW0,hWW⟩ := product_displacement_weyl_action_core (I := Fin n) hStar hZero hMul
  exact physical_covariance_of_gaussian_characteristic W hW hW0 hWW
    (displacement_star_product hStar) ρ V hV m hρ

theorem joint_gaussian_variance_positive {I A : Type} [Fintype I] [Fintype A]
    (hStar : ∀ z u v, displacementMatrix (-z) u v = star (displacementMatrix z v u))
    (hZero : ∀ u v, displacementMatrix 0 u v = if u = v then 1 else 0)
    (hMul : ∀ {n : ℕ} (a b : Fin n → ℂ) (u v : Occupation (Fin n)),
      HasSum (fun w => productDisplacement a u w * productDisplacement b w v)
        (∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2) *
          displacementMatrix (a j + b j) (u j) (v j)))
    {X : Matrix (Occupation I × Occupation A) (Occupation I × Occupation A) ℂ}
    (hX : JointGaussianData X) (a : JointQuadrature I A) :
    0 < hX.covariance a a := by
  classical
  exact interleaved_physical_diagonal_positive hX.covariance
    (joint_gaussian_physical hStar hZero hMul hX) a

end GaussRepeaterNoGo.BranchVerification

open scoped ENNReal ComplexOrder
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClass State rankOne)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace GaussRepeaterNoGo.BranchVerification

def equalOccupation (m : ℕ) : Occupation (Fin 2) := fun _ => m

private theorem equalOccupation_injective : Function.Injective equalOccupation :=
  fun _ _ h => congrFun h 0

private theorem equalOccupation_mem {u : Occupation (Fin 2)} :
    u ∈ Set.range equalOccupation ↔ u 0 = u 1 := by
  constructor
  · rintro ⟨m,rfl⟩
    rfl
  · intro h
    refine ⟨u 0,?_⟩
    funext j
    fin_cases j <;> simp [equalOccupation,h]

theorem sum_equalOccupation {R : Type} [AddCommMonoid R] [TopologicalSpace R]
    {f : Occupation (Fin 2) → R} {a : R}
    (hzero : ∀ u, u 0 ≠ u 1 → f u = 0) (hs : HasSum (fun m => f (equalOccupation m)) a) :
    HasSum f a := by
  exact (equalOccupation_injective.hasSum_iff (fun u hu => hzero u (mt equalOccupation_mem.mpr hu))).mp hs

/-- Normalized Schmidt amplitudes of the two-mode squeezed probe in the occupation basis. -/
noncomputable def squeezedProbeCoeff (r : ℝ) (u : Occupation (Fin 2)) : ℂ :=
  if u 0 = u 1 then (Real.sqrt (1-r^2) * r ^ (u 0) : ℝ) else 0

private theorem squeezedProbeCoeff_hasSum (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    HasSum (fun u => ‖squeezedProbeCoeff r u‖^2) 1 := by
  have hr2 : r^2 < 1 := by nlinarith
  have hn : 1 - r^2 ≠ 0 := sub_ne_zero.mpr hr2.ne'
  apply sum_equalOccupation (fun u hu => by simp [squeezedProbeCoeff,hu])
  have h := (hasSum_geometric_of_lt_one (sq_nonneg r) hr2).mul_left (1-r^2)
  rw [mul_inv_cancel₀ hn] at h
  refine h.congr_fun fun m => ?_
  simp [squeezedProbeCoeff,equalOccupation,abs_of_nonneg hr, mul_pow,
    Real.sq_sqrt (sub_nonneg.mpr hr2.le), ← pow_mul, Nat.mul_comm]

private noncomputable def squeezedProbeVector (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) : Hilbert (Occupation (Fin 2)) :=
  ⟨squeezedProbeCoeff r, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    (by simpa using (squeezedProbeCoeff_hasSum r hr hr').summable)⟩

theorem pureTraceClass {J : Type} (v : Hilbert J) : IsTraceClass (rankOne v) := by
  let s (n : ℕ) := if n=0 then v else 0
  have hs : Summable (fun n => ‖s n‖ * ‖s n‖) := by
    apply (hasSum_ite_eq (0 : ℕ) (‖v‖ * ‖v‖)).summable.congr
    intro n
    by_cases hn : n = 0 <;> simp [s,hn]
  refine ⟨⟨s,s,hs,fun i j => ?_⟩⟩
  unfold rankOne
  symm
  rw [tsum_eq_single 0]
  · simp [s]
  · intro n hn
    simp [s,hn]

theorem purePositive {J : Type} (v : Hilbert J) : IsPosOp (rankOne v) := by
  intro s z
  have hg : (∑ i ∈ s, ∑ j ∈ s, star (z i) * rankOne v i j * z j) =
      (∑ i ∈ s, star (z i) * v i) * star (∑ i ∈ s, star (z i) * v i) := by
    rw [show star (∑ i ∈ s, star (z i) * v i) = ∑ i ∈ s, star (v i) * z i by
      simp only [star_sum,star_mul,star_star], Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold rankOne
    ring
  rw [hg, Complex.star_def, Complex.mul_conj]
  exact ⟨Complex.ofReal_im _, Complex.normSq_nonneg _⟩

/-- The diagonal Schmidt vector gives a genuine density on the full two-mode Fock basis. -/
noncomputable def squeezedProbeState (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) : State (Occupation (Fin 2)) := by
  let v := squeezedProbeVector r hr hr'
  have hdiagonal (u : Occupation (Fin 2)) : (rankOne v u u).re = ‖squeezedProbeCoeff r u‖^2 := by
    unfold rankOne
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    rfl
  have htr := (squeezedProbeCoeff_hasSum r hr hr').congr_fun hdiagonal
  exact ⟨rankOne v, pureTraceClass v, purePositive v, htr.summable, htr.tsum_eq⟩

/-- For positive squeezing parameter, every diagonal entry of the input marginal is strictly positive. -/
theorem squeezedProbe_marginal_faithful (r : ℝ) (hr : 0 < r) (hr' : r < 1) (m : ℕ) :
    (∑' j : ℕ, ((squeezedProbeState r hr.le hr').coefficients ![m,j] ![m,j]).re) =
      (1-r^2) * (r^2)^m ∧ 0 < (1-r^2) * (r^2)^m := by
  have hr2 : r^2 < 1 := by nlinarith
  refine ⟨?_,mul_pos (sub_pos.mpr hr2) (pow_pos (sq_pos_of_pos hr) _)⟩
  change (∑' j : ℕ, ((squeezedProbeCoeff r ![m,j]) * star (squeezedProbeCoeff r ![m,j])).re) = _
  rw [tsum_eq_single m]
  · have he : squeezedProbeCoeff r ![m,m] = ((Real.sqrt (1-r^2) * r^m : ℝ) : ℂ) := by simp [squeezedProbeCoeff]
    rw [he, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, ← pow_two,
      mul_pow, Real.sq_sqrt (sub_nonneg.mpr hr2.le), ← pow_mul, ← pow_mul, Nat.mul_comm m 2]
  · intro j hj
    simp [squeezedProbeCoeff, Ne.symm hj]

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ENNReal
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity rankOne)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel oscillatorCharacteristic oscillatorWeylKernel)

namespace GaussRepeaterNoGo.BranchVerification

private def PP (J R α : Type) [NormedField R] [Fintype α] : Prop :=
  ∀ (f : α → J → R) (s : α → R),
      (∀ i, Summable fun k => ‖f i k‖) → (∀ i, HasSum (f i) (s i)) →
      Summable (fun w : α → J => ‖∏ i, f i (w i)‖) ∧
      HasSum (fun w : α → J => ∏ i, f i (w i)) (∏ i, s i)

section

variable {J R : Type} [NormedField R] [CompleteSpace R]

private lemma PP_equiv (α β : Type) [Fintype α] [Fintype β] (e : α ≃ β) (ih : PP J R α) : PP J R β := by
  intro f s hn hs
  obtain ⟨h1, h2⟩ := ih (fun i => f (e i)) (fun i => s (e i)) (fun i => hn (e i))
    (fun i => hs (e i))
  let E : (β → J) ≃ (α → J) := Equiv.arrowCongr e.symm (Equiv.refl J)
  have hE : ∀ w : β → J, ∏ i, f (e i) (E w i) = ∏ j, f j (w j) := by
    intro w
    exact Equiv.prod_comp e (fun j => f j (w j))
  have hsE : ∏ i, s (e i) = ∏ j, s j := Equiv.prod_comp e s
  refine ⟨?_, ?_⟩
  · have := (Equiv.summable_iff E).mpr h1
    have hfun : ((fun w : α → J => ‖∏ i, f (e i) (w i)‖) ∘ E) =
        fun w : β → J => ‖∏ j, f j (w j)‖ := by
      funext w
      show ‖∏ i, f (e i) (E w i)‖ = _
      rw [hE]
    rw [hfun] at this
    exact this
  · have := (Equiv.hasSum_iff E).mpr h2
    have hfun : ((fun w : α → J => ∏ i, f (e i) (w i)) ∘ E) =
        fun w : β → J => ∏ j, f j (w j) := by
      funext w
      show ∏ i, f (e i) (E w i) = _
      rw [hE]
    rw [hfun, hsE] at this
    exact this

private lemma PP_empty [Nonempty J] : PP J R PEmpty := by
  intro f s _ _
  have h := hasSum_unique (fun w : PEmpty → J => ∏ i, f i (w i))
  have hn := hasSum_unique (fun w : PEmpty → J => ‖∏ i, f i (w i)‖)
  refine ⟨hn.summable, ?_⟩
  convert h using 1
  simp

private lemma PP_option (α : Type) [Fintype α] (ih : PP J R α) : PP J R (Option α) := by
  intro f s hn hs
  obtain ⟨h1, h2⟩ := ih (fun i => f (some i)) (fun i => s (some i)) (fun i => hn (some i))
    (fun i => hs (some i))
  let E : (Option α → J) ≃ J × (α → J) := Equiv.piOptionEquivProd (β := fun _ => J)
  have hmulN : Summable fun x : J × (α → J) => ‖f none x.1 * ∏ i, f (some i) (x.2 i)‖ :=
    Summable.mul_norm (f := f none) (g := fun w : α → J => ∏ i, f (some i) (w i)) (hn none) h1
  have hmulS : Summable fun x : J × (α → J) => f none x.1 * ∏ i, f (some i) (x.2 i) :=
    hmulN.of_norm
  have hmul : HasSum (fun x : J × (α → J) => f none x.1 * ∏ i, f (some i) (x.2 i))
      (s none * ∏ i, s (some i)) :=
    HasSum.mul (f := f none) (g := fun w : α → J => ∏ i, f (some i) (w i)) (hs none) h2 hmulS
  have hEw : ∀ w : Option α → J, E w = (w none, fun i => w (some i)) := fun w => rfl
  refine ⟨?_, ?_⟩
  · have h3 := (Equiv.summable_iff E).mpr hmulN
    have hfun : ((fun x : J × (α → J) => ‖f none x.1 * ∏ i, f (some i) (x.2 i)‖) ∘ E) =
        fun w : Option α → J => ‖∏ j, f j (w j)‖ := by
      funext w
      rw [Function.comp_apply, hEw, Fintype.prod_option (fun j => f j (w j))]
    rw [hfun] at h3
    exact h3
  · have h3 := (Equiv.hasSum_iff E).mpr hmul
    have hfun : ((fun x : J × (α → J) => f none x.1 * ∏ i, f (some i) (x.2 i)) ∘ E) =
        fun w : Option α → J => ∏ j, f j (w j) := by
      funext w
      rw [Function.comp_apply, hEw, Fintype.prod_option (fun j => f j (w j))]
    rw [hfun, ← Fintype.prod_option s] at h3
    exact h3

private lemma hasSum_pi_prod (I : Type) [Fintype I] [Nonempty J] : PP J R I := by
  refine Fintype.induction_empty_option (P := fun (α : Type) [Fintype α] => PP J R α) ?_ ?_ ?_ I
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact PP_equiv α β e ih
  · exact PP_empty
  · intro α _ ih
    exact PP_option α ih


end

def pairingOccupations (I : Type) :
    Occupation I × Occupation I ≃ (I → Occupation (Fin 2)) where
  toFun p i := ![p.1 i,p.2 i]
  invFun q := (fun i => q i 0,fun i => q i 1)
  left_inv p := by rcases p with ⟨u,v⟩; rfl
  right_inv q := by funext i j; fin_cases j <;> rfl

private noncomputable def multiProbeCoeff {I : Type} [Fintype I] (r : ℝ)
    (u : Occupation I × Occupation I) : ℂ :=
  ∏ i, squeezedProbeCoeff r (pairingOccupations I u i)

private theorem multiProbeCoeff_hasSum {I : Type} [Fintype I]
    (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    HasSum (fun u : Occupation I × Occupation I => ‖multiProbeCoeff r u‖^2) 1 := by
  let f := fun u : Occupation (Fin 2) => ‖squeezedProbeCoeff r u‖^2
  let ρ := squeezedProbeState r hr hr'
  have hρ := ρ.density.2.2.1.hasSum
  rw [ρ.density.2.2.2] at hρ
  have hf : HasSum f 1 := hρ.congr_fun fun u => by
    change ‖squeezedProbeCoeff r u‖^2 = (squeezedProbeCoeff r u * star (squeezedProbeCoeff r u)).re
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  have h := (hasSum_pi_prod (J := Occupation (Fin 2)) (R := ℝ) I
    (fun _ => f) (fun _ => 1) (fun _ => hf.summable.norm) (fun _ => hf)).2
  have h' := (pairingOccupations I).hasSum_iff.mpr h
  rw [Finset.prod_const_one] at h'
  refine h'.congr_fun fun u => ?_
  simp [multiProbeCoeff,f,norm_prod,Finset.prod_pow]

/-- A tensor product of faithful squeezed pairs is a density on the full
tensor product of the input and reference Fock spaces. -/
noncomputable def multimodeSqueezedProbe {I : Type} [Fintype I]
    (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) : State (Occupation I × Occupation I) := by
  let v : Hilbert (Occupation I × Occupation I) :=
    ⟨multiProbeCoeff r,(memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
      (by simpa using (multiProbeCoeff_hasSum (I := I) r hr hr').summable)⟩
  have hd (u : Occupation I × Occupation I) : (rankOne v u u).re = ‖multiProbeCoeff r u‖^2 := by
    unfold rankOne
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  have ht := (multiProbeCoeff_hasSum (I := I) r hr hr').congr_fun hd
  exact ⟨rankOne v,pureTraceClass v,purePositive v,ht.summable,ht.tsum_eq⟩

theorem multimodeSqueezedProbe_entries {I : Type} [Fintype I]
    (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) (u v : Occupation I × Occupation I) :
    (multimodeSqueezedProbe r hr hr').coefficients u v =
      ∏ i, (squeezedProbeState r hr hr').coefficients
        (pairingOccupations I u i) (pairingOccupations I v i) := by
  change multiProbeCoeff r u * star (multiProbeCoeff r v) = _
  rw [multiProbeCoeff,multiProbeCoeff,star_prod,← Finset.prod_mul_distrib]
  rfl

def extractPairProbe {I : Type} (ξ : (I ⊕ I) × Fin 2 → ℝ) (i : I) :
    Fin 2 × Fin 2 → ℝ := fun a => if a.1 = 0 then ξ (Sum.inl i,a.2) else ξ (Sum.inr i,a.2)

private theorem multimode_weyl_product {I : Type} [Fintype I]
    (ξ : (I ⊕ I) × Fin 2 → ℝ) (u v : Occupation (I ⊕ I)) :
    oscillatorWeylKernel ξ u v =
      ∏ i, oscillatorWeylKernel (extractPairProbe ξ i)
        (pairingOccupations I (Equiv.sumArrowEquivProdArrow I I ℕ u) i)
        (pairingOccupations I (Equiv.sumArrowEquivProdArrow I I ℕ v) i) := by
  unfold oscillatorWeylKernel
  rw [Fintype.prod_sum_type,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp [Fin.prod_univ_two,extractPairProbe,pairingOccupations]

/-- The multimode probe characteristic is the product of the two-mode
characteristics evaluated at each matching input and reference mode. -/
theorem multimodeSqueezedProbe_characteristic {I : Type} [Fintype I]
    (W : WeylKernelAction (I ⊕ I)) (W₂ : WeylKernelAction (Fin 2))
    (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) (ξ : (I ⊕ I) × Fin 2 → ℝ) :
    let e := Equiv.sumArrowEquivProdArrow I I ℕ
    oscillatorCharacteristic ((multimodeSqueezedProbe r hr hr').coefficients.submatrix e e) ξ =
      ∏ i, oscillatorCharacteristic (squeezedProbeState r hr hr').coefficients (extractPairProbe ξ i) := by
  dsimp only
  let e := Equiv.sumArrowEquivProdArrow I I ℕ
  let X := (multimodeSqueezedProbe (I := I) r hr hr').coefficients
  let ρ := squeezedProbeState r hr hr'
  let a := fun i => extractPairProbe ξ i
  let f (i : I) (u v : Occupation (Fin 2)) :=
    oscillatorWeylKernel (a i) u v * ρ.coefficients v u
  have hX := (multimodeSqueezedProbe (I := I) r hr hr').density.1
  rw [oscillator_pairing_eq W ξ (traceClass_corner hX e e e.injective e.injective)]
  change matrixPairing (oscillatorWeylKernel ξ) (X.submatrix e e) =
    ∏ i, oscillatorCharacteristic ρ.coefficients (a i)
  have hR (i : I) : oscillatorCharacteristic ρ.coefficients (a i) =
      matrixPairing (oscillatorWeylKernel (a i)) ρ.coefficients :=
    oscillator_pairing_eq W₂ (a i) ρ.density.1
  simp_rw [hR]
  have hs (i : I) := matrixPairing_summable _ _ (W₂.row (a i)) ρ.density.1
  let q := e.trans (pairingOccupations I)
  have he (u v : Occupation (I ⊕ I)) :
      oscillatorWeylKernel ξ u v * X (e v) (e u) = ∏ i, f i (q u i) (q v i) := by
    have hentry : X (e v) (e u) =
        ∏ j, ρ.coefficients (pairingOccupations I (e v) j) (pairingOccupations I (e u) j) :=
      multimodeSqueezedProbe_entries r hr hr' (e v) (e u)
    rw [hentry,multimode_weyl_product,← Finset.prod_mul_distrib]
    rfl
  change matrixPairing (oscillatorWeylKernel ξ) (X.submatrix e e) =
    ∏ i, matrixPairing (oscillatorWeylKernel (a i)) ρ.coefficients
  unfold matrixPairing
  simp_rw [Matrix.submatrix_apply,he]
  have hi (u : Occupation (I ⊕ I)) :
      (∑' v, ∏ i, f i (q u i) (q v i)) = ∏ i, ∑' v, f i (q u i) v := by
    rw [q.tsum_eq (fun v => ∏ i, f i (q u i) (v i))]
    exact (hasSum_pi_prod (J := Occupation (Fin 2)) (R := ℂ) I _
      _ (fun i => ((hs i).1 (q u i)).norm) (fun i => ((hs i).1 (q u i)).hasSum)).2.tsum_eq
  simp_rw [hi]
  rw [q.tsum_eq (fun u => ∏ i, ∑' v, f i (u i) v)]
  exact (hasSum_pi_prod (J := Occupation (Fin 2)) (R := ℂ) I _
    _ (fun i => (hs i).2.norm) (fun i => (hs i).2.hasSum)).2.tsum_eq

end GaussRepeaterNoGo.BranchVerification

open Matrix
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Support50.P14 (oscillatorCharacteristic)

namespace GaussRepeaterNoGo.BranchVerification

noncomputable def standardSqueezedBlock (I : Type) [DecidableEq I] :
    Matrix (I × Fin 2) (I × Fin 2) ℝ :=
  (4/3 : ℝ) • Matrix.diagonal (fun a => if a.2 = 0 then 1 else -1)

/-- Covariance of a product of matching pairs with Schmidt parameter one half. -/
noncomputable def standardSqueezedCovariance (I : Type) [DecidableEq I] :
    Matrix ((I ⊕ I) × Fin 2) ((I ⊕ I) × Fin 2) ℝ :=
  fun a b => match a.1,b.1 with
  | Sum.inl i, Sum.inl j => ((5/3 : ℝ) • (1 : Matrix (I × Fin 2) (I × Fin 2) ℝ)) (i,a.2) (j,b.2)
  | Sum.inr i, Sum.inr j => ((5/3 : ℝ) • (1 : Matrix (I × Fin 2) (I × Fin 2) ℝ)) (i,a.2) (j,b.2)
  | Sum.inl i, Sum.inr j => standardSqueezedBlock I (i,a.2) (j,b.2)
  | Sum.inr i, Sum.inl j => standardSqueezedBlock I (i,a.2) (j,b.2)

theorem standardSqueezedCovariance_symmetric (I : Type) [DecidableEq I] :
    (standardSqueezedCovariance I).transpose = standardSqueezedCovariance I := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.transpose_apply]
  rcases i with i | i <;> rcases j with j | j <;>
    by_cases h : (i,a) = (j,b)
  all_goals first
    | obtain ⟨hi,ha⟩ := Prod.mk.inj h; subst j; subst b; rfl
    | simp [standardSqueezedCovariance,standardSqueezedBlock,Matrix.one_apply,Matrix.diagonal_apply,h,Ne.symm h]

private noncomputable def standardPairQuadratic {I : Type} (ξ : (I ⊕ I) × Fin 2 → ℝ) (i : I) : ℝ :=
  (5/3 : ℝ) * (ξ (Sum.inl i,0)^2 + ξ (Sum.inl i,1)^2 +
    ξ (Sum.inr i,0)^2 + ξ (Sum.inr i,1)^2) +
  (8/3 : ℝ) * (ξ (Sum.inl i,0) * ξ (Sum.inr i,0) - ξ (Sum.inl i,1) * ξ (Sum.inr i,1))

private theorem standardSqueezedCovariance_mulVec {I : Type} [Fintype I] [DecidableEq I]
    (ξ : (I ⊕ I) × Fin 2 → ℝ) (i : I) (a : Fin 2) :
    let c : ℝ := if a = 0 then (4/3 : ℝ) else -(4/3 : ℝ)
    ((standardSqueezedCovariance I *ᵥ ξ) (Sum.inl i,a) =
      (5/3 : ℝ) * ξ (Sum.inl i,a) + c * ξ (Sum.inr i,a)) ∧
    ((standardSqueezedCovariance I *ᵥ ξ) (Sum.inr i,a) =
      (5/3 : ℝ) * ξ (Sum.inr i,a) + c * ξ (Sum.inl i,a)) := by
  classical
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_sum_type,
    standardSqueezedCovariance,standardSqueezedBlock]
  simp [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Matrix.diagonal_apply, Prod.mk.injEq,
    Finset.sum_ite_eq',ite_mul,Finset.sum_ite_eq,mul_ite]
  fin_cases a <;> simp [add_comm]

private theorem standardSqueezedCovariance_quadratic {I : Type} [Fintype I] [DecidableEq I]
    (ξ : (I ⊕ I) × Fin 2 → ℝ) :
    ξ ⬝ᵥ (standardSqueezedCovariance I *ᵥ ξ) = ∑ i, standardPairQuadratic ξ i := by
  unfold dotProduct
  simp only [Fintype.sum_prod_type,Fintype.sum_sum_type,Fin.sum_univ_two, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(standardSqueezedCovariance_mulVec ξ i 0).1,(standardSqueezedCovariance_mulVec ξ i 1).1,
    (standardSqueezedCovariance_mulVec ξ i 0).2,(standardSqueezedCovariance_mulVec ξ i 1).2]
  simp [standardPairQuadratic]
  ring

def StandardPairProbeLaw : Prop :=
∀ t : Fin 2 ⊕ Fin 2 → ℝ,
      oscillatorCharacteristic (squeezedProbeState (1/2) (by norm_num) (by norm_num)).coefficients
        (fun a : Fin 2 × Fin 2 => if a.2 = 0 then t (Sum.inl a.1) else t (Sum.inr a.1)) =
      Complex.exp ((-((1+((1/2 : ℝ)^2))*(t (Sum.inl 0)^2 + t (Sum.inl 1)^2 +
        t (Sum.inr 0)^2 + t (Sum.inr 1)^2) +
        4*(1/2 : ℝ)*(t (Sum.inl 0)*t (Sum.inl 1) - t (Sum.inr 0)*t (Sum.inr 1))) /
        (4*(1-((1/2 : ℝ)^2))) : ℝ) : ℂ)

/-- The standard faithful probe realizes the canonical two-mode squeezed
covariance on any finite family of input modes and their reference copies. -/
theorem standard_squeezed_probe_gaussian {I : Type} [Fintype I] [DecidableEq I]
    (W : WeylKernelAction (I ⊕ I)) (W₂ : WeylKernelAction (Fin 2))
    (hTwo : StandardPairProbeLaw) :
    ∀ ξ, oscillatorCharacteristic
      (joinedKernel (multimodeSqueezedProbe (I := I) (1/2) (by norm_num) (by norm_num)).coefficients) ξ =
      gaussianWeylProfile (standardSqueezedCovariance I) 0 ξ := by
  intro ξ
  rw [joinedKernel,multimodeSqueezedProbe_characteristic W W₂]
  have h (i : I) : oscillatorCharacteristic
      (squeezedProbeState (1/2) (by norm_num) (by norm_num)).coefficients (extractPairProbe ξ i) =
      Complex.exp (-(1/4 : ℂ) * (standardPairQuadratic ξ i : ℂ)) := by
    let z := extractPairProbe ξ i
    let t : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (fun a => z (a,0)) (fun a => z (a,1))
    have he : (fun a : Fin 2 × Fin 2 => if a.2 = 0 then t (Sum.inl a.1) else t (Sum.inr a.1)) = z := by
      funext ⟨a,b⟩
      fin_cases b <;> rfl
    have ht := hTwo t
    rw [he] at ht
    rw [ht]
    congr 1
    simp [t,z,extractPairProbe,standardPairQuadratic]
    push_cast
    ring
  simp_rw [h]
  rw [← Complex.exp_sum]
  unfold gaussianWeylProfile
  simp only [zero_dotProduct,Complex.ofReal_zero,mul_zero,add_zero,
    standardSqueezedCovariance_quadratic,Complex.ofReal_sum,Finset.mul_sum]

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ComplexOrder

namespace GaussRepeaterNoGo.BranchVerification

/-- The Schur complement of a faithful squeezed probe gives exactly the
Gaussian complete-positivity noise condition. Here K is the input symplectic
form multiplied by i, and Z implements phase-space time reversal. -/
theorem gaussian_noise_from_squeezed_probe {I O : Type} [Fintype I] [Fintype O] [DecidableEq I]
    (X : Matrix O I ℂ) (Y L : Matrix O O ℂ) (K Z : Matrix I I ℂ) (c s : ℝ)
    (hs : s ≠ 0) (hc : c ^ 2 - 1 = s ^ 2)
    (hK : K * K = 1) (hZ : Z * Zᴴ = 1) (hKZ : Z * K * Zᴴ = -K)
    (hD : (((c : ℂ) • 1 : Matrix I I ℂ) + K).PosDef)
    (h : (fromBlocks
      ((c : ℂ) • (X * Xᴴ) + Y + L)
      ((s : ℂ) • (X * Z))
      (((s : ℂ) • (X * Z))ᴴ)
      (((c : ℂ) • 1 : Matrix I I ℂ) + K)).PosSemidef) :
    (Y + L - X * K * Xᴴ).PosSemidef := by
  classical
  let D : Matrix I I ℂ := (c : ℂ) • 1 + K
  let E : Matrix I I ℂ := ((s : ℂ)^2)⁻¹ • ((c : ℂ) • 1 - K)
  let C : Matrix O I ℂ := (s : ℂ) • (X * Z)
  let P : Matrix O O ℂ := (c : ℂ) • (X * Xᴴ) + Y + L
  have hs' : (s : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs)
  have hc' : (c : ℂ)^2 - 1 = (s : ℂ)^2 := by exact_mod_cast hc
  have hDP : D.PosDef := hD
  letI : Invertible D := hDP.isUnit.invertible
  have hinv : D⁻¹ = E := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [D,E]
    rw [Matrix.mul_smul]
    have he : (((c : ℂ) • 1 : Matrix I I ℂ) + K) * (((c : ℂ) • 1 : Matrix I I ℂ) - K) =
        ((c : ℂ)^2 - 1) • (1 : Matrix I I ℂ) := by
      simp only [Matrix.add_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
        Matrix.mul_one, hK, smul_add, smul_smul, sub_smul, one_smul, pow_two]
      abel
    rw [he,hc',smul_smul,inv_mul_cancel₀ hs',one_smul]
  have hred : Z * (((c : ℂ) • 1 : Matrix I I ℂ) - K) * Zᴴ = (c : ℂ) • 1 + K := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hZ,hKZ]
    abel
  have hC : C * D⁻¹ * Cᴴ = (c : ℂ) • (X * Xᴴ) + X * K * Xᴴ := by
    rw [hinv]
    have hCt : Cᴴ = (s : ℂ) • (Zᴴ * Xᴴ) := by
      dsimp [C]
      simp
    rw [hCt]
    dsimp only [C,E]
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    have hcancel : (s : ℂ) * (((s : ℂ)^2)⁻¹ * (s : ℂ)) = 1 := by
      calc
        _ = ((s : ℂ)^2)⁻¹ * (s : ℂ)^2 := by ring
        _ = _ := inv_mul_cancel₀ hs'
    simp only [hcancel,one_smul]
    rw [show X * Z * (((c : ℂ) • 1 : Matrix I I ℂ) - K) * (Zᴴ * Xᴴ) =
      X * (Z * (((c : ℂ) • 1 : Matrix I I ℂ) - K) * Zᴴ) * Xᴴ by
        simp only [Matrix.mul_assoc],hred]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
  have hSchur := (Matrix.PosDef.fromBlocks₂₂ P C hDP).mp (show (fromBlocks P C Cᴴ D).PosSemidef from h)
  rw [hC] at hSchur
  have he : P - ((c : ℂ) • (X * Xᴴ) + X * K * Xᴴ) = Y + L - X * K * Xᴴ := by
    change ((c : ℂ) • (X * Xᴴ) + Y + L) - ((c : ℂ) • (X * Xᴴ) + X * K * Xᴴ) = _
    abel
  exact he ▸ hSchur

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ComplexOrder

namespace GaussRepeaterNoGo.BranchVerification

noncomputable def quantumForm (I : Type) [DecidableEq I] :
    Matrix (I × Fin 2) (I × Fin 2) ℂ :=
  fun i j => Complex.I * (interleavedOmega I i j : ℂ)

def modeParity (j : Fin 2) : ℂ := if j = 0 then 1 else -1

def timeReversal (I : Type) [DecidableEq I] :
    Matrix (I × Fin 2) (I × Fin 2) ℂ :=
  Matrix.diagonal (fun j => modeParity j.2)

theorem quantumForm_hermitian (I : Type) [DecidableEq I] : (quantumForm I)ᴴ = quantumForm I := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases a <;> fin_cases b <;>
    by_cases h : i = j <;> simp [quantumForm,interleavedOmega,Matrix.conjTranspose_apply,h,eq_comm]

private theorem quantumForm_square (I : Type) [Fintype I] [DecidableEq I] :
    quantumForm I * quantumForm I = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · rw [Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;>
      by_cases h : i = j <;> simp [quantumForm,interleavedOmega,Matrix.one_apply,h,eq_comm,Complex.I_mul_I]
  · intro x _ h
    rw [Fin.sum_univ_two]
    simp [quantumForm,interleavedOmega,h,Ne.symm h]
  · simp

theorem timeReversal_star (I : Type) [DecidableEq I] : (timeReversal I)ᴴ = timeReversal I := by
  rw [timeReversal,Matrix.diagonal_conjTranspose]
  congr 1
  funext ⟨i,a⟩
  fin_cases a <;> simp [modeParity]

private theorem timeReversal_square (I : Type) [Fintype I] [DecidableEq I] :
    timeReversal I * (timeReversal I)ᴴ = 1 := by
  rw [timeReversal_star,timeReversal,Matrix.diagonal_mul_diagonal]
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : (i,a) = (j,b)
  · obtain ⟨hi,hb⟩ := Prod.mk.inj h
    subst j
    subst b
    fin_cases a <;> simp [Matrix.diagonal_apply_eq,modeParity]
  · rw [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]

private theorem timeReversal_conjugates (I : Type) [Fintype I] [DecidableEq I] :
    timeReversal I * quantumForm I * (timeReversal I)ᴴ = -quantumForm I := by
  rw [timeReversal_star]
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [timeReversal,Matrix.mul_diagonal,Matrix.diagonal_mul]
  fin_cases a <;> fin_cases b <;>
    by_cases h : i = j <;> simp [quantumForm,interleavedOmega,modeParity,h]

private theorem squeezed_reference_posDef (I : Type) [Fintype I] [DecidableEq I] :
    (((5/3 : ℂ) • 1 : Matrix (I × Fin 2) (I × Fin 2) ℂ) + quantumForm I).PosDef := by
  let H : Matrix (I × Fin 2) (I × Fin 2) ℂ := 1 + quantumForm I
  have he : (1/2 : ℂ) • (Hᴴ * H) = H := by
    dsimp [H]
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_one,quantumForm_hermitian,
      Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,quantumForm_square]
    calc
      _ = (1/2 : ℂ) • ((2 : ℂ) • (1 + quantumForm I)) := by
        simp [two_smul]
        abel
      _ = _ := by rw [smul_smul,one_div_mul_cancel (by norm_num : (2 : ℂ) ≠ 0),one_smul]
  have hh : H.PosSemidef := he ▸ (posSemidef_conjTranspose_mul_self H).smul (by
    rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num]; exact Complex.zero_le_real.mpr (by norm_num) : 0 ≤ (1/2 : ℂ))
  have hi : (((2/3 : ℂ) • 1 : Matrix (I × Fin 2) (I × Fin 2) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (by rw [show (2/3 : ℂ) = ((2/3 : ℝ) : ℂ) by norm_num]; exact Complex.zero_lt_real.mpr (by norm_num) : 0 < (2/3 : ℂ))
  have eqn : (((5/3 : ℂ) • 1 : Matrix (I × Fin 2) (I × Fin 2) ℂ) + quantumForm I) =
      ((2/3 : ℂ) • 1 : Matrix (I × Fin 2) (I × Fin 2) ℂ) + H := by
    rw [show (5/3 : ℂ) = 2/3 + 1 by ring, add_smul,one_smul,add_assoc]
  rw [eqn]
  exact hi.add_posSemidef hh

/-- Testing complete positivity with a fixed faithful squeezed probe produces
the usual Gaussian noise inequality, in interleaved mode coordinates. -/
theorem gaussian_noise_of_standard_probe {I O : Type}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (X : Matrix (O × Fin 2) (I × Fin 2) ℂ) (Y : Matrix (O × Fin 2) (O × Fin 2) ℂ)
    (h : (fromBlocks
      ((5/3 : ℂ) • (X * Xᴴ) + Y + quantumForm O)
      ((4/3 : ℂ) • (X * timeReversal I))
      (((4/3 : ℂ) • (X * timeReversal I))ᴴ)
      (((5/3 : ℂ) • 1 : Matrix (I × Fin 2) (I × Fin 2) ℂ) + quantumForm I)).PosSemidef) :
    (Y + quantumForm O - X * quantumForm I * Xᴴ).PosSemidef := by
  have ht : (4/3 : ℝ) ≠ 0 := by norm_num
  have hc : (5/3 : ℝ)^2 - 1 = (4/3 : ℝ)^2 := by norm_num
  apply gaussian_noise_from_squeezed_probe X Y (quantumForm O) (quantumForm I)
    (timeReversal I) (5/3) (4/3) ht hc (quantumForm_square I) (timeReversal_square I)
    (timeReversal_conjugates I)
  · simpa using squeezed_reference_posDef I
  · simpa using h

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (tensorApply)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel)
open GaussEITomo (Omega)

namespace GaussRepeaterNoGo.BranchVerification

def joinPhaseEquiv (I J : Type) :
    ((I × Fin 2) ⊕ (J × Fin 2)) ≃ ((I ⊕ J) × Fin 2) where
  toFun := Sum.elim (fun a => (Sum.inl a.1,a.2)) (fun a => (Sum.inr a.1,a.2))
  invFun := fun a => Sum.elim (fun i => Sum.inl (i,a.2)) (fun j => Sum.inr (j,a.2)) a.1
  left_inv := by rintro (⟨_,_⟩ | ⟨_,_⟩) <;> rfl
  right_inv := by rintro ⟨i,k⟩; cases i <;> rfl

private theorem symplecticForm_split (I A : Type) [DecidableEq I] [DecidableEq A] :
    (quantumForm (I ⊕ A)).submatrix (joinPhaseEquiv I A) (joinPhaseEquiv I A) =
      fromBlocks (quantumForm I) 0 0 (quantumForm A) := by
  ext (a | a) (b | b) <;> try rfl
  all_goals
    rcases a with ⟨i,a⟩
    rcases b with ⟨j,b⟩
    fin_cases a <;> fin_cases b <;> simp [quantumForm,interleavedOmega,joinPhaseEquiv] <;> split_ifs <;> simp_all

private theorem map_referenceBlock_split {I O A : Type}
    (X : Matrix (O × Fin 2) (I × Fin 2) ℝ)
    (D : Matrix (A × Fin 2) (A × Fin 2) ℝ) :
    (cplx (referenceBlock X D)).submatrix (joinPhaseEquiv O A) (joinPhaseEquiv I A) =
      fromBlocks (cplx X) 0 0 (cplx D) := by
  ext (a | a) (b | b) <;> (first | rfl | simp [cplx,referenceBlock,joinPhaseEquiv])

private theorem cplx_as_ringhom {I O : Type} (A : Matrix I O ℝ) :
    cplx A = A.map Complex.ofRealHom := rfl

private theorem cplx_transpose_conjTranspose {I O : Type} (A : Matrix I O ℝ) :
    cplx A.transpose = (cplx A)ᴴ := by
  ext i j
  simp [cplx,Matrix.conjTranspose_apply,Complex.star_def]

private theorem cplx_one (I : Type) [DecidableEq I] : cplx (1 : Matrix I I ℝ) = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [cplx,Matrix.one_apply,hij]

private theorem cplx_zero (I J : Type) : cplx (0 : Matrix I J ℝ) = 0 := by
  ext i j
  simp [cplx]

private theorem gaussian_symmetric_noise {I O : Type} [Fintype I] [Fintype O]
    (X : Matrix (O × Fin 2) (I × Fin 2) ℝ) (Y : Matrix (O × Fin 2) (O × Fin 2) ℝ)
    (d : O × Fin 2 → ℝ) (T : OscillatorKernel I → OscillatorKernel O)
    (hT : IsGaussianChannel X Y d T) :
    IsGaussianChannel X ((1/2 : ℝ) • (Y + Y.transpose)) d T := by
  refine ⟨hT.1,fun M hM a => ?_⟩
  have h := hT.2 M hM a
  have hq : a ⬝ᵥ (Y.transpose *ᵥ a) = a ⬝ᵥ (Y *ᵥ a) := by
    rw [Matrix.dotProduct_transpose_mulVec,dotProduct_comm]
  have he : a ⬝ᵥ (((1/2 : ℝ) • (Y + Y.transpose)) *ᵥ a) = a ⬝ᵥ (Y *ᵥ a) := by
    rw [Matrix.smul_mulVec,Matrix.add_mulVec,dotProduct_smul,dotProduct_add,hq]
    change (1/2 : ℝ) * (a ⬝ᵥ (Y *ᵥ a) + a ⬝ᵥ (Y *ᵥ a)) = _
    ring
  simpa only [he] using h

private theorem cplx_joint_covariance {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (V : Matrix ((I ⊕ I) × Fin 2) ((I ⊕ I) × Fin 2) ℝ)
    (hV : (cplx V).submatrix (joinPhaseEquiv I I) (joinPhaseEquiv I I) =
      fromBlocks ((5/3 : ℂ) • 1) ((4/3 : ℂ) • timeReversal I)
        ((4/3 : ℂ) • timeReversal I) ((5/3 : ℂ) • 1))
    (X : Matrix (O × Fin 2) (I × Fin 2) ℝ) (Y : Matrix (O × Fin 2) (O × Fin 2) ℝ)
    (L : Matrix ((O ⊕ I) × Fin 2) ((I ⊕ I) × Fin 2) ℝ)
    (B : Matrix ((O ⊕ I) × Fin 2) ((O ⊕ I) × Fin 2) ℝ)
    (hL : L = referenceBlock X 1) (hB : B = referenceBlock Y 0) :
    (cplx (L * V * L.transpose + B) + quantumForm (O ⊕ I)).submatrix
        (joinPhaseEquiv O I) (joinPhaseEquiv O I) =
      fromBlocks
        ((5/3 : ℂ) • (cplx X * (cplx X)ᴴ) + cplx Y + quantumForm O)
        ((4/3 : ℂ) • (cplx X * timeReversal I))
        (((4/3 : ℂ) • (cplx X * timeReversal I))ᴴ)
        (((5/3 : ℂ) • 1 : Matrix (I × Fin 2) (I × Fin 2) ℂ) + quantumForm I) := by
  let o := joinPhaseEquiv O I
  let i := joinPhaseEquiv I I
  have hLX : (cplx L).submatrix o i = fromBlocks (cplx X) 0 0 1 := by
    rw [hL,map_referenceBlock_split,cplx_one]
  have hLR : (cplx L.transpose).submatrix i o = fromBlocks (cplx X)ᴴ 0 0 1 := by
    rw [cplx_transpose_conjTranspose]
    change ((cplx L).submatrix o i)ᴴ = _
    rw [hLX]
    ext (a | a) (b | b) <;> simp [Matrix.conjTranspose_apply,Matrix.one_apply,eq_comm]
  have hBR : (cplx B).submatrix o o = fromBlocks (cplx Y) 0 0 0 := by
    rw [hB,map_referenceBlock_split,cplx_zero]
  change (cplx (L * V * L.transpose + B) + quantumForm (O ⊕ I)).submatrix o o = _
  have hm : cplx (L * V * L.transpose + B) =
      cplx L * cplx V * cplx L.transpose + cplx B := by
    change (L * V * L.transpose + B).map Complex.ofRealHom =
      L.map Complex.ofRealHom * V.map Complex.ofRealHom * L.transpose.map Complex.ofRealHom +
      B.map Complex.ofRealHom
    exact (Matrix.map_add Complex.ofRealHom (map_add Complex.ofRealHom) _ _).trans (by rw [Matrix.map_mul,Matrix.map_mul])
  rw [hm]
  change (cplx L * cplx V * cplx L.transpose).submatrix o o + (cplx B).submatrix o o +
    (quantumForm (O ⊕ I)).submatrix o o = _
  rw [Matrix.submatrix_mul _ _ _ i _ i.bijective,Matrix.submatrix_mul _ _ _ i _ i.bijective,
    hLX,hV,hLR,hBR,symplecticForm_split]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,Matrix.zero_mul,
    Matrix.mul_zero,smul_zero,add_zero,zero_add]
  rw [Matrix.fromBlocks_add,Matrix.fromBlocks_add]
  congr 1
  all_goals norm_num [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,timeReversal_star,Complex.star_def]

/-- The operator-level Gaussian channel law implies the usual phase-space
complete-positivity condition by testing it on a canonical squeezed probe. -/
theorem operational_gaussian_is_physical {I O : Type}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (WI : WeylKernelAction I) (WO : WeylKernelAction O)
    (WII : WeylKernelAction (I ⊕ I)) (WOI : WeylKernelAction (O ⊕ I))
    (hStar : ∀ z u v, displacementMatrix (-z) u v = star (displacementMatrix z v u))
    (hZero : ∀ u v, displacementMatrix 0 u v = if u = v then 1 else 0)
    (hMul : ∀ {n : ℕ} (a b : Fin n → ℂ) (u v : Occupation (Fin n)),
      HasSum (fun w => productDisplacement a u w * productDisplacement b w v)
        (∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2) *
          displacementMatrix (a j + b j) (u j) (v j)))
    {P : Matrix (Occupation I × Occupation I) (Occupation I × Occupation I) ℂ}
    (hP : JointGaussianData P)
    (hV : (cplx hP.covariance).submatrix (joinPhaseEquiv I I) (joinPhaseEquiv I I) =
      fromBlocks ((5/3 : ℂ) • 1) ((4/3 : ℂ) • timeReversal I)
        ((4/3 : ℂ) • timeReversal I) ((5/3 : ℂ) • 1))
    (X : Matrix (O × Fin 2) (I × Fin 2) ℝ) (Y : Matrix (O × Fin 2) (O × Fin 2) ℝ)
    (d : O × Fin 2 → ℝ) (T : OscillatorKernel I → OscillatorKernel O) (hT : IsGaussianChannel X Y d T) :
    IsPhysicalChannel X ((1/2 : ℝ) • (Y + Y.transpose)) := by
  let N := (1/2 : ℝ) • (Y + Y.transpose)
  have hN : N.transpose = N := by
    simp [N,Matrix.transpose_smul,add_comm]
  have hT' := gaussian_symmetric_noise X Y d T hT
  let L := referenceBlock X (1 : Matrix (I × Fin 2) (I × Fin 2) ℝ)
  let B := referenceBlock N (0 : Matrix (I × Fin 2) (I × Fin 2) ℝ)
  have hB : B.transpose = B := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rcases i with i | i <;> rcases j with j | j <;> try rfl
    exact congrFun (congrFun hN (i,a)) (j,b)
  let S := L * hP.covariance * L.transpose + B
  have hS : S.transpose = S := by
    simp [S,Matrix.transpose_mul,hB,hP.symmetric,Matrix.mul_assoc]
  let Q := gaussian_reference_branch_channel WI WO WI WII WOI X N d T hT' hP
  have hQ : Q.covariance = S := by
    change (1/2 : ℝ) • (S + S.transpose) = S
    rw [hS,← two_smul ℝ S, smul_smul]
    norm_num
  have hPhys := joint_gaussian_physical hStar hZero hMul Q
  rw [hQ] at hPhys
  change (cplx S + quantumForm (O ⊕ I)).PosSemidef at hPhys
  have hCut := hPhys.submatrix (joinPhaseEquiv O I)
  rw [cplx_joint_covariance _ hV X N L B rfl rfl] at hCut
  have cp := gaussian_noise_of_standard_probe (cplx X) (cplx N) hCut
  refine ⟨hN,?_⟩
  convert cp using 1
  have hΩ (K : Type) [DecidableEq K] : Complex.I • cplx (Omega K) = quantumForm K := rfl
  rw [hΩ]
  change cplx N + quantumForm O - Complex.I • cplx (X * Omega I * X.transpose) =
    cplx N + quantumForm O - cplx X * quantumForm I * (cplx X)ᴴ
  simp only [cplx_as_ringhom,Matrix.map_mul]
  simp only [← cplx_as_ringhom]
  rw [← hΩ I,cplx_transpose_conjTranspose,Matrix.mul_smul,Matrix.smul_mul]

end GaussRepeaterNoGo.BranchVerification

open Matrix
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel)

namespace GaussRepeaterNoGo.BranchVerification

private theorem standard_covariance_blocks (I : Type) [DecidableEq I] :
    (cplx (standardSqueezedCovariance I)).submatrix (joinPhaseEquiv I I) (joinPhaseEquiv I I) =
      fromBlocks ((5/3 : ℂ) • 1) ((4/3 : ℂ) • timeReversal I)
        ((4/3 : ℂ) • timeReversal I) ((5/3 : ℂ) • 1) := by
  ext (⟨i,a⟩ | ⟨i,a⟩) (⟨j,b⟩ | ⟨j,b⟩) <;>
    by_cases h : (i,a) = (j,b) <;>
      simp [cplx,standardSqueezedCovariance,standardSqueezedBlock,joinPhaseEquiv,timeReversal,
        modeParity,Matrix.one_apply,Matrix.diagonal_apply,h] <;>
      split_ifs <;> norm_num

/-- The standard tensor-product squeezed probe is a concrete witness of
complete positivity for the phase-space form of an operational channel. -/
theorem gaussian_channel_noise_physical {I O : Type}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (WI : WeylKernelAction I) (WO : WeylKernelAction O)
    (WII : WeylKernelAction (I ⊕ I)) (WOI : WeylKernelAction (O ⊕ I))
    (W₂ : WeylKernelAction (Fin 2)) (hTwo : StandardPairProbeLaw)
    (hStar : ∀ z u v, displacementMatrix (-z) u v = star (displacementMatrix z v u))
    (hZero : ∀ u v, displacementMatrix 0 u v = if u = v then 1 else 0)
    (hMul : ∀ {n : ℕ} (a b : Fin n → ℂ) (u v : Occupation (Fin n)),
      HasSum (fun w => productDisplacement a u w * productDisplacement b w v)
        (∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2) *
          displacementMatrix (a j + b j) (u j) (v j)))
    (X : Matrix (O × Fin 2) (I × Fin 2) ℝ) (Y : Matrix (O × Fin 2) (O × Fin 2) ℝ)
    (d : O × Fin 2 → ℝ) (T : OscillatorKernel I → OscillatorKernel O) (hT : IsGaussianChannel X Y d T) :
    IsPhysicalChannel X ((1/2 : ℝ) • (Y + Y.transpose)) := by
  let ρ := multimodeSqueezedProbe (I := I) (1/2) (by norm_num) (by norm_num)
  let hP : JointGaussianData ρ.coefficients :=
    ⟨1,zero_lt_one,ρ,standardSqueezedCovariance I,0,standardSqueezedCovariance_symmetric I,
      by simp,standard_squeezed_probe_gaussian WII W₂ hTwo⟩
  exact operational_gaussian_is_physical WI WO WII WOI hStar hZero hMul hP
    (standard_covariance_blocks I) X Y d T hT

end GaussRepeaterNoGo.BranchVerification

open MeasureTheory Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33
  (State IsDensity IsTraceClass tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel oscillatorCharacteristic)

namespace GaussRepeaterNoGo.BranchVerification


private theorem transfer_density_on_equiv {I J : Type} {X : Matrix I I ℂ} (hX : IsDensity X)
    (e : J ≃ I) : IsDensity (X.submatrix e e) := by
  refine ⟨traceClass_corner hX.1 e e e.injective e.injective,
    posSemidef_finite_quad ((finite_quad_posSemidef hX.2.1).submatrix e),e.summable_iff.mpr hX.2.2.1,?_⟩
  exact (e.tsum_eq (fun i => (X i i).re)).trans hX.2.2.2

/-- Almost every homodyne outcome of a joint Gaussian branch is Gaussian,
with the same joint covariance update as the finite phase-space calculation. -/
theorem gaussian_reference_branch_homodyne_with_covariance {I A : Type}
    [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (WI : WeylKernelAction I) (WA : WeylKernelAction A) (WIA : WeylKernelAction (I ⊕ A))
    (j : I) (H : (Fin 1 → ℝ) → OscillatorKernel I → OscillatorKernel I)
    (hH : IsHomodyneReset j H)
    (hC : ∀ σ : State (Occupation (I ⊕ A)), Continuous (oscillatorCharacteristic σ.coefficients))
    (hZero : ∀ m n, displacementMatrix 0 m n = if m = n then 1 else 0)
    {X : Matrix (Occupation I × Occupation A) (Occupation I × Occupation A) ℂ}
    (hX : JointGaussianData X) (hv : 0 < hX.covariance (Sum.inl j,0) (Sum.inl j,0)) :
    ∀ᵐ x, ∃ hY : JointGaussianData (tensorApply (H x) X),
      hY.covariance = homodyneResetCovariance (Sum.inl j) hX.covariance := by
  let k := ((Sum.inl j : I ⊕ A), (0 : Fin 2))
  let p (x : Fin 1 → ℝ) := homodyneWeight (hX.covariance k k) (hX.mean k) (x 0)
  let Y (x : Fin 1 → ℝ) := tensorApply (H x) hX.state.coefficients
  let e := Equiv.sumArrowEquivProdArrow I A ℕ
  have hsc := ae_tensorApply_instr_smul hH.1 (hX.mass : ℂ) hX.state.density.1
  have hCond := homodyne_reference_gaussian_conditioning WI WA WIA j H hH hX.state hX.covariance
    hX.symmetric hX.mean hv hX.profile hC hZero
  filter_upwards [hCond,hsc] with x hout hsc
  let Z₀ : OscillatorKernel (I ⊕ A) := (p x)⁻¹ • (Y x).submatrix e e
  let Z := Z₀.submatrix e.symm e.symm
  have hZd : IsDensity Z := transfer_density_on_equiv hout.1 e.symm
  have hZeq : Z = (p x)⁻¹ • Y x := by
    ext i l
    simp [Z,Z₀,Matrix.submatrix_apply,Matrix.smul_apply]
  have hpx : 0 < p x := homodyneWeight_pos hv _ _
  have hmass : tensorApply (H x) X = ((hX.mass * p x : ℝ) : ℂ) • Z := calc
    _ = tensorApply (H x) ((hX.mass : ℂ) • hX.state.coefficients) := congrArg (tensorApply (H x)) hX.kernel
    _ = (hX.mass : ℂ) • Y x := hsc
    _ = _ := by
      rw [hZeq,show ((p x)⁻¹ : ℝ) • Y x = (((p x)⁻¹ : ℝ) : ℂ) • Y x from rfl,smul_smul,
        ← Complex.ofReal_mul,mul_assoc,mul_inv_cancel₀ hpx.ne',mul_one]
  refine ⟨⟨hX.mass * p x,mul_pos hX.mass_pos hpx,⟨Z,hZd⟩,
    homodyneResetCovariance (Sum.inl j) hX.covariance,
    homodyneResetMean (Sum.inl j) hX.covariance hX.mean (x 0),
    homodyneResetCovariance_symmetric _ _ hX.symmetric,hmass,fun z => ?_⟩, rfl⟩
  have hkernel : joinedKernel Z = Z₀ := by
    ext i l
    simp [joinedKernel,Z,e,Matrix.submatrix_apply]
  change oscillatorCharacteristic (joinedKernel Z) z = _
  rw [hkernel]
  exact (hout.2 z).trans (congrArg Complex.exp (homodyneExponent_eq_gaussian _ _ _ _ _))

end GaussRepeaterNoGo.BranchVerification

open Matrix

namespace GaussRepeaterNoGo.BranchVerification

/-- The matrix has no entries between distinct ownership blocks. -/
def OwnershipBlockDiagonal {I P R : Type} [Zero R] (own : I → P)
    (V : Matrix I I R) : Prop :=
  ∀ i j, own i ≠ own j → V i j = 0

private theorem OwnershipBlockDiagonal.mul {I P : Type} [Fintype I]
    {own : I → P} {M N : Matrix I I ℝ} (hM : OwnershipBlockDiagonal own M)
    (hN : OwnershipBlockDiagonal own N) : OwnershipBlockDiagonal own (M * N) := by
  classical
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : own i = own k
  · rw [hN k j (fun hkj => hij (h.trans hkj)),mul_zero]
  · rw [hM i k h,zero_mul]

private theorem OwnershipBlockDiagonal.transpose {I P : Type}
    {own : I → P} {M : Matrix I I ℝ} (hM : OwnershipBlockDiagonal own M) :
    OwnershipBlockDiagonal own M.transpose :=
  fun i j hij => hM j i (Ne.symm hij)

theorem local_channel_preserves_ownership_blocks {I P : Type} [Fintype I] [DecidableEq I]
    (own : I → P) (p : P) (X Y V : Matrix I I ℝ)
    (hX : ∀ i j, (own i ≠ p ∨ own j ≠ p) → X i j = if i = j then 1 else 0)
    (hY : ∀ i j, (own i ≠ p ∨ own j ≠ p) → Y i j = 0)
    (hV : OwnershipBlockDiagonal own V) :
    OwnershipBlockDiagonal own ((1/2 : ℝ) •
      ((X * V * X.transpose + Y) + (X * V * X.transpose + Y).transpose)) := by
  classical
  have hout (i j : I) (hij : own i ≠ own j) : own i ≠ p ∨ own j ≠ p := by
    by_cases hi : own i = p
    · exact Or.inr (fun hj => hij (hi.trans hj.symm))
    · exact Or.inl hi
  have hx : OwnershipBlockDiagonal own X := by
    intro i j hij
    rw [hX i j (hout i j hij), if_neg (fun h : i = j => hij (congrArg own h))]
  have hc : OwnershipBlockDiagonal own (X * V * X.transpose) := (hx.mul hV).mul hx.transpose
  have hr : OwnershipBlockDiagonal own (X * V * X.transpose + Y) := by
    intro i j hij
    change (X * V * X.transpose) i j + Y i j = _
    rw [hc i j hij,hY i j (hout i j hij),zero_add]
  intro i j hij
  change (1/2 : ℝ) * ((X * V * X.transpose + Y) i j +
    (X * V * X.transpose + Y).transpose i j) = 0
  rw [hr i j hij,hr.transpose i j hij,add_zero,mul_zero]

theorem homodyne_preserves_ownership_blocks {I P : Type} [Fintype I] [DecidableEq I]
    (own : I → P) (j : I) (V : Matrix (I × Fin 2) (I × Fin 2) ℝ)
    (hV : OwnershipBlockDiagonal (own ∘ Prod.fst) V) :
    OwnershipBlockDiagonal (own ∘ Prod.fst) (homodyneResetCovariance j V) := by
  classical
  let D : Matrix (I × Fin 2) (I × Fin 2) ℝ :=
    Matrix.diagonal (fun a => if a.1 = j then 0 else 1)
  let Vac : Matrix (I × Fin 2) (I × Fin 2) ℝ :=
    Matrix.diagonal (fun a => if a.1 = j then 1 else 0)
  let k := (j, (0 : Fin 2))
  let q := fun a => V k a
  let S := V - (V k k)⁻¹ • vecMulVec q q
  have hs : OwnershipBlockDiagonal (own ∘ Prod.fst) S := by
    intro a b hab
    have hq : q a * q b = 0 := by
      by_cases ha : own j = own a.1
      · have hb : own j ≠ own b.1 := fun hb => hab (ha.symm.trans hb)
        change q a * V k b = 0
        rw [hV k b hb,mul_zero]
      · change V k a * q b = 0
        rw [hV k a ha,zero_mul]
    change V a b - (V k k)⁻¹ * (q a * q b) = 0
    rw [hV a b hab,hq,mul_zero,sub_zero]
  have hd : OwnershipBlockDiagonal (own ∘ Prod.fst) D := by
    intro a b hab
    exact Matrix.diagonal_apply_ne _ (fun h : a = b => hab (congrArg (own ∘ Prod.fst) h))
  have hVac : OwnershipBlockDiagonal (own ∘ Prod.fst) Vac := by
    intro a b hab
    exact Matrix.diagonal_apply_ne _ (fun h : a = b => hab (congrArg (own ∘ Prod.fst) h))
  have h := (hd.mul hs).mul hd
  intro a b hab
  change (D * S * D) a b + Vac a b = 0
  rw [h a b hab,hVac a b hab,zero_add]

end GaussRepeaterNoGo.BranchVerification

open Matrix

namespace GaussRepeaterNoGo.BranchVerification

theorem local_channel_preserves_outside_entries {I P : Type} [Fintype I] [DecidableEq I]
    (own : I → P) (p : P) (X Y V : Matrix I I ℝ) (hV : V.transpose = V)
    (hX : ∀ i j, (own i ≠ p ∨ own j ≠ p) → X i j = if i = j then 1 else 0)
    (hY : ∀ i j, (own i ≠ p ∨ own j ≠ p) → Y i j = 0)
    (a b : I) (ha : own a ≠ p) (hb : own b ≠ p) :
    ((1/2 : ℝ) • ((X * V * X.transpose + Y) +
      (X * V * X.transpose + Y).transpose)) a b = V a b := by
  classical
  have hrow (c : I) (hc : own c ≠ p) :
      ∀ j, X c j = if c = j then 1 else 0 := fun j => hX c j (Or.inl hc)
  have hm (c d : I) (hc : own c ≠ p) (hd : own d ≠ p) :
      (X * V * X.transpose + Y) c d = V c d := by
    simp [Matrix.mul_apply,hrow c hc,hrow d hd,hY c d (Or.inl hc),
      ite_mul,mul_ite,Finset.sum_ite_eq]
  change (1/2 : ℝ) * ((X * V * X.transpose + Y) a b +
    (X * V * X.transpose + Y) b a) = _
  rw [hm a b ha hb,hm b a hb ha,show V b a = V a b from congrFun (congrFun hV a) b]
  ring

theorem homodyne_preserves_outside_entries {I P : Type} [Fintype I] [DecidableEq I]
    (own : I → P) (j : I) (V : Matrix (I × Fin 2) (I × Fin 2) ℝ)
    (hV : OwnershipBlockDiagonal (own ∘ Prod.fst) V)
    (a b : I × Fin 2) (ha : own a.1 ≠ own j) (hb : own b.1 ≠ own j) :
    homodyneResetCovariance j V a b = V a b := by
  classical
  let E : Matrix (I × Fin 2) (I × Fin 2) ℝ :=
    Matrix.diagonal (fun c : I × Fin 2 => if c.1 = j then (0 : ℝ) else 1)
  let Vac : Matrix (I × Fin 2) (I × Fin 2) ℝ :=
    Matrix.diagonal (fun c => if c.1 = j then 1 else 0)
  let k := (j,(0 : Fin 2))
  let q := fun i => V k i
  let D := V - (V k k)⁻¹ • vecMulVec q q
  have haj : a.1 ≠ j := fun h => ha (congrArg own h)
  have hbj : b.1 ≠ j := fun h => hb (congrArg own h)
  have hka : V k a = 0 := hV k a (Ne.symm ha)
  have hkb : V k b = 0 := hV k b (Ne.symm hb)
  change (E * D * E) a b + Vac a b = _
  change (E * D * Matrix.diagonal (fun c : I × Fin 2 => if c.1 = j then (0 : ℝ) else 1)) a b + Vac a b = _
  rw [Matrix.mul_diagonal]
  change (Matrix.diagonal (fun c : I × Fin 2 => if c.1 = j then (0 : ℝ) else 1) * D) a b *
    (if b.1 = j then 0 else 1) + Vac a b = _
  rw [Matrix.diagonal_mul]
  have hv : Vac a b = 0 := by simp [Vac,Matrix.diagonal_apply,haj]
  simp [haj,hbj,hv,D,q,vecMulVec,hka,hkb]

end GaussRepeaterNoGo.BranchVerification

open MeasureTheory Matrix
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State tensorApply)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel oscillatorCharacteristic)

namespace GaussRepeaterNoGo.BranchVerification

def preparationOwner {I A : Type} {r : ℕ} (own : I → Option (Fin r)) :
    JointQuadrature I A → Option (Fin r) :=
  fun i => Sum.elim own (fun _ => none) i.1

/-- With the reference grouped with the untouched modes, link preparation by
local Gaussian operations preserves the absence of covariance between nodes. -/
theorem glocc_preparation_preserves_blocks_and_probe {I A : Type} [Fintype I] [Fintype A]
    [DecidableEq I] [DecidableEq A] {r k : ℕ} (own : I → Option (Fin r))
    (WI : WeylKernelAction I) (WA : WeylKernelAction A) (WIA : WeylKernelAction (I ⊕ A))
    (hC : ∀ σ : State (Occupation (I ⊕ A)), Continuous (oscillatorCharacteristic σ.coefficients))
    (hZero : ∀ m n, displacementMatrix 0 m n = if m = n then 1 else 0)
    (hVar : ∀ {X : Matrix (Occupation I × Occupation A) (Occupation I × Occupation A) ℂ}
      (hX : JointGaussianData X) (a : JointQuadrature I A), 0 < hX.covariance a a)
    {T : (Fin k → ℝ) → OscillatorKernel I → OscillatorKernel I} (hT : IsGLOCC own k T)
    {X : Matrix (Occupation I × Occupation A) (Occupation I × Occupation A) ℂ}
    (hX : JointGaussianData X) (hV : OwnershipBlockDiagonal (preparationOwner own) hX.covariance) :
    NestedRecordAE k (fun x => ∃ hY : JointGaussianData (tensorApply (T x) X),
      OwnershipBlockDiagonal (preparationOwner own) hY.covariance ∧
        ∀ i j, preparationOwner own i = none → preparationOwner own j = none →
          hY.covariance i j = hX.covariance i j) := by
  classical
  let po := preparationOwner (A := A) own
  refine glocc_reference_preserves_nested own
    (fun Y => ∃ hY : JointGaussianData Y,
      OwnershipBlockDiagonal po hY.covariance ∧
        ∀ i j, po i = none → po j = none → hY.covariance i j = hX.covariance i j)
      ?_ ?_ hT ⟨hX,hV,fun _ _ _ _ => rfl⟩
  · intro G p hG Y hY
    obtain ⟨L,B,d,hG,hL,hB,_⟩ := hG
    obtain ⟨hY,hYb,hYprobe⟩ := hY
    let Z := gaussian_reference_branch_channel WI WI WA WIA WIA L B d G hG hY
    let L' := referenceBlock L (1 : Matrix (A × Fin 2) (A × Fin 2) ℝ)
    let B' := referenceBlock B (0 : Matrix (A × Fin 2) (A × Fin 2) ℝ)
    have hl (a b : JointQuadrature I A) (h : po a ≠ some p ∨ po b ≠ some p) :
        L' a b = if a = b then 1 else 0 := by
      rcases a with ⟨i,a⟩
      rcases b with ⟨j,b⟩
      rcases i with i | i <;> rcases j with j | j
      · have h := hL (i,a) (j,b) h
        simpa [L',referenceBlock,Prod.mk.injEq] using h
      · simp [L',referenceBlock]
      · simp [L',referenceBlock]
      · simp [L',referenceBlock,Matrix.one_apply,Prod.mk.injEq]
    have hb (a b : JointQuadrature I A) (h : po a ≠ some p ∨ po b ≠ some p) :
        B' a b = 0 := by
      rcases a with ⟨i,a⟩
      rcases b with ⟨j,b⟩
      rcases i with i | i <;> rcases j with j | j
      · exact hB (i,a) (j,b) h
      · rfl
      · rfl
      · rfl
    refine ⟨Z,local_channel_preserves_ownership_blocks po (some p) L' B' _ hl hb hYb,?_⟩
    intro a b ha hb'
    exact (local_channel_preserves_outside_entries po (some p) L' B' _ hY.symmetric hl hb a b
      (by simp [ha]) (by simp [hb'])).trans (hYprobe a b ha hb')
  · intro j hj H hH Y hY
    obtain ⟨hY,hYb,hYprobe⟩ := hY
    filter_upwards [gaussian_reference_branch_homodyne_with_covariance WI WA WIA j H hH
      hC hZero hY (hVar hY (Sum.inl j,0))] with x hx
    obtain ⟨Z,hZ⟩ := hx
    refine ⟨Z,?_,?_⟩
    · rw [hZ]
      exact homodyne_preserves_ownership_blocks (Sum.elim own (fun _ => none))
        (Sum.inl j) hY.covariance hYb
    · intro a b ha hb
      rw [hZ]
      have hja : (Sum.elim own (fun _ => none)) a.1 ≠ own j := by
        change po a ≠ own j
        rw [ha]
        exact Ne.symm hj
      have hjb : (Sum.elim own (fun _ => none)) b.1 ≠ own j := by
        change po b ≠ own j
        rw [hb]
        exact Ne.symm hj
      exact (homodyne_preserves_outside_entries (Sum.elim own (fun _ => none))
        (Sum.inl j) hY.covariance hYb a b hja hjb).trans (hYprobe a b ha hb)

end GaussRepeaterNoGo.BranchVerification

namespace GaussRepeaterNoGo.BranchVerification

/-- The incoming link contains the reference and input modes. Each other
link groups the sender's retained working modes with its outgoing modes. -/
def chainKeptCounts (N s L : ℕ) : Fin (s+1) → ℕ := Fin.cases N (fun _ => L)

def chainSentCounts (N s M : ℕ) : Fin (s+1) → ℕ := Fin.cases N (fun _ => M)

abbrev TotalLinkMode (N s L M : ℕ) :=
  LinkMode (s+1) (chainKeptCounts N s L) (chainSentCounts N s M)

private def assembleChainMode (N s L M : ℕ) :
    TotalLinkMode N s L M ⊕ Fin L → ChainMode N s L M ⊕ Fin N
  | Sum.inr a => Sum.inl (Sum.inr (Sum.inl (Fin.last s,a)))
  | Sum.inl ⟨i,a⟩ => Fin.cases
      (fun b : Fin N ⊕ Fin N => b.elim Sum.inr (fun u => Sum.inl (Sum.inl u)))
      (fun ℓ (b : Fin L ⊕ Fin M) =>
        b.elim (fun u => Sum.inl (Sum.inr (Sum.inl (ℓ.castSucc,u))))
          (fun u => Sum.inl (Sum.inr (Sum.inr (ℓ,u))))) i a

private def cutChainMode (N s L M : ℕ) :
    ChainMode N s L M ⊕ Fin N → TotalLinkMode N s L M ⊕ Fin L
  | Sum.inr a => Sum.inl ⟨0,Sum.inl a⟩
  | Sum.inl (Sum.inl a) => Sum.inl ⟨0,Sum.inr a⟩
  | Sum.inl (Sum.inr (Sum.inr (ℓ,a))) => Sum.inl ⟨ℓ.succ,Sum.inr a⟩
  | Sum.inl (Sum.inr (Sum.inl (k,a))) =>
    Fin.lastCases (Sum.inr a) (fun ℓ => Sum.inl ⟨ℓ.succ,Sum.inl a⟩) k

/-- The chain mode labels split into the link blocks in Lemma 6, plus the
last node's untransmitted working modes. -/
def chainLinkEquiv (N s L M : ℕ) :
    TotalLinkMode N s L M ⊕ Fin L ≃ ChainMode N s L M ⊕ Fin N where
  toFun := assembleChainMode N s L M
  invFun := cutChainMode N s L M
  left_inv := by
    intro x
    rcases x with ⟨i,a⟩ | a
    · induction i using Fin.cases with
      | zero => rcases a with a | a <;> rfl
      | succ ℓ =>
        rcases a with a | a
        · change cutChainMode N s L M (Sum.inl (Sum.inr (Sum.inl (ℓ.castSucc,a)))) = _
          simp [cutChainMode]
        · rfl
    · simp [assembleChainMode,cutChainMode] <;> rfl
  right_inv := by
    intro x
    rcases x with ((u | (⟨k,a⟩ | ⟨ℓ,a⟩)) | a)
    · rfl
    · induction k using Fin.lastCases with
      | last => simp [assembleChainMode,cutChainMode] <;> rfl
      | cast ℓ => simp [assembleChainMode,cutChainMode] <;> rfl
    · simp [assembleChainMode,cutChainMode] <;> rfl
    · rfl

/-- Place the reference at the sender and shift repeater node labels by one
so the ownership matches the endpoints used in the cut bound. -/
def extendedOwnerAfter {N s L M : ℕ} :
    ChainMode N s L M ⊕ Fin N → Fin (s+2)
  | Sum.inr _ => 0
  | Sum.inl (Sum.inl _) => (0 : Fin (s+1)).succ
  | Sum.inl (Sum.inr (Sum.inl (k,_))) => k.succ
  | Sum.inl (Sum.inr (Sum.inr (ℓ,_))) => ℓ.succ.succ

theorem extendedOwnerAfter_reindex (N s L M : ℕ) (q : TotalLinkMode N s L M ⊕ Fin L) :
    extendedOwnerAfter (chainLinkEquiv N s L M q) =
      Sum.elim (linkOwner : TotalLinkMode N s L M → Fin (s+2)) (fun _ => Fin.last (s+1)) q := by
  rcases q with ⟨i,a⟩ | a
  · induction i using Fin.cases with
    | zero => rcases a with a | a <;> rfl
    | succ ℓ => rcases a with a | a <;> rfl
  · rfl

private def prepClass {N s L M : ℕ} : ChainMode N s L M ⊕ Fin N → Option (Fin (s+1)) :=
  Sum.elim ownBefore (fun _ => none)

theorem prepClass_reindex (N s L M : ℕ) (q : TotalLinkMode N s L M ⊕ Fin L) :
    prepClass (chainLinkEquiv N s L M q) =
      Sum.elim (fun (x : TotalLinkMode N s L M) =>
        Fin.cases none (fun ℓ => some ℓ.castSucc) x.1)
        (fun _ => some (Fin.last s)) q := by
  rcases q with ⟨i,a⟩ | a
  · induction i using Fin.cases with
    | zero => rcases a with a | a <;> rfl
    | succ ℓ => rcases a with a | a <;> rfl
  · rfl

private def chainBlockOwner {s : ℕ} : Fin (s+1) ⊕ Unit → Option (Fin (s+1)) :=
  Sum.elim (Fin.cases none (fun ℓ => some ℓ.castSucc)) (fun _ => some (Fin.last s))

private theorem chainBlockOwner_injective (s : ℕ) :
    Function.Injective (chainBlockOwner (s := s)) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b
  · induction a using Fin.cases <;> induction b using Fin.cases <;>
      simp_all [chainBlockOwner,Fin.ext_iff]
  · induction a using Fin.cases with
    | zero => simp [chainBlockOwner] at h
    | succ a =>
      have hn : a.castSucc ≠ Fin.last s := Fin.castSucc_ne_last a
      exact False.elim (hn (by simpa [chainBlockOwner] using h))
  · induction b using Fin.cases with
    | zero => simp [chainBlockOwner] at h
    | succ b =>
      have hn : b.castSucc ≠ Fin.last s := Fin.castSucc_ne_last b
      exact False.elim (hn (by simpa [chainBlockOwner] using h.symm))
  · congr

def chainLinkBlock {N s L M : ℕ} :
    TotalLinkMode N s L M ⊕ Fin L → Fin (s+1) ⊕ Unit :=
  Sum.elim (fun x => Sum.inl x.1) (fun _ => Sum.inr ())

/-- The local preparation invariant gives precisely the independent link
blocks of the cut argument once the repeater modes have been grouped. -/
theorem prepared_chain_reindex_blockDiagonal {N s L M : ℕ}
    (V : QAlgorithms.Papers.Independent.Support50.P14.OscillatorCovariance
      (ChainMode N s L M ⊕ Fin N))
    (hV : OwnershipBlockDiagonal (preparationOwner (ownBefore (N := N) (s := s) (L := L) (M := M))) V) :
    let f : (TotalLinkMode N s L M ⊕ Fin L) × Fin 2 → (ChainMode N s L M ⊕ Fin N) × Fin 2 :=
      fun q => (chainLinkEquiv N s L M q.1, q.2)
    OwnershipBlockDiagonal (chainLinkBlock ∘ Prod.fst) (V.submatrix f f) := by
  dsimp only
  intro a b hab
  apply hV
  intro h
  apply hab
  change chainLinkBlock a.1 = chainLinkBlock b.1
  apply chainBlockOwner_injective
  change prepClass (chainLinkEquiv N s L M a.1) = prepClass (chainLinkEquiv N s L M b.1) at h
  rw [prepClass_reindex,prepClass_reindex] at h
  rcases a with ⟨a,k⟩
  rcases b with ⟨b,l⟩
  rcases a with a | a <;> rcases b with b | b <;> exact h

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorCovariance)
open GaussEITomo (IsValidCov Omega)

namespace GaussRepeaterNoGo.BranchVerification

/-- A covariance with zero cross-owner blocks is the direct sum of its
restrictions after ordering quadratures by ownership. -/
theorem OwnershipBlockDiagonal.reindex_as_blockDiagonal {I P R : Type} [Zero R] [DecidableEq P]
    {own : I → P} {V : Matrix I I R} (hV : OwnershipBlockDiagonal own V) :
    V.submatrix (Equiv.sigmaFiberEquiv own) (Equiv.sigmaFiberEquiv own) =
      Matrix.blockDiagonal' (fun p => V.submatrix
        (Subtype.val : {i // own i = p} → I) Subtype.val) := by
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases h : p = q
  · subst q
    rw [Matrix.blockDiagonal'_apply_eq]
    rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
    exact hV i j (fun hij => h (i.property.symm.trans (hij.trans j.property)))

/-- Restriction to a subset of modes retains the uncertainty inequality. -/
theorem valid_covariance_subsystem {I J : Type}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : J ↪ I) (V : OscillatorCovariance I) (hV : IsValidCov V) :
    IsValidCov (V.submatrix (fun a : J × Fin 2 => (e a.1,a.2)) (fun a : J × Fin 2 => (e a.1,a.2))) := by
  let f : J × Fin 2 → I × Fin 2 := fun a => (e a.1,a.2)
  have he : (Omega I).submatrix f f = Omega J := by
    ext ⟨a,k⟩ ⟨b,l⟩
    by_cases h : a = b <;> simp [Omega,f,h,e.injective.eq_iff]
  refine ⟨?_,?_⟩
  · rw [Matrix.transpose_submatrix,hV.1]
  · have h := hV.2.submatrix f
    convert h using 1
    ext a b
    exact congrArg (fun z : ℝ => (V (f a) (f b) : ℂ) + Complex.I * (z : ℂ))
      ((congrFun (congrFun he a) b).symm)

/-- Restricting the two endpoint systems to selected modes retains the
fractional extendibility certificate, with the same transmissivity. -/
theorem FracExt.subsystem {A B A' B' : Type}
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (eA : A' ↪ A) (eB : B' ↪ B) {V : OscillatorCovariance (A ⊕ B)}
    {γ : ℝ} (h : FracExt V γ) :
    FracExt (V.submatrix (fun a : (A' ⊕ B') × Fin 2 => (Sum.map eA eB a.1,a.2))
      (fun a : (A' ⊕ B') × Fin 2 => (Sum.map eA eB a.1,a.2))) γ := by
  let a' : A' × Fin 2 → A × Fin 2 := fun q => (eA q.1,q.2)
  let b' : B' × Fin 2 → B × Fin 2 := fun q => (eB q.1,q.2)
  let f : (A' ⊕ B') × Fin 2 → (A ⊕ B) × Fin 2 := fun q => (Sum.map eA eB q.1,q.2)
  obtain ⟨hγ0,hγ1,Δ,hΔ,hP⟩ := h
  refine ⟨hγ0,hγ1,Δ.submatrix b' b',valid_covariance_subsystem eB Δ hΔ,?_⟩
  have hA : (Omega A).submatrix a' a' = Omega A' := by
    ext ⟨i,k⟩ ⟨j,l⟩
    by_cases hh : i = j <;> simp [Omega,a',hh,eA.injective.eq_iff]
  have hB : (Omega B).submatrix b' b' = Omega B' := by
    ext ⟨i,k⟩ ⟨j,l⟩
    by_cases hh : i = j <;> simp [Omega,b',hh,eB.injective.eq_iff]
  convert hP.submatrix f using 1
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i with i | i <;> rcases j with j | j <;> try rfl
  · have he := congrFun (congrFun hA (i,k)) (j,l)
    change Omega A (a' (i,k)) (a' (j,l)) = Omega A' (i,k) (j,l) at he
    symm
    change (V (f (.inl i,k)) (f (.inl j,l)) : ℂ) - Complex.I * (Omega A (a' (i,k)) (a' (j,l)) : ℂ) = _
    rw [he]
    rfl
  · have he := congrFun (congrFun hB (i,k)) (j,l)
    change Omega B (b' (i,k)) (b' (j,l)) = Omega B' (i,k) (j,l) at he
    symm
    change (V (f (.inr i,k)) (f (.inr j,l)) : ℂ) -
      (((1 - γ : ℝ) : ℂ) * (Δ (b' (i,k)) (b' (j,l)) : ℂ) +
        Complex.I * (γ : ℂ) * (Omega B (b' (i,k)) (b' (j,l)) : ℂ)) = _
    rw [he]
    rfl

end GaussRepeaterNoGo.BranchVerification

open Matrix

namespace GaussRepeaterNoGo.BranchVerification

/-- Attenuations are diagonal on the quadrature labels, so they preserve
the block decomposition of prepared Gaussian covariances. -/
theorem diagonal_transport_link_blocks {I P : Type} [Fintype I] [DecidableEq I]
    (own : I → P) (μ ν : I → ℝ) (V : Matrix I I ℝ)
    (hV : OwnershipBlockDiagonal own V) :
    OwnershipBlockDiagonal own (Matrix.diagonal μ * V * Matrix.diagonal μ + Matrix.diagonal ν) := by
  intro i j hij
  have hne : i ≠ j := fun h => hij (congrArg own h)
  change (Matrix.diagonal μ * V * Matrix.diagonal μ) i j + Matrix.diagonal ν i j = 0
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.diagonal_apply_ne _ hne,hV i j hij]
  simp

/-- Transporting a block and then restricting to its modes has the same
covariance as transporting the restricted block with its own coefficients. -/
theorem diagonal_transport_submatrix {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : J ↪ I) (μ ν : I → ℝ) (V : Matrix I I ℝ) :
    (Matrix.diagonal μ * V * Matrix.diagonal μ + Matrix.diagonal ν).submatrix e e =
      Matrix.diagonal (μ ∘ e) * (V.submatrix e e) * Matrix.diagonal (μ ∘ e) + Matrix.diagonal (ν ∘ e) := by
  ext u v
  simp only [Matrix.submatrix_apply,Matrix.add_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Function.comp_apply]
  congr 1
  by_cases h : u = v
  · subst v
    simp
  · rw [Matrix.diagonal_apply_ne _ (e.injective.ne h),Matrix.diagonal_apply_ne _ h]

/-- All the kept modes of a link have unit amplitude and zero added
noise. The transmitted modes have amplitude sqrt γ and vacuum noise 1−γ. -/
theorem diagonal_transport_link_eq_attenB {A B : Type}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (γ : ℝ) (V : QAlgorithms.Papers.Independent.Support50.P14.OscillatorCovariance (A ⊕ B)) :
    let s : (A ⊕ B) × Fin 2 → ℝ := fun a => a.1.elim (fun _ => 1) (fun _ => Real.sqrt γ)
    let t : (A ⊕ B) × Fin 2 → ℝ := fun a => a.1.elim (fun _ => 0) (fun _ => 1 - γ)
    Matrix.diagonal s * V * Matrix.diagonal s + Matrix.diagonal t = attenB γ V := by
  let s : (A ⊕ B) × Fin 2 → ℝ := fun a => a.1.elim (fun _ => 1) (fun _ => Real.sqrt γ)
  let t : (A ⊕ B) × Fin 2 → ℝ := fun a => a.1.elim (fun _ => 0) (fun _ => 1 - γ)
  have hs : Matrix.diagonal s = liftB (Real.sqrt γ • (1 : Matrix (B × Fin 2) (B × Fin 2) ℝ)) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rcases i with i | i <;> rcases j with j | j <;>
      simp [s,liftB,dsum,Matrix.diagonal_apply,Matrix.one_apply,Prod.mk.injEq,mul_ite]
  have ht : Matrix.diagonal t = dsum (0 : Matrix (A × Fin 2) (A × Fin 2) ℝ)
      ((1-γ) • (1 : Matrix (B × Fin 2) (B × Fin 2) ℝ)) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rcases i with i | i <;> rcases j with j | j <;>
      simp [t,dsum,Matrix.diagonal_apply,Matrix.one_apply,Prod.mk.injEq,mul_ite]
  change Matrix.diagonal s * V * Matrix.diagonal s + Matrix.diagonal t = _
  rw [hs,ht]
  rfl

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorCovariance)
open GaussEITomo (Omega IsValidCov)

namespace GaussRepeaterNoGo.BranchVerification

def phaseModes {I J : Type} (f : I → J) : I × Fin 2 → J × Fin 2 :=
  fun a => (f a.1,a.2)

theorem phaseModes_injective {I J : Type} {f : I → J} (hf : Function.Injective f) :
    Function.Injective (phaseModes f) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  exact Prod.ext (hf (congrArg (fun v : J × Fin 2 => v.1) h))
    (congrArg (fun v : J × Fin 2 => v.2) h)

def selectModes {I J : Type} [DecidableEq I] (f : J → I) :
    Matrix (J × Fin 2) (I × Fin 2) ℝ :=
  fun a b => if phaseModes f a = b then 1 else 0

theorem selectModes_congruence {I J : Type} [Fintype I] [DecidableEq I]
    (f : J → I) (V : OscillatorCovariance I) :
    selectModes f * V * (selectModes f).transpose =
      V.submatrix (phaseModes f) (phaseModes f) := by
  have h (a : J × Fin 2) (b : I × Fin 2) :
      (selectModes f * V) a b = V (phaseModes f a) b := by
    rw [Matrix.mul_apply]
    simp [selectModes, ite_mul, Finset.sum_ite_eq]
  ext a b
  rw [Matrix.mul_apply]
  simp [h,selectModes, mul_ite, Finset.sum_ite_eq]

theorem selectModes_physical {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (f : J → I) (hf : Function.Injective f) : IsPhysicalChannel (selectModes f) 0 := by
  have hΩ : (Omega I).submatrix (phaseModes f) (phaseModes f) = Omega J := by
    ext ⟨i,a⟩ ⟨j,b⟩
    fin_cases a <;> fin_cases b <;> by_cases h : i = j <;> simp [Matrix.submatrix_apply,Omega,phaseModes,h,hf.eq_iff]
  refine ⟨Matrix.transpose_zero,?_⟩
  rw [selectModes_congruence,hΩ]
  have h0 : cplx (0 : OscillatorCovariance J) = 0 := by ext i j; simp [cplx]
  rw [h0,zero_add,sub_self]
  exact Matrix.PosSemidef.zero

theorem SepReach.select_modes {s : ℕ} {I J O : Type} [Fintype I] [Fintype J] [Fintype O]
    [DecidableEq I] [DecidableEq J] [DecidableEq O]
    {own₀ : I → Fin (s+1)} {V₀ : OscillatorCovariance I} {own : O → Fin (s+1)}
    {V : OscillatorCovariance O} (hV : SepReach own₀ V₀ O own V) (f : J → O)
    (hf : Function.Injective f) :
    SepReach own₀ V₀ J (own ∘ f) (V.submatrix (phaseModes f) (phaseModes f)) := by
  have hC : channelAll (selectModes f) 0 V = V.submatrix (phaseModes f) (phaseModes f) := by
    simp [channelAll,selectModes_congruence]
  rw [← hC]
  refine hV.channel (own ∘ f) (selectModes f) 0 (selectModes_physical f hf) ?_ (fun _ _ _ => rfl)
  intro a b hab
  apply if_neg
  intro h
  have h' : own (phaseModes f a).1 = own b.1 := congrArg (fun p : O × Fin 2 => own p.1) h
  exact hab h'

private theorem dsum_mul_rect {I J K A B C R : Type}
    [Fintype J] [Fintype B] [Semiring R]
    (L : Matrix (I × Fin 2) (J × Fin 2) R) (M : Matrix (J × Fin 2) (K × Fin 2) R)
    (L' : Matrix (A × Fin 2) (B × Fin 2) R) (M' : Matrix (B × Fin 2) (C × Fin 2) R) :
    dsum L L' * dsum M M' = dsum (L*M) (L'*M') := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_sum_type,dsum]

private theorem dsum_psd_right {I A : Type} [Fintype I] [Fintype A] [DecidableEq A]
    (Q : Matrix (A × Fin 2) (A × Fin 2) ℂ) (hQ : Q.PosSemidef) :
    (dsum (0 : Matrix (I × Fin 2) (I × Fin 2) ℂ) Q).PosSemidef := by
  let J : Matrix ((I ⊕ A) × Fin 2) (A × Fin 2) ℂ := fun i j =>
    match i.1 with | .inl _ => 0 | .inr b => (1 : Matrix (A × Fin 2) (A × Fin 2) ℂ) (b,i.2) j
  have hin (i : (I ⊕ A) × Fin 2) (j : A × Fin 2) :
      (J * Q) i j = match i.1 with | .inl _ => 0 | .inr b => Q (b,i.2) j := by
    obtain ⟨i,k⟩ := i
    rw [Matrix.mul_apply]
    rcases i <;> simp [J,Matrix.one_apply,ite_mul,Finset.sum_ite_eq,Finset.sum_ite_eq']
  convert hQ.mul_mul_conjTranspose_same J using 1
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [Matrix.mul_apply]
  simp only [hin,Matrix.conjTranspose_apply]
  rcases i <;> rcases j <;>
    simp [J,dsum,Matrix.one_apply,mul_ite,apply_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']

private theorem dsum_psd_left {I A : Type} [Fintype I] [Fintype A] [DecidableEq I]
    (Q : Matrix (I × Fin 2) (I × Fin 2) ℂ) (hQ : Q.PosSemidef) :
    (dsum Q (0 : Matrix (A × Fin 2) (A × Fin 2) ℂ)).PosSemidef := by
  convert (dsum_psd_right (I := A) Q hQ).submatrix (phaseModes (Equiv.sumComm I A)) using 1
  ext ⟨a,i⟩ ⟨b,j⟩
  rcases a <;> rcases b <;> rfl

private theorem omega_dsum {I A : Type} [DecidableEq I] [DecidableEq A] :
    Omega (I ⊕ A) = dsum (Omega I) (Omega A) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  rcases a <;> rcases b <;> simp [Omega,dsum]

private theorem cplx_mul_modes {I J K : Type} [Fintype J] (X : Matrix I J ℝ) (Y : Matrix J K ℝ) :
    cplx (X*Y) = cplx X * cplx Y := Matrix.map_mul (f := Complex.ofRealHom)

private theorem dsum_transpose_modes {I J A B R : Type} [Zero R]
    (X : Matrix (I × Fin 2) (J × Fin 2) R) (Y : Matrix (A × Fin 2) (B × Fin 2) R) :
    (dsum X Y).transpose = dsum X.transpose Y.transpose := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases i <;> cases j <;> rfl

theorem physical_reference_block {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    [DecidableEq I] [DecidableEq J] [DecidableEq A]
    {X : Matrix (J × Fin 2) (I × Fin 2) ℝ} {Y : OscillatorCovariance J}
    (h : IsPhysicalChannel X Y) :
    IsPhysicalChannel (referenceBlock X (1 : OscillatorCovariance A))
      (referenceBlock Y (0 : OscillatorCovariance A)) := by
  have hL : referenceBlock X (1 : OscillatorCovariance A) = dsum X (1 : OscillatorCovariance A) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rcases i <;> rcases j <;> rfl
  have hB : referenceBlock Y (0 : OscillatorCovariance A) = dsum Y (0 : OscillatorCovariance A) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rcases i <;> rcases j <;> rfl
  rw [hL,hB]
  refine ⟨by rw [dsum_transpose_modes,h.1,transpose_zero],?_⟩
  rw [dsum_transpose_modes,Matrix.transpose_one,omega_dsum,omega_dsum,
    dsum_mul_rect,dsum_mul_rect,one_mul,mul_one]
  convert dsum_psd_left (A := A) _ h.2 using 1
  ext ⟨i,a⟩ ⟨j,b⟩
  cases i <;> cases j <;> simp [dsum,cplx,Matrix.smul_apply,smul_eq_mul]

def appendMap {I : Type} [DecidableEq I] (A : Type) :
    Matrix ((I ⊕ A) × Fin 2) (I × Fin 2) ℝ :=
  fun a b => match a.1 with
    | Sum.inl i => (1 : OscillatorCovariance I) (i,a.2) b
    | Sum.inr _ => 0

theorem appendMap_congruence {I A : Type} [Fintype I] [DecidableEq I] (V : OscillatorCovariance I) :
    appendMap (I := I) A * V * (appendMap (I := I) A).transpose = dsum V (0 : OscillatorCovariance A) := by
  have h (a : (I ⊕ A) × Fin 2) (b : I × Fin 2) :
      (appendMap (I := I) A * V) a b = (match a.1 with | .inl i => V (i,a.2) b | .inr _ => 0) := by
    rcases a with ⟨a,k⟩
    rcases a <;> simp [Matrix.mul_apply,appendMap,Matrix.one_apply,ite_mul,Finset.sum_ite_eq]
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.mul_apply]
  simp only [h,Matrix.transpose_apply]
  rcases i <;> rcases j <;>
    simp [appendMap,dsum,Matrix.one_apply,mul_ite,Finset.sum_ite_eq']

theorem appendMap_physical {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    {V : OscillatorCovariance A} (hV : IsValidCov V) :
    IsPhysicalChannel (appendMap (I := I) A) (dsum (0 : OscillatorCovariance I) V) := by
  refine ⟨by rw [dsum_transpose_modes,transpose_zero,hV.1],?_⟩
  rw [appendMap_congruence,omega_dsum]
  convert dsum_psd_right (I := I) _ hV.2 using 1
  ext ⟨i,a⟩ ⟨j,b⟩
  cases i <;> cases j <;> simp [dsum,cplx,Matrix.smul_apply,smul_eq_mul]

theorem SepReach.append_local {s : ℕ} {I O A : Type} [Fintype I] [Fintype O] [Fintype A]
    [DecidableEq I] [DecidableEq O] [DecidableEq A]
    {own₀ : I → Fin (s+1)} {V₀ : OscillatorCovariance I} {own : O → Fin (s+1)}
    {V : OscillatorCovariance O} (hV : SepReach own₀ V₀ O own V) (site : Fin (s+1))
    {W : OscillatorCovariance A} (hW : IsValidCov W) :
    SepReach own₀ V₀ (O ⊕ A) (Sum.elim own (fun _ => site)) (dsum V W) := by
  have he : channelAll (appendMap (I := O) A) (dsum (0 : OscillatorCovariance O) W) V = dsum V W := by
    rw [channelAll,appendMap_congruence]
    ext ⟨i,a⟩ ⟨j,b⟩
    cases i <;> cases j <;> simp [dsum]
  rw [← he]
  refine hV.channel (Sum.elim own (fun _ : A => site)) (appendMap (I := O) A)
    (dsum (0 : OscillatorCovariance O) W) (appendMap_physical hW) ?_ ?_
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    cases i with
    | inl i =>
      change (1 : OscillatorCovariance O) (i,a) (j,b) = 0
      exact Matrix.one_apply_ne (fun h' => h (congrArg (own ∘ Prod.fst) h'))
    | inr i => rfl
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    rcases i with i | i <;> rcases j with j | j <;> try rfl
    exact (h rfl).elim

end GaussRepeaterNoGo.BranchVerification

open Matrix
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorCovariance)
open GaussEITomo (IsValidCov)

namespace GaussRepeaterNoGo.BranchVerification

def linkSourceModes (N s L M : ℕ) (l : Fin (s+1)) :
    (Fin (chainKeptCounts N s L l) ⊕ Fin (chainSentCounts N s M l)) ↪
      (ChainMode N s L M ⊕ Fin N) where
  toFun a := chainLinkEquiv N s L M (Sum.inl ⟨l,a⟩)
  inj' := by
    intro a b h
    have h' := Sum.inl.inj ((chainLinkEquiv N s L M).injective h)
    cases h'
    rfl

def terminalSourceModes (N s L M : ℕ) :
    Fin L ↪ (ChainMode N s L M ⊕ Fin N) where
  toFun a := chainLinkEquiv N s L M (Sum.inr a)
  inj' := by
    intro a b h
    exact Sum.inr.inj ((chainLinkEquiv N s L M).injective h)

def chainLinkQuadratureEquiv (N s L M : ℕ) :
    ((TotalLinkMode N s L M ⊕ Fin L) × Fin 2) ≃
      ((ChainMode N s L M ⊕ Fin N) × Fin 2) :=
  Equiv.prodCongr (chainLinkEquiv N s L M) (Equiv.refl _)

noncomputable def transportedAmplitude (N s L M : ℕ) (γ : Fin (s+2) → ℝ) :
    (ChainMode N s L M ⊕ Fin N) × Fin 2 → ℝ
  | (Sum.inl (Sum.inr (Sum.inr (l,_))),_) => Real.sqrt (γ l.succ.castSucc)
  | _ => 1

def transportedNoise (N s L M : ℕ) (γ : Fin (s+2) → ℝ) :
    (ChainMode N s L M ⊕ Fin N) × Fin 2 → ℝ
  | (Sum.inl (Sum.inr (Sum.inr (l,_))),_) => 1 - γ l.succ.castSucc
  | _ => 0

private theorem transmitted_amplitude_diagonal (N s L M : ℕ) (γ : Fin (s+2) → ℝ) :
    referenceBlock (transX N s L M γ) (1 : OscillatorCovariance (Fin N)) =
      Matrix.diagonal (transportedAmplitude N s L M γ) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i with i | i <;> rcases j with j | j <;> try simp [referenceBlock, Matrix.diagonal_apply]
  · cases i with
    | inl i => simp [transX,transportedAmplitude,Matrix.diagonal_apply,Prod.mk.injEq]
    | inr i => cases i <;> simp [transX,transportedAmplitude,Matrix.diagonal_apply,Prod.mk.injEq]
  · simp [Matrix.one_apply,Matrix.diagonal_apply,Prod.mk.injEq,transportedAmplitude]

private theorem transmitted_noise_diagonal (N s L M : ℕ) (γ : Fin (s+2) → ℝ) :
    referenceBlock (transY N s L M γ) (0 : OscillatorCovariance (Fin N)) =
      Matrix.diagonal (transportedNoise N s L M γ) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i with i | i <;> rcases j with j | j <;> try simp [referenceBlock, Matrix.diagonal_apply]
  · cases i with
    | inl i => simp [transY,transportedNoise,Matrix.diagonal_apply,Prod.mk.injEq]
    | inr i => cases i <;> simp [transY,transportedNoise,Matrix.diagonal_apply,Prod.mk.injEq]
  · simp [Matrix.diagonal_apply,Prod.mk.injEq,transportedNoise]

theorem covariance_transmission_diagonal (N s L M : ℕ) (γ : Fin (s+2) → ℝ)
    (V : OscillatorCovariance (ChainMode N s L M ⊕ Fin N)) :
    channelAll (referenceBlock (transX N s L M γ) (1 : OscillatorCovariance (Fin N)))
      (referenceBlock (transY N s L M γ) (0 : OscillatorCovariance (Fin N))) V =
      Matrix.diagonal (transportedAmplitude N s L M γ) * V *
        Matrix.diagonal (transportedAmplitude N s L M γ) +
        Matrix.diagonal (transportedNoise N s L M γ) := by
  rw [transmitted_amplitude_diagonal,transmitted_noise_diagonal,channelAll,Matrix.diagonal_transpose]

def linkQuadratureEmbedding (N s L M : ℕ) (l : Fin (s+1)) :
    (Fin (chainKeptCounts N s L l) ⊕ Fin (chainSentCounts N s M l)) × Fin 2 ↪
      (ChainMode N s L M ⊕ Fin N) × Fin 2 :=
  ⟨fun a => (linkSourceModes N s L M l a.1,a.2),fun a b h =>
    Prod.ext ((linkSourceModes N s L M l).injective (congrArg Prod.fst h)) (congrArg (fun c : (ChainMode N s L M ⊕ Fin N) × Fin 2 => c.2) h)⟩

def terminalQuadratureEmbedding (N s L M : ℕ) : Fin L × Fin 2 ↪
    (ChainMode N s L M ⊕ Fin N) × Fin 2 :=
  ⟨fun a => (terminalSourceModes N s L M a.1,a.2), fun a b h =>
    Prod.ext ((terminalSourceModes N s L M).injective (congrArg Prod.fst h)) (congrArg (fun c : (ChainMode N s L M ⊕ Fin N) × Fin 2 => c.2) h)⟩

def incomingProbeBlock (N s L M : ℕ)
    (V : OscillatorCovariance (ChainMode N s L M ⊕ Fin N)) : OscillatorCovariance (Fin N ⊕ Fin N) :=
  V.submatrix (linkQuadratureEmbedding N s L M 0) (linkQuadratureEmbedding N s L M 0)

def preparedLinkCovariances (N s L M : ℕ)
    (seed : OscillatorCovariance (Fin N ⊕ Fin N))
    (V : OscillatorCovariance (ChainMode N s L M ⊕ Fin N)) :
    ∀ l : Fin (s+1), OscillatorCovariance
      (Fin (chainKeptCounts N s L l) ⊕ Fin (chainSentCounts N s M l)) :=
  Fin.cases seed (fun l => V.submatrix (linkQuadratureEmbedding N s L M l.succ)
    (linkQuadratureEmbedding N s L M l.succ))

def preparedTerminalCovariance (N s L M : ℕ)
    (V : OscillatorCovariance (ChainMode N s L M ⊕ Fin N)) : OscillatorCovariance (Fin L) :=
  V.submatrix (terminalQuadratureEmbedding N s L M) (terminalQuadratureEmbedding N s L M)

theorem preparedLinkCovariances_valid (N s L M : ℕ)
    (seed : OscillatorCovariance (Fin N ⊕ Fin N)) (V : OscillatorCovariance (ChainMode N s L M ⊕ Fin N))
    (hSeed : IsValidCov seed) (hV : IsValidCov V) :
    ∀ l, IsValidCov (preparedLinkCovariances N s L M seed V l) := by
  intro l
  induction l using Fin.cases with
  | zero => exact hSeed
  | succ l => exact valid_covariance_subsystem (linkSourceModes N s L M l.succ) V hV

theorem preparedTerminalCovariance_valid (N s L M : ℕ)
    (V : OscillatorCovariance (ChainMode N s L M ⊕ Fin N)) (hV : IsValidCov V) :
    IsValidCov (preparedTerminalCovariance N s L M V) :=
  valid_covariance_subsystem (terminalSourceModes N s L M) V hV

private theorem transmitted_link_restriction (N s L M : ℕ) (γ : Fin (s+2) → ℝ)
    (V : OscillatorCovariance (ChainMode N s L M ⊕ Fin N))
    (seed : OscillatorCovariance (Fin N ⊕ Fin N))
    (hProbe : incomingProbeBlock N s L M V = attenB (γ 0) seed) (l : Fin (s+1)) :
    (channelAll (referenceBlock (transX N s L M γ) (1 : OscillatorCovariance (Fin N)))
      (referenceBlock (transY N s L M γ) (0 : OscillatorCovariance (Fin N))) V).submatrix
        (linkQuadratureEmbedding N s L M l) (linkQuadratureEmbedding N s L M l) =
      attenB (γ l.castSucc) (preparedLinkCovariances N s L M seed V l) := by
  rw [covariance_transmission_diagonal,diagonal_transport_submatrix]
  induction l using Fin.cases with
  | zero =>
    have ha : transportedAmplitude N s L M γ ∘ linkQuadratureEmbedding N s L M 0 = 1 := by
      funext ⟨i,a⟩
      cases i <;> rfl
    have hb : transportedNoise N s L M γ ∘ linkQuadratureEmbedding N s L M 0 = 0 := by
      funext ⟨i,a⟩
      cases i <;> rfl
    rw [ha,hb]
    simp only [Pi.one_def,Pi.zero_def,Matrix.diagonal_one,Matrix.diagonal_zero,one_mul,mul_one,add_zero]
    exact hProbe
  | succ l =>
    have ha : transportedAmplitude N s L M γ ∘ linkQuadratureEmbedding N s L M l.succ =
      (fun a => a.1.elim (fun _ => 1) (fun _ => Real.sqrt (γ l.succ.castSucc))) := by
      funext ⟨i,a⟩
      cases i <;> rfl
    have hb : transportedNoise N s L M γ ∘ linkQuadratureEmbedding N s L M l.succ =
      (fun a => a.1.elim (fun _ => 0) (fun _ => 1 - γ l.succ.castSucc)) := by
      funext ⟨i,a⟩
      cases i <;> rfl
    rw [ha,hb]
    exact diagonal_transport_link_eq_attenB _ _

/-- After the lossy transmissions, the actual covariance is the link array
of the cut theorem together with the last repeater's local ancillary block. -/
theorem transmitted_chain_covariance (N s L M : ℕ) (γ : Fin (s+2) → ℝ)
    (V : OscillatorCovariance (ChainMode N s L M ⊕ Fin N))
    (hLocal : OwnershipBlockDiagonal
      (preparationOwner (ownBefore (N := N) (s := s) (L := L) (M := M))) V)
    (seed : OscillatorCovariance (Fin N ⊕ Fin N))
    (hProbe : incomingProbeBlock N s L M V = attenB (γ 0) seed) :
    let f := chainLinkQuadratureEquiv N s L M
    (channelAll (referenceBlock (transX N s L M γ) (1 : OscillatorCovariance (Fin N)))
      (referenceBlock (transY N s L M γ) (0 : OscillatorCovariance (Fin N))) V).submatrix f f =
      dsum (linkQCM (fun l => γ l.castSucc) (preparedLinkCovariances N s L M seed V))
        (preparedTerminalCovariance N s L M V) := by
  dsimp only
  let f := chainLinkQuadratureEquiv N s L M
  let W := channelAll (referenceBlock (transX N s L M γ) (1 : OscillatorCovariance (Fin N)))
      (referenceBlock (transY N s L M γ) (0 : OscillatorCovariance (Fin N))) V
  let Y := W.submatrix f f
  have hD : OwnershipBlockDiagonal (chainLinkBlock ∘ Prod.fst) Y := by
    change OwnershipBlockDiagonal _ (W.submatrix f.toEmbedding f.toEmbedding)
    unfold W
    rw [covariance_transmission_diagonal,diagonal_transport_submatrix f.toEmbedding]
    exact diagonal_transport_link_blocks _ _ _ _ (prepared_chain_reindex_blockDiagonal V hLocal)
  let blocks (p : Fin (s+1)) := attenB (γ p.castSucc) (preparedLinkCovariances N s L M seed V p)
  have ht : W.submatrix (terminalQuadratureEmbedding N s L M) (terminalQuadratureEmbedding N s L M) =
      preparedTerminalCovariance N s L M V := by
    unfold W
    rw [covariance_transmission_diagonal,diagonal_transport_submatrix]
    have ha : transportedAmplitude N s L M γ ∘ terminalQuadratureEmbedding N s L M = 1 := by
      funext a
      rfl
    have hb : transportedNoise N s L M γ ∘ terminalQuadratureEmbedding N s L M = 0 := by
      funext a
      rfl
    simp [ha,hb,Pi.one_def,Pi.zero_def,preparedTerminalCovariance]
  change Y = _
  ext ⟨a,k⟩ ⟨b,l⟩
  rcases a with ⟨p,a⟩ | a <;> rcases b with ⟨q,b⟩ | b
  · by_cases h : p=q
    · subst q
      change (W.submatrix (linkQuadratureEmbedding N s L M p) (linkQuadratureEmbedding N s L M p))
        (a,k) (b,l) = (Matrix.blockDiagonal' blocks) ⟨p,(a,k)⟩ ⟨p,(b,l)⟩
      rw [transmitted_link_restriction N s L M γ V seed hProbe,Matrix.blockDiagonal'_apply_eq]
    · change Y (Sum.inl ⟨p,a⟩,k) (Sum.inl ⟨q,b⟩,l) = (Matrix.blockDiagonal' blocks) ⟨p,(a,k)⟩ ⟨q,(b,l)⟩
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
      exact hD _ _ (fun h' => h (Sum.inl.inj h'))
  · exact hD _ _ (by simp [chainLinkBlock,Function.comp_apply])
  · exact hD _ _ (by simp [chainLinkBlock,Function.comp_apply])
  · exact congrFun (congrFun ht (a,k)) (b,l)

end GaussRepeaterNoGo.BranchVerification

open Matrix
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorCovariance OscillatorKernel)
open QAlgorithms.Papers.Independent.Dependency50.P33 (tensorApply)

namespace GaussRepeaterNoGo.BranchVerification

theorem gaussian_reference_channel_covariance_exact {I O A : Type}
    [Fintype I] [Fintype O] [Fintype A] [DecidableEq A]
    (WI : WeylKernelAction I) (WO : WeylKernelAction O) (WA : WeylKernelAction A)
    (WIA : WeylKernelAction (I ⊕ A)) (WOA : WeylKernelAction (O ⊕ A))
    (L : Matrix (O × Fin 2) (I × Fin 2) ℝ) (B : OscillatorCovariance O)
    (d : O × Fin 2 → ℝ) (T : OscillatorKernel I → OscillatorKernel O)
    (hT : IsGaussianChannel L B d T) (hB : B.transpose = B)
    {X : Matrix (Occupation I × Occupation A) (Occupation I × Occupation A) ℂ}
    (hX : JointGaussianData X) :
    (gaussian_reference_branch_channel WI WO WA WIA WOA L B d T hT hX).covariance =
      channelAll (referenceBlock L (1 : OscillatorCovariance A))
        (referenceBlock B (0 : OscillatorCovariance A)) hX.covariance := by
  let L' := referenceBlock L (1 : OscillatorCovariance A)
  let B' := referenceBlock B (0 : OscillatorCovariance A)
  have hB' : B'.transpose = B' := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rcases i with i | i <;> rcases j with j | j <;> try rfl
    exact congrFun (congrFun hB (i,a)) (j,b)
  let C := channelAll L' B' hX.covariance
  have hC : C.transpose = C := by
    simp [C,channelAll,Matrix.transpose_mul,hB',hX.symmetric,Matrix.mul_assoc]
  change (1/2 : ℝ) • (C + C.transpose) = C
  rw [hC,← two_smul ℝ C,smul_smul]
  norm_num

noncomputable def injectedAmplitude {N s L M : ℕ} (γ : ℝ) :
    (ChainMode N s L M ⊕ Fin N) × Fin 2 → ℝ
  | (Sum.inl (Sum.inl _),_) => Real.sqrt γ
  | (Sum.inl (Sum.inr _),_) => 0
  | (Sum.inr _,_) => 1

def injectedSource {N s L M : ℕ} :
    (ChainMode N s L M ⊕ Fin N) × Fin 2 → Option ((Fin N ⊕ Fin N) × Fin 2)
  | (Sum.inl (Sum.inl i),k) => some (Sum.inl i,k)
  | (Sum.inl (Sum.inr _),_) => none
  | (Sum.inr i,k) => some (Sum.inr i,k)

private theorem injection_rows {N s L M : ℕ} (γ : ℝ) (i : (ChainMode N s L M ⊕ Fin N) × Fin 2)
    (j : (Fin N ⊕ Fin N) × Fin 2) :
    referenceBlock (injX N s L M γ) (1 : OscillatorCovariance (Fin N)) i j =
      if injectedSource i = some j then injectedAmplitude γ i else 0 := by
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  rcases i with (i | i) | i <;> rcases j with j | j <;>
    simp [referenceBlock,injX,injectedSource,injectedAmplitude,Matrix.one_apply,Prod.mk.injEq]

private theorem injection_noise {N s L M : ℕ} (γ : ℝ) :
    referenceBlock (injY N s L M γ) (0 : OscillatorCovariance (Fin N)) =
      Matrix.diagonal (fun (a : (ChainMode N s L M ⊕ Fin N) × Fin 2) =>
        match a.1 with | .inl (.inl _) => 1-γ | .inl (.inr _) => 1 | .inr _ => 0) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    simp [referenceBlock,injY,Matrix.diagonal_apply,Prod.mk.injEq]

private theorem injection_congruence {N s L M : ℕ} (γ : ℝ)
    (V : OscillatorCovariance (Fin N ⊕ Fin N))
    (a b : (ChainMode N s L M ⊕ Fin N) × Fin 2) :
    (referenceBlock (injX N s L M γ) (1 : OscillatorCovariance (Fin N)) * V *
      (referenceBlock (injX N s L M γ) (1 : OscillatorCovariance (Fin N))).transpose) a b =
      (match injectedSource a, injectedSource b with
       | some u,some v => injectedAmplitude γ a * V u v * injectedAmplitude γ b
       | _,_ => 0) := by
  classical
  have h (j : (Fin N ⊕ Fin N) × Fin 2) :
      (referenceBlock (injX N s L M γ) (1 : OscillatorCovariance (Fin N)) * V) a j =
        (match injectedSource a with | some u => injectedAmplitude γ a * V u j | none => 0) := by
    rw [Matrix.mul_apply]
    simp_rw [injection_rows]
    cases ha : injectedSource a <;> simp [ite_mul,Finset.sum_ite_eq]
  rw [Matrix.mul_apply]
  simp_rw [h,Matrix.transpose_apply,injection_rows]
  cases ha : injectedSource a <;> cases hb : injectedSource b <;>
    simp [mul_ite,Finset.sum_ite_eq]

def receiverFirstSeed {N : ℕ} (V : OscillatorCovariance (Fin N ⊕ Fin N)) :
    OscillatorCovariance (Fin N ⊕ Fin N) :=
  V.submatrix (phaseModes (Equiv.sumComm (Fin N) (Fin N))) (phaseModes (Equiv.sumComm (Fin N) (Fin N)))

theorem receiverFirstSeed_valid {N : ℕ}
    (V : OscillatorCovariance (Fin N ⊕ Fin N)) (h : GaussEITomo.IsValidCov V) :
    GaussEITomo.IsValidCov (receiverFirstSeed V) :=
  valid_covariance_subsystem (Equiv.sumComm _ _).toEmbedding V h

theorem injection_covariance_separates_preparations {N s L M : ℕ} (γ : ℝ)
    (V : OscillatorCovariance (Fin N ⊕ Fin N)) :
    let U := channelAll (referenceBlock (injX N s L M γ) (1 : OscillatorCovariance (Fin N)))
      (referenceBlock (injY N s L M γ) (0 : OscillatorCovariance (Fin N))) V
    OwnershipBlockDiagonal
        (preparationOwner (ownBefore (N := N) (s := s) (L := L) (M := M))) U ∧
      incomingProbeBlock N s L M U = attenB γ (receiverFirstSeed V) := by
  classical
  dsimp only
  rw [channelAll,injection_noise]
  constructor
  · intro a b hab
    have hne : a ≠ b := fun h => hab (congrArg _ h)
    rw [Matrix.add_apply,Matrix.diagonal_apply_ne _ hne,injection_congruence]
    rcases a with ⟨a,k⟩
    rcases b with ⟨b,l⟩
    rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
      first | exact (hab rfl).elim | simp [injectedSource]
  · rw [← diagonal_transport_link_eq_attenB]
    ext ⟨i,k⟩ ⟨j,l⟩
    let Z := referenceBlock (injX N s L M γ) (1 : OscillatorCovariance (Fin N))
    let D : OscillatorCovariance (ChainMode N s L M ⊕ Fin N) := Matrix.diagonal
      (fun a => match a.1 with | .inl (.inl _) => 1-γ | .inl (.inr _) => 1 | .inr _ => 0)
    let f := linkQuadratureEmbedding N s L M 0
    change (Z * V * Z.transpose + D) (f (i,k)) (f (j,l)) = _
    rw [Matrix.add_apply]
    unfold Z
    rw [injection_congruence]
    rcases i with i | i <;> rcases j with j | j
    · change 1 * V (Sum.inr i,k) (Sum.inr j,l) * 1 + D (Sum.inr i,k) (Sum.inr j,l) = _
      simp [D,receiverFirstSeed,phaseModes,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.diagonal_apply,Prod.mk.injEq]
    · change 1 * V (Sum.inr i,k) (Sum.inl j,l) * Real.sqrt γ +
        D (Sum.inr i,k) (Sum.inl (Sum.inl j),l) = _
      simp [D,receiverFirstSeed,phaseModes,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.diagonal_apply]
    · change Real.sqrt γ * V (Sum.inl i,k) (Sum.inr j,l) * 1 +
        D (Sum.inl (Sum.inl i),k) (Sum.inr j,l) = _
      simp [D,receiverFirstSeed,phaseModes,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.diagonal_apply]
    · change Real.sqrt γ * V (Sum.inl i,k) (Sum.inl j,l) * Real.sqrt γ +
        D (Sum.inl (Sum.inl i),k) (Sum.inl (Sum.inl j),l) = _
      simp [D,receiverFirstSeed,phaseModes,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.diagonal_apply,Prod.mk.injEq]

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorCovariance)
open GaussEITomo (Omega)

namespace GaussRepeaterNoGo.BranchVerification

private def keepQuadrature {I : Type} {j : I} (a : {i : I // i ≠ j} × Fin 2) : I × Fin 2 :=
  (a.1.val,a.2)

private def restoreModes {I : Type} [DecidableEq I] (j : I) :
    Matrix (I × Fin 2) ({i : I // i ≠ j} × Fin 2) ℝ :=
  fun a b => if a = keepQuadrature b then 1 else 0

private def resetVacuum {I : Type} [DecidableEq I] (j : I) : OscillatorCovariance I :=
  Matrix.diagonal (fun a => if a.1 = j then 1 else 0)

private theorem keepQuadrature_injective {I : Type} {j : I} :
    Function.Injective (keepQuadrature (I := I) (j := j)) := by
  rintro ⟨⟨i,hi⟩,a⟩ ⟨⟨k,hk⟩,b⟩ h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  change i = k at h₁
  change a = b at h₂
  subst k
  subst b
  rfl

private theorem restore_congr_apply {I : Type} [Fintype I] [DecidableEq I]
    (j : I) (M : OscillatorCovariance {i : I // i ≠ j}) (a b : I × Fin 2) :
    (restoreModes j * M * (restoreModes j).transpose) a b =
      if ha : a.1 ≠ j then if hb : b.1 ≠ j then M (⟨a.1,ha⟩,a.2) (⟨b.1,hb⟩,b.2) else 0 else 0 := by
  classical
  have hrow (c : I × Fin 2) (hc : c.1 ≠ j) (k : {i : I // i ≠ j} × Fin 2) :
      restoreModes j c k = if (⟨c.1,hc⟩,c.2) = k then 1 else 0 := by
    unfold restoreModes
    change (if keepQuadrature (⟨c.1,hc⟩,c.2) = keepQuadrature k then 1 else 0) = _
    simp only [keepQuadrature_injective.eq_iff]
  have hzero (c : I × Fin 2) (hc : c.1 = j) (k : {i : I // i ≠ j} × Fin 2) :
      restoreModes j c k = 0 := by
    unfold restoreModes
    rw [if_neg]
    exact fun he => k.1.property ((congrArg Prod.fst he).symm.trans hc)
  by_cases ha : a.1 = j
  · simp [Matrix.mul_apply,hzero _ ha,ha]
  by_cases hb : b.1 = j
  · simp [Matrix.mul_apply,hzero _ hb,hb]
  simp [Matrix.mul_apply,hrow a ha,hrow b hb,ha,hb,ite_mul,mul_ite,
    Finset.sum_ite_eq,Finset.sum_ite_eq']

private theorem physical_restore_vacuum {I : Type} [Fintype I] [DecidableEq I] (j : I) :
    IsPhysicalChannel (restoreModes j) (resetVacuum j) := by
  classical
  refine ⟨Matrix.diagonal_transpose _,?_⟩
  let q : Matrix (I × Fin 2) Unit ℂ := fun a _ => if a.1 = j then if a.2 = 0 then 1 else -Complex.I else 0
  have hqq (a b : I × Fin 2) : (q * qᴴ) a b = q a () * star (q b ()) := by
    rw [Matrix.mul_apply,Fintype.sum_unique,Matrix.conjTranspose_apply]
  have he : cplx (resetVacuum j) + Complex.I • cplx (Omega I) -
      Complex.I • cplx (restoreModes j * Omega {i : I // i ≠ j} * (restoreModes j).transpose) =
      q * qᴴ := by
    ext ⟨a,k⟩ ⟨b,l⟩
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul, cplx,Matrix.map_apply,
      hqq,q,resetVacuum]
    rw [show ((restoreModes j * Omega {i : I // i ≠ j} * (restoreModes j).transpose) (a,k) (b,l)) =
      if ha : a ≠ j then if hb : b ≠ j then Omega {i : I // i ≠ j} (⟨a,ha⟩,k) (⟨b,hb⟩,l) else 0 else 0
      from restore_congr_apply j _ (a,k) (b,l)]
    by_cases ha : a = j <;> by_cases hb : b = j
    · subst a
      subst b
      fin_cases k <;> fin_cases l <;> simp [Omega,Matrix.diagonal_apply,Complex.star_def,Complex.I_mul_I]
    · have hab : a ≠ b := fun h => hb (h.symm.trans ha)
      simp [Omega,Matrix.diagonal_apply,ha,hb,hab,Ne.symm hb]
    · have hab : a ≠ b := fun h => ha (h.trans hb)
      simp [Omega,Matrix.diagonal_apply,ha,hb,hab]
    · simp [Omega,Matrix.diagonal_apply,ha,hb,Subtype.mk.injEq]
  rw [he]
  exact Matrix.posSemidef_self_mul_conjTranspose q

private theorem restore_homodyne_covariance {I : Type} [Fintype I] [DecidableEq I]
    (j : I) (V : OscillatorCovariance I) (hV : V.transpose = V) :
    channelAll (restoreModes j) (resetVacuum j) (homodyneAll j V) = homodyneResetCovariance j V := by
  classical
  let E : OscillatorCovariance I := Matrix.diagonal (fun a => if a.1 = j then 0 else 1)
  let k := (j, (0 : Fin 2))
  let q := fun a => V k a
  let D := V - (V k k)⁻¹ • vecMulVec q q
  change restoreModes j * homodyneAll j V * (restoreModes j).transpose + resetVacuum j =
    E * D * E + resetVacuum j
  congr 1
  ext a b
  rw [restore_congr_apply,Matrix.mul_diagonal]
  rw [Matrix.diagonal_mul]
  by_cases ha : a.1 = j <;> by_cases hb : b.1 = j
  · simp [ha,hb,E]
  · simp [ha,hb,E]
  · simp [ha,hb,E]
  · have ht : V a k = V k a := congrFun (congrFun hV k) a
    simp [ha,hb,E,homodyneAll,D,k,q,vecMulVec,ht,div_eq_mul_inv]
    ring

/-- Homodyne detection with reset can be represented in the paper's
separable reachability relation by removing the measured mode and then
restoring a local vacuum in its place. -/
theorem SepReach.homodyne_reset {s : ℕ} {I O : Type} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] {own₀ : I → Fin (s+1)} {V₀ : OscillatorCovariance I}
    {own : O → Fin (s+1)} {V : OscillatorCovariance O}
    (h : SepReach own₀ V₀ O own V) (hV : V.transpose = V) (j : O) :
    SepReach own₀ V₀ O own (homodyneResetCovariance j V) := by
  classical
  rw [← restore_homodyne_covariance j V hV]
  refine SepReach.channel own (restoreModes j) (resetVacuum j) (h.homodyne j)
    (physical_restore_vacuum j) ?_ ?_
  · intro a b hab
    unfold restoreModes
    apply if_neg
    intro hEq
    exact hab (congrArg (fun p : O × Fin 2 => own p.1) hEq)
  · intro a b hab
    exact Matrix.diagonal_apply_ne _ (fun hEq => hab (congrArg (own ∘ Prod.fst) hEq))

end GaussRepeaterNoGo.BranchVerification

open MeasureTheory Matrix
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State tensorApply)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel oscillatorCharacteristic OscillatorCovariance)

namespace GaussRepeaterNoGo.BranchVerification

private noncomputable def noiseSym {I : Type} (Y : OscillatorCovariance I) : OscillatorCovariance I :=
  (1/2 : ℝ) • (Y + Y.transpose)

private theorem referenceBlock_transpose_local {I A : Type}
    (L : OscillatorCovariance I) (D : OscillatorCovariance A) :
    (referenceBlock L D).transpose = referenceBlock L.transpose D.transpose := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases i <;> cases j <;> rfl

private theorem referenceBlock_noiseSym {I A : Type} (Y : OscillatorCovariance I) :
    (1/2 : ℝ) • (referenceBlock Y (0 : OscillatorCovariance A) +
      (referenceBlock Y (0 : OscillatorCovariance A)).transpose) =
      referenceBlock (noiseSym Y) (0 : OscillatorCovariance A) := by
  rw [referenceBlock_transpose_local,Matrix.transpose_zero]
  ext ⟨i,a⟩ ⟨j,b⟩
  cases i <;> cases j <;> simp [referenceBlock,noiseSym]

/-- Once the quantum noise inequality is supplied, every adaptive local
Gaussian operation extends the separable covariance path of a probe. -/
theorem glocc_reference_covariance_reachable {I A J : Type}
    [Fintype I] [Fintype A] [Fintype J] [DecidableEq I] [DecidableEq A] [DecidableEq J]
    {r s k : ℕ} (own : I → Option (Fin r))
    (ownJ : J → Fin (s+1)) (VJ : OscillatorCovariance J)
    (ownAll : I ⊕ A → Fin (s+1))
    (hOwn : ∀ i j, own i = own j → ownAll (.inl i) = ownAll (.inl j))
    (WI : WeylKernelAction I) (WA : WeylKernelAction A) (WIA : WeylKernelAction (I ⊕ A))
    (hC : ∀ σ : State (Occupation (I ⊕ A)), Continuous (oscillatorCharacteristic σ.coefficients))
    (hZero : ∀ m n, displacementMatrix 0 m n = if m = n then 1 else 0)
    (hVar : ∀ {X : Matrix (Occupation I × Occupation A) (Occupation I × Occupation A) ℂ}
      (hX : JointGaussianData X) (a : JointQuadrature I A), 0 < hX.covariance a a)
    (hPhysical : ∀ (L B : OscillatorCovariance I) (d : I × Fin 2 → ℝ)
      (T : OscillatorKernel I → OscillatorKernel I), IsGaussianChannel L B d T →
      IsPhysicalChannel (referenceBlock L (1 : OscillatorCovariance A))
        (referenceBlock ((1/2 : ℝ) • (B + B.transpose)) (0 : OscillatorCovariance A)))
    {T : (Fin k → ℝ) → OscillatorKernel I → OscillatorKernel I}
    (hT : IsGLOCC own k T)
    {X : Matrix (Occupation I × Occupation A) (Occupation I × Occupation A) ℂ}
    (hX : JointGaussianData X) (hP : SepReach ownJ VJ (I ⊕ A) ownAll hX.covariance) :
    NestedRecordAE k (fun x => ∃ hY : JointGaussianData (tensorApply (T x) X),
      SepReach ownJ VJ (I ⊕ A) ownAll hY.covariance) := by
  classical
  refine glocc_reference_preserves_nested own
    (fun Y => ∃ hY : JointGaussianData Y, SepReach ownJ VJ (I ⊕ A) ownAll hY.covariance)
    ?_ ?_ hT ⟨hX,hP⟩
  · intro G p hG Y hY
    obtain ⟨L,B,d,hGauss,hL,hB,_⟩ := hG
    obtain ⟨hY,hYr⟩ := hY
    let Z := gaussian_reference_branch_channel WI WI WA WIA WIA L B d G hGauss hY
    let X' := referenceBlock L (1 : OscillatorCovariance A)
    let B' := referenceBlock B (0 : OscillatorCovariance A)
    let C := X' * hY.covariance * X'.transpose
    have hC' : C.transpose = C := by simp [C, Matrix.mul_assoc,hY.symmetric]
    have he : Z.covariance = channelAll X' (referenceBlock (noiseSym B) 0) hY.covariance := by
      change (1/2 : ℝ) • ((C + B') + (C + B').transpose) =
        C + referenceBlock (noiseSym B) 0
      rw [Matrix.transpose_add,hC']
      have h := referenceBlock_noiseSym (A := A) B
      change (1/2 : ℝ) • (B' + B'.transpose) = _ at h
      rw [← h,show (C + B') + (C + B'.transpose) = (2 : ℝ) • C + (B' + B'.transpose) by
        rw [two_smul]; abel,smul_add,smul_smul]
      norm_num
    refine ⟨Z,?_⟩
    rw [he]
    refine SepReach.channel ownAll X' (referenceBlock (noiseSym B) 0) hYr
      (hPhysical L B d G hGauss) ?_ ?_
    · intro ⟨a,i⟩ ⟨b,j⟩ hab
      rcases a with a | a <;> rcases b with b | b
      · have h : own a ≠ some p ∨ own b ≠ some p := by
          by_cases ha : own a = some p
          · exact Or.inr (fun hb => hab (hOwn a b (ha.trans hb.symm)))
          · exact Or.inl ha
        rw [show X' (.inl a,i) (.inl b,j) = L (a,i) (b,j) by rfl,hL _ _ h,if_neg]
        exact fun h => hab (congrArg (ownAll ∘ Sum.inl ∘ Prod.fst) h)
      · rfl
      · rfl
      · change (1 : OscillatorCovariance A) (a,i) (b,j) = 0
        rw [Matrix.one_apply_ne]
        exact fun h => hab (congrArg (ownAll ∘ Sum.inr ∘ Prod.fst) h)
    · intro ⟨a,i⟩ ⟨b,j⟩ hab
      rcases a with a | a <;> rcases b with b | b
      · have h : own a ≠ some p ∨ own b ≠ some p := by
          by_cases ha : own a = some p
          · exact Or.inr (fun hb => hab (hOwn a b (ha.trans hb.symm)))
          · exact Or.inl ha
        simp [referenceBlock,noiseSym,hB (a,i) (b,j) h,
          hB (b,j) (a,i) (Or.symm h)]
      · rfl
      · rfl
      · rfl
  · intro j _ H hH Y hY
    obtain ⟨hY,hYr⟩ := hY
    filter_upwards [gaussian_reference_branch_homodyne_with_covariance WI WA WIA j H hH
      hC hZero hY (hVar hY (Sum.inl j,0))] with x hx
    obtain ⟨Z,hZ⟩ := hx
    refine ⟨Z,?_⟩
    rw [hZ]
    exact GaussRepeaterNoGo.BranchVerification.SepReach.homodyne_reset hYr hY.symmetric (.inl j)

end GaussRepeaterNoGo.BranchVerification

open Matrix MeasureTheory
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorCovariance OscillatorKernel oscillatorCharacteristic)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State tensorApply)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open GaussEITomo (IsValidCov)

namespace GaussRepeaterNoGo.BranchVerification

theorem transmitted_chain_cut_reachable {N s L M : ℕ} (γ : Fin (s+2) → ℝ)
    (V : OscillatorCovariance (ChainMode N s L M ⊕ Fin N))
    (hLocal : OwnershipBlockDiagonal
      (preparationOwner (ownBefore (N := N) (s := s) (L := L) (M := M))) V)
    (seed : OscillatorCovariance (Fin N ⊕ Fin N))
    (hV : IsValidCov V)
    (hProbe : incomingProbeBlock N s L M V = attenB (γ 0) seed) :
    SepReach (linkOwner : TotalLinkMode N s L M → Fin (s+2))
      (linkQCM (fun l => γ l.castSucc) (preparedLinkCovariances N s L M seed V))
      (ChainMode N s L M ⊕ Fin N) extendedOwnerAfter
      (channelAll (referenceBlock (transX N s L M γ) (1 : OscillatorCovariance (Fin N)))
        (referenceBlock (transY N s L M γ) (0 : OscillatorCovariance (Fin N))) V) := by
  classical
  let f := chainLinkEquiv N s L M
  let g := chainLinkQuadratureEquiv N s L M
  let W := channelAll (referenceBlock (transX N s L M γ) (1 : OscillatorCovariance (Fin N)))
        (referenceBlock (transY N s L M γ) (0 : OscillatorCovariance (Fin N))) V
  let ownL : TotalLinkMode N s L M → Fin (s+2) := linkOwner
  let S := linkQCM (fun l => γ l.castSucc) (preparedLinkCovariances N s L M seed V)
  let D := preparedTerminalCovariance N s L M V
  have hD : IsValidCov D := preparedTerminalCovariance_valid N s L M V hV
  have he : W.submatrix g g = dsum S D := transmitted_chain_covariance N s L M γ V hLocal seed hProbe
  have h := GaussRepeaterNoGo.BranchVerification.SepReach.append_local (SepReach.refl (own₀ := ownL) (V₀ := S)) (Fin.last (s+1)) hD
  have hr := GaussRepeaterNoGo.BranchVerification.SepReach.select_modes h f.symm f.symm.injective
  have hOwn : (Sum.elim ownL (fun _ : Fin L => Fin.last (s+1))) ∘ f.symm = extendedOwnerAfter := by
    funext q
    have hh := extendedOwnerAfter_reindex N s L M (f.symm q)
    change extendedOwnerAfter (f (f.symm q)) = Sum.elim ownL (fun _ : Fin L => Fin.last (s+1)) (f.symm q) at hh
    rw [f.apply_symm_apply] at hh
    exact hh.symm
  have hW : (dsum S D).submatrix (phaseModes f.symm) (phaseModes f.symm) = W := by
    rw [← he]
    ext ⟨a,k⟩ ⟨b,l⟩
    change W (f (f.symm a),k) (f (f.symm b),l) = W (a,k) (b,l)
    rw [f.apply_symm_apply,f.apply_symm_apply]
  rw [hOwn,hW] at hr
  exact hr

def receiverSelect (N s L M : ℕ) (e : Fin N → Fin L) :
    Fin N ⊕ Fin N → ChainMode N s L M ⊕ Fin N
  | .inl a => .inl (.inr (.inl (Fin.last s,e a)))
  | .inr a => .inr a

noncomputable def receiverAmplitude (N : ℕ) (lam : ℝ) : (Fin N ⊕ Fin N) × Fin 2 → ℝ :=
  fun a => a.1.elim (fun _ => Real.sqrt lam) (fun _ => 1)

def receiverNoise (N : ℕ) (lam : ℝ) : (Fin N ⊕ Fin N) × Fin 2 → ℝ :=
  fun a => a.1.elim (fun _ => 1-lam) (fun _ => 0)

theorem receiverSelect_injective {N s L M : ℕ} {e : Fin N → Fin L} (he : Function.Injective e) :
    Function.Injective (receiverSelect N s L M e) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b <;>
    simp [receiverSelect,he.eq_iff] at h ⊢
  · exact h
  · exact h

private theorem receiverChannel_matrix {N s L M : ℕ} (e : Fin N → Fin L) (lam : ℝ) :
    referenceBlock (outX N s L M e lam) (1 : OscillatorCovariance (Fin N)) =
      Matrix.diagonal (receiverAmplitude N lam) * selectModes (receiverSelect N s L M e) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [Matrix.diagonal_mul]
  rcases i with i | i <;> rcases j with j | j <;>
    simp [referenceBlock,outX,receiverAmplitude,selectModes,phaseModes,receiverSelect,
      Matrix.one_apply,Prod.mk.injEq,mul_ite,eq_comm]

set_option maxHeartbeats 800000 in
theorem receiverCovariance_attenuation {N s L M : ℕ} (e : Fin N → Fin L) (lam : ℝ)
    (V : OscillatorCovariance (ChainMode N s L M ⊕ Fin N)) :
    receiverFirstSeed (channelAll (referenceBlock (outX N s L M e lam) (1 : OscillatorCovariance (Fin N)))
      (referenceBlock ((1-lam) • (1 : OscillatorCovariance (Fin N))) (0 : OscillatorCovariance (Fin N))) V) =
    attenB lam (V.submatrix (phaseModes (receiverSelect N s L M e ∘ (Equiv.sumComm (Fin N) (Fin N))))
       (phaseModes (receiverSelect N s L M e ∘ (Equiv.sumComm (Fin N) (Fin N))))) := by
  let α := receiverAmplitude N lam
  let β := receiverNoise N lam
  let p := receiverSelect N s L M e
  let g := Equiv.sumComm (Fin N) (Fin N)
  let swap : (Fin N ⊕ Fin N) × Fin 2 ↪ (Fin N ⊕ Fin N) × Fin 2 :=
    ⟨phaseModes g,phaseModes_injective g.injective⟩
  have hB : referenceBlock ((1-lam) • (1 : OscillatorCovariance (Fin N)))
      (0 : OscillatorCovariance (Fin N)) = Matrix.diagonal β := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rcases i with i | i <;> rcases j with j | j <;>
      simp [referenceBlock,β,receiverNoise,Matrix.diagonal_apply,Matrix.one_apply,Prod.mk.injEq,mul_ite]
  rw [channelAll,receiverChannel_matrix,hB,Matrix.transpose_mul,Matrix.diagonal_transpose]
  change receiverFirstSeed (Matrix.diagonal α * selectModes p * V *
    ((selectModes p).transpose * Matrix.diagonal α) + Matrix.diagonal β) = _
  rw [show Matrix.diagonal α * selectModes p * V *
      ((selectModes p).transpose * Matrix.diagonal α) =
      Matrix.diagonal α * (selectModes p * V * (selectModes p).transpose) * Matrix.diagonal α by
      simp only [Matrix.mul_assoc],selectModes_congruence]
  rw [← diagonal_transport_link_eq_attenB]
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [receiverFirstSeed,Matrix.submatrix_apply,Matrix.add_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  rcases i with i | i <;> rcases j with j | j <;>
    simp [α,β,g,p,phaseModes,receiverAmplitude,receiverNoise,Matrix.diagonal_apply,
      Prod.mk.injEq,Equiv.sumComm]

def senderEndpointEmbed {N s L M : ℕ} :
    Fin N ↪ {a : ChainMode N s L M ⊕ Fin N // extendedOwnerAfter a = (0 : Fin (s+2))} where
  toFun i := ⟨Sum.inr i,rfl⟩
  inj' := by
    intro i j hij
    exact Sum.inr.inj (congrArg Subtype.val hij)

def receiverEndpointEmbed {N s L M : ℕ} (e : Fin N → Fin L) (he : Function.Injective e) :
    Fin N ↪ {a : ChainMode N s L M ⊕ Fin N // extendedOwnerAfter a = Fin.last (s+1)} where
  toFun i := ⟨receiverSelect N s L M e (Sum.inl i),rfl⟩
  inj' := by
    intro i j hij
    exact Sum.inl.inj (receiverSelect_injective he (congrArg Subtype.val hij))

/-- The terminal selection and last fiber preserve the cut bound with the
last transmissivity multiplied in. -/
theorem receiverCovariance_fractional_extendible {N s L M : ℕ} (e : Fin N → Fin L)
    (he : Function.Injective e) (lam η : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (hLoss : ∀ W : OscillatorCovariance (Fin N ⊕ Fin N), FracExt W η →
      FracExt (attenB lam W) (lam*η))
    (V : OscillatorCovariance (ChainMode N s L M ⊕ Fin N))
    (hV : FracExt (nodePairQCM extendedOwnerAfter 0 (Fin.last (s+1)) V) η) :
    FracExt
      (receiverFirstSeed (channelAll (referenceBlock (outX N s L M e lam) (1 : OscillatorCovariance (Fin N)))
        (referenceBlock ((1-lam) • (1 : OscillatorCovariance (Fin N))) (0 : OscillatorCovariance (Fin N))) V))
      (lam*η) := by
  rw [receiverCovariance_attenuation]
  apply hLoss
  convert GaussRepeaterNoGo.BranchVerification.FracExt.subsystem senderEndpointEmbed (receiverEndpointEmbed e he) hV using 1
  ext ⟨i,a⟩ ⟨j,b⟩
  cases i <;> cases j <;> rfl

end GaussRepeaterNoGo.BranchVerification

open scoped ComplexOrder
open Matrix
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorCovariance)
open GaussEITomo (Omega IsValidCov)

namespace GaussRepeaterNoGo.BranchVerification

private theorem repeater_cplx_apply {m n : Type} (X : Matrix m n ℝ) (i : m) (j : n) :
    cplx X i j = (X i j : ℂ) := rfl

private theorem repeater_vacuum (B : Type) [Fintype B] [DecidableEq B] :
    IsValidCov (1 : OscillatorCovariance B) := by
  let L : Matrix (B × Fin 2) B ℂ := fun a b =>
    if a.1 = b then if a.2 = 0 then 1 else -Complex.I else 0
  have hL : L * Lᴴ = (1 : Matrix (B × Fin 2) (B × Fin 2) ℂ) + Complex.I • cplx (Omega B) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    rw [Matrix.mul_apply]
    have he (b' : B) : L (a,i) b' * Lᴴ b' (b,j) =
      if a = b' then L (a,i) a * Lᴴ a (b,j) else 0 := by
      by_cases h : a = b'
      · subst b'
        simp
      · simp [L, h]
    rw [show (∑ b', L (a,i) b' * Lᴴ b' (b,j)) =
        ∑ b' : B, (if a = b' then L (a,i) a * Lᴴ a (b,j) else 0) from
        Finset.sum_congr rfl (fun b' _ => he b')]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ a), Matrix.conjTranspose_apply]
    by_cases h : a = b
    · subst b
      have hidx : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      rcases hidx i with rfl | rfl <;> rcases hidx j with rfl | rfl <;>
        simp [L, Omega, repeater_cplx_apply, Matrix.one_apply, Complex.star_def, Complex.I_mul_I]
    · simp only [L, h, Ne.symm h, Prod.fst, Prod.snd, ite_false, ite_true, if_true, star_zero, mul_zero,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Omega, repeater_cplx_apply,
        Complex.ofReal_zero, smul_zero, add_zero, Prod.ext_iff, false_and]
  refine ⟨transpose_one, ?_⟩
  have hcoe : (1 : OscillatorCovariance B).map (fun x : ℝ => (x : ℂ)) =
      (1 : Matrix (B × Fin 2) (B × Fin 2) ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  change ((1 : OscillatorCovariance B).map _ + Complex.I • cplx (Omega B)).PosSemidef
  rw [hcoe, ← hL]
  exact Matrix.posSemidef_self_mul_conjTranspose L


private theorem continuous_matrixEntries {X I J R : Type} [TopologicalSpace X] [TopologicalSpace R]
    {f : X → Matrix I J R} (h : ∀ i j, Continuous (fun x => f x i j)) :
    Continuous f :=
  continuous_pi fun i => continuous_pi fun j => h i j

private theorem continuous_entry_eval {X I J R : Type} [TopologicalSpace X] [TopologicalSpace R]
    {f : X → Matrix I J R} (hf : Continuous f) (i : I) (j : J) :
    Continuous (fun x => f x i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp hf)

private theorem isClosed_posSemidef_preimage {X I : Type}
    [TopologicalSpace X] [Fintype I] {F : X → Matrix I I ℂ} (hF : Continuous F) :
    IsClosed {z | (F z).PosSemidef} := by
  have hH : Continuous (fun z => (F z)ᴴ) := by
    apply continuous_matrixEntries
    intro i j
    exact Complex.continuous_conj.comp (continuous_entry_eval hF j i)
  have hQ (v : I → ℂ) : Continuous (fun z => star v ⬝ᵥ ((F z) *ᵥ v)) := by
    unfold dotProduct Matrix.mulVec
    exact continuous_finset_sum _ fun i _ =>
      continuous_const.mul (continuous_finset_sum _ fun j _ => (continuous_entry_eval hF i j).mul continuous_const)
  have he : {z | (F z).PosSemidef} =
      {z | (F z)ᴴ = F z} ∩ ⋂ v : I → ℂ, {z | 0 ≤ star v ⬝ᵥ ((F z) *ᵥ v)} := by
    ext z
    simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter]
    exact Matrix.posSemidef_iff_dotProduct_mulVec
  rw [he]
  refine (isClosed_eq hH hF).inter (isClosed_iInter fun v => ?_)
  have he' : {z | 0 ≤ star v ⬝ᵥ ((F z) *ᵥ v)} =
    {z | 0 ≤ (star v ⬝ᵥ ((F z) *ᵥ v)).re} ∩ {z | 0 = (star v ⬝ᵥ ((F z) *ᵥ v)).im} := by
    ext z
    exact Complex.le_def
  rw [he']
  exact (isClosed_le continuous_const (Complex.continuous_re.comp (hQ v))).inter
    (isClosed_eq continuous_const (Complex.continuous_im.comp (hQ v)))

private def witnessMatrix {A B : Type} [DecidableEq A] [DecidableEq B] (γ : ℝ)
    (V : OscillatorCovariance (A ⊕ B)) (D : OscillatorCovariance B) :
    Matrix ((A ⊕ B) × Fin 2) ((A ⊕ B) × Fin 2) ℂ :=
  cplx V - dsum (Complex.I • cplx (Omega A))
    (((1-γ : ℝ) : ℂ) • cplx D + (Complex.I * (γ : ℂ)) • cplx (Omega B))

private theorem continuous_witnessMatrix {X A B : Type} [TopologicalSpace X]
    [DecidableEq A] [DecidableEq B] (γ : ℝ)
    {V : X → OscillatorCovariance (A ⊕ B)} {D : X → OscillatorCovariance B}
    (hV : Continuous V) (hD : Continuous D) :
    Continuous (fun x => witnessMatrix γ (V x) (D x)) := by
  apply continuous_matrixEntries
  rintro ⟨i,a⟩ ⟨j,b⟩
  let v := Complex.continuous_ofReal.comp (continuous_entry_eval hV (i,a) (j,b))
  rcases i with i | i <;> rcases j with j | j
  · exact v.sub continuous_const
  · exact v.sub continuous_const
  · exact v.sub continuous_const
  · exact v.sub ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_entry_eval hD (i,a) (j,b)))).add continuous_const)

private theorem isClosed_validCov_preimage {X B : Type} [TopologicalSpace X]
    [Fintype B] [DecidableEq B] {D : X → OscillatorCovariance B} (hD : Continuous D) :
    IsClosed {z | IsValidCov (D z)} := by
  have ht : Continuous (fun z => (D z).transpose) := by
    apply continuous_matrixEntries
    intro i j
    exact continuous_entry_eval hD j i
  have hc : Continuous (fun z => cplx (D z) + Complex.I • cplx (Omega B)) := by
    apply continuous_matrixEntries
    intro i j
    exact (Complex.continuous_ofReal.comp (continuous_entry_eval hD i j)).add continuous_const
  exact (isClosed_eq ht hD).inter (isClosed_posSemidef_preimage hc)

private noncomputable def covarianceScale {A B : Type} [Fintype B]
    (V : OscillatorCovariance (A ⊕ B)) : ℝ :=
  1 + ∑ b : B × Fin 2, (V (Sum.inr b.1,b.2) (Sum.inr b.1,b.2))^2

private theorem continuous_covarianceScale {A B : Type} [Fintype B] :
    Continuous (covarianceScale (A := A) (B := B)) :=
  continuous_const.add (continuous_finset_sum _ fun b _ =>
    (continuous_entry_eval continuous_id (Sum.inr b.1,b.2) (Sum.inr b.1,b.2)).pow 2)

private theorem covarianceScale_pos {A B : Type} [Fintype B] (V : OscillatorCovariance (A ⊕ B)) :
    0 < covarianceScale V := by
  unfold covarianceScale
  have h : 0 ≤ ∑ b : B × Fin 2, (V (Sum.inr b.1,b.2) (Sum.inr b.1,b.2))^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

private theorem witness_entries_bound {A B : Type}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {γ : ℝ} (hγ : γ < 1)
    (V : OscillatorCovariance (A ⊕ B)) (D : OscillatorCovariance B)
    (hD : IsValidCov D) (hP : (witnessMatrix γ V D).PosSemidef) :
    ∀ i j, |((covarianceScale V)⁻¹ • D) i j| ≤ (1-γ)⁻¹ := by
  let c := covarianceScale V
  let C := cplx D + Complex.I • cplx (Omega B)
  have hc : 0 < c := covarianceScale_pos V
  have hδ : 0 < 1-γ := sub_pos.mpr hγ
  have hdiag (i : B × Fin 2) : D i i ≤ c / (1-γ) := by
    have h := (RCLike.nonneg_iff.mp (hP.diag_nonneg (i := (Sum.inr i.1,i.2)))).1
    have hh (i : B × Fin 2) : (witnessMatrix γ V D (Sum.inr i.1,i.2) (Sum.inr i.1,i.2)).re =
        V (Sum.inr i.1,i.2) (Sum.inr i.1,i.2) - (1-γ) * D i i := by
      rcases i with ⟨i,k⟩
      simp [witnessMatrix,dsum,cplx,Complex.mul_re,Complex.add_re,Complex.sub_re]
    change 0 ≤ (witnessMatrix γ V D (Sum.inr i.1,i.2) (Sum.inr i.1,i.2)).re at h
    rw [hh] at h
    have hs : (V (Sum.inr i.1,i.2) (Sum.inr i.1,i.2))^2 ≤
        ∑ b : B × Fin 2, (V (Sum.inr b.1,b.2) (Sum.inr b.1,b.2))^2 :=
      Finset.single_le_sum (fun b _ => sq_nonneg (V (Sum.inr b.1,b.2) (Sum.inr b.1,b.2))) (Finset.mem_univ i)
    have hv : V (Sum.inr i.1,i.2) (Sum.inr i.1,i.2) ≤ c := by
      dsimp [c,covarianceScale]
      nlinarith [sq_nonneg (V (Sum.inr i.1,i.2) (Sum.inr i.1,i.2) - 1/2)]
    exact (le_div_iff₀ hδ).mpr (by linarith)
  have hreal (i j : B × Fin 2) : (C i j).re = D i j := by
    simp [C,cplx,Complex.add_re,Complex.mul_re]
  have hC : IsPosOp C := posSemidef_finite_quad hD.2
  intro i j
  have hbound := entry_sq_le_diag hC i j
  rw [hreal,hreal] at hbound
  have hDi : 0 ≤ D i i := by simpa only [hreal] using posOp_diag_nonneg hC i
  have hDj : 0 ≤ D j j := by simpa only [hreal] using posOp_diag_nonneg hC j
  have hUp : 0 ≤ c / (1-γ) := (div_pos hc hδ).le
  have hm : D i i * D j j ≤ (c / (1-γ)) * (c / (1-γ)) :=
    mul_le_mul (hdiag i) (hdiag j) hDj hUp
  have hn : ‖C i j‖ ≤ c / (1-γ) := by nlinarith [hbound.trans hm]
  have hd : |D i j| ≤ c / (1-γ) := by
    rw [← hreal]
    exact (Complex.abs_re_le_norm _).trans hn
  change |c⁻¹ * D i j| ≤ _
  rw [abs_mul,abs_of_pos (inv_pos.mpr hc)]
  calc
    _ ≤ c⁻¹ * (c / (1-γ)) := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hc.le)
    _ = (1-γ)⁻¹ := by rw [div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]

/-- The fractional extendibility predicate at fixed transmissivity is
closed in the finite phase-space covariance coordinates. -/
theorem fracExt_isClosed {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    IsClosed {V : OscillatorCovariance (A ⊕ B) | FracExt V γ} := by
  classical
  rcases hγ₁.lt_or_eq with ht | rfl
  · let r := (1-γ)⁻¹
    let C : Set ((B × Fin 2) → (B × Fin 2) → ℝ) := Set.Icc (fun _ _ => -r) (fun _ _ => r)
    have hcpt : IsCompact C := isCompact_Icc
    letI : CompactSpace C := isCompact_iff_compactSpace.mp hcpt
    let D (z : OscillatorCovariance (A ⊕ B) × C) : OscillatorCovariance B :=
      covarianceScale z.1 • z.2.val
    have hD : Continuous D := by
      apply continuous_matrixEntries
      intro i j
      have h : Continuous (fun z : OscillatorCovariance (A ⊕ B) × C => z.2.val i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp
          ((continuous_subtype_val : Continuous (Subtype.val : C → ((B × Fin 2) → (B × Fin 2) → ℝ))).comp continuous_snd))
      exact (continuous_covarianceScale.comp continuous_fst).mul h
    let S : Set (OscillatorCovariance (A ⊕ B) × C) :=
      {z | IsValidCov (D z) ∧ (witnessMatrix γ z.1 (D z)).PosSemidef}
    have hS : IsClosed S := (isClosed_validCov_preimage hD).inter
      (isClosed_posSemidef_preimage (continuous_witnessMatrix γ continuous_fst hD))
    have hF : {V : OscillatorCovariance (A ⊕ B) | FracExt V γ} = Prod.fst '' S := by
      ext V
      constructor
      · rintro ⟨_,_,D',hD',hP⟩
        let Z := (covarianceScale V)⁻¹ • D'
        have hz : Z ∈ C := by
          have h := witness_entries_bound ht V D' hD' hP
          exact ⟨fun i j => (abs_le.mp (h i j)).1,fun i j => (abs_le.mp (h i j)).2⟩
        refine ⟨⟨V,⟨Z,hz⟩⟩,?_,rfl⟩
        have he : D (V,⟨Z,hz⟩) = D' := by
          change covarianceScale V • ((covarianceScale V)⁻¹ • D') = D'
          rw [smul_smul,mul_inv_cancel₀ (covarianceScale_pos V).ne',one_smul]
        change IsValidCov (D (V,⟨Z,hz⟩)) ∧ (witnessMatrix γ V (D (V,⟨Z,hz⟩))).PosSemidef
        rw [he]
        exact ⟨hD',hP⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨hγ₀,hγ₁,D z,hz.1,hz.2⟩
    rw [hF]
    exact isClosedMap_fst_of_compactSpace _ hS
  · let D : OscillatorCovariance B := 1
    have hD : IsValidCov D := repeater_vacuum B
    have hE (V : OscillatorCovariance (A ⊕ B)) (W : OscillatorCovariance B) :
        witnessMatrix 1 V W = witnessMatrix 1 V D := by simp [witnessMatrix]
    have hF : {V : OscillatorCovariance (A ⊕ B) | FracExt V 1} =
        {V | (witnessMatrix 1 V D).PosSemidef} := by
      ext V
      constructor
      · rintro ⟨_,_,W,_,hW⟩
        change (witnessMatrix 1 V D).PosSemidef
        rw [← hE V W]
        exact hW
      · intro h
        exact ⟨zero_le_one,le_rfl,D,hD,h⟩
    rw [hF]
    exact isClosed_posSemidef_preimage (continuous_witnessMatrix 1 continuous_id continuous_const)

end GaussRepeaterNoGo.BranchVerification

open MeasureTheory Matrix Filter
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity IsTraceClass tensorApply)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel oscillatorCharacteristic)

namespace GaussRepeaterNoGo.BranchVerification

set_option maxHeartbeats 700000 in
/-- Gaussianity of the final branch is an almost-everywhere property of the
joint record. Adaptive intermediate operations need only satisfy the nested
outcome laws. The final instrument makes the characteristic probes measurable. -/
theorem nested_gaussian_instrument_branches_with_covariance {I J A : Type} [Fintype J] [Fintype A]
    (k : ℕ) (T : (Fin k → ℝ) → OscillatorKernel I → OscillatorKernel J)
    (hT : IsInstrument T) (ρ : State (Occupation I × Occupation A))
    (C : Matrix (JointQuadrature J A) (JointQuadrature J A) ℝ → Prop)
    (hMeas : MeasurableSet {V : JointQuadrature J A → JointQuadrature J A → ℝ | C V})
    (hg : NestedRecordAE k (fun x =>
      ∃ hx : JointGaussianData (tensorApply (T x) ρ.coefficients), C hx.covariance))
    (hC : ∀ σ : State (Occupation (J ⊕ A)), Continuous (oscillatorCharacteristic σ.coefficients))
    (hZero : ∀ m n, displacementMatrix 0 m n = if m = n then 1 else 0) :
    ∀ᵐ x, ∃ hx : JointGaussianData (tensorApply (T x) ρ.coefficients), C hx.covariance := by
  classical
  let B := JointQuadrature J A
  let Y (x : Fin k → ℝ) := tensorApply (T x) ρ.coefficients
  let M (x : Fin k → ℝ) := joinedKernel (Y x)
  let F (x : Fin k → ℝ) := oscillatorCharacteristic (M x)
  let p (x : Fin k → ℝ) := ‖F x 0‖
  let V (x : Fin k → ℝ) := covarianceFromProfile (F x)
  let m (x : Fin k → ℝ) := meanFromProfile (F x)
  let q : (B → ℚ) → (B → ℝ) := fun u i => u i
  let Good (x : Fin k → ℝ) : Prop :=
    (0 < p x ∧ (∀ i j, V x j i = V x i j) ∧
      ∀ t : B → ℚ, F x (q t) = (p x : ℂ) * gaussianWeylProfile (V x) (m x) (q t)) ∧ C (V x)
  have hFm (z : B → ℝ) : Measurable (fun x => F x z) :=
    instrument_reference_characteristic_measurable hT ρ z
  have hPm : Measurable p := (hFm 0).norm
  have hVm (i j : B) : Measurable (fun x => V x i j) := covarianceFromProfile_measurable hFm i j
  have hmm (i : B) : Measurable (fun x => m x i) := meanFromProfile_measurable hFm i
  have hBasic : MeasurableSet {x | 0 < p x ∧ (∀ i j, V x j i = V x i j) ∧
        ∀ t : B → ℚ, F x (q t) = (p x : ℂ) * gaussianWeylProfile (V x) (m x) (q t)} := by
    let P : Set (Fin k → ℝ) := {x | 0 < p x}
    let Sym : Set (Fin k → ℝ) := ⋂ i : B, ⋂ j : B, {x | V x j i = V x i j}
    let Law : Set (Fin k → ℝ) := ⋂ t : B → ℚ, {x | F x (q t) =
      (p x : ℂ) * gaussianWeylProfile (V x) (m x) (q t)}
    have he : {x | 0 < p x ∧ (∀ i j, V x j i = V x i j) ∧
        ∀ t : B → ℚ, F x (q t) = (p x : ℂ) * gaussianWeylProfile (V x) (m x) (q t)} = P ∩ (Sym ∩ Law) := by ext x; simp only [Good,P,Sym,Law,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter] <;> rfl
    rw [he]
    refine (measurableSet_lt measurable_const hPm).inter
      ((MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => measurableSet_eq_fun (hVm j i) (hVm i j)).inter ?_)
    refine MeasurableSet.iInter fun t => measurableSet_eq_fun (hFm (q t)) ?_
    have hform : Measurable (fun x => (q t) ⬝ᵥ (V x *ᵥ (q t))) := by
      unfold dotProduct Matrix.mulVec
      exact Finset.measurable_sum _ fun i _ => measurable_const.mul
        (Finset.measurable_sum _ fun j _ => (hVm i j).mul measurable_const)
    have hmean : Measurable (fun x => m x ⬝ᵥ q t) := by
      unfold dotProduct
      exact Finset.measurable_sum _ fun i _ => (hmm i).mul measurable_const
    have he (x : Fin k → ℝ) : gaussianWeylProfile (V x) (m x) (q t) =
        Complex.exp (-(1/4 : ℂ) * (((q t) ⬝ᵥ (V x *ᵥ (q t)) : ℝ) : ℂ) +
          Complex.I * (((m x) ⬝ᵥ (q t) : ℝ) : ℂ)) := rfl
    simp_rw [he]
    exact (Complex.continuous_ofReal.measurable.comp hPm).mul
      (Complex.continuous_exp.measurable.comp
        ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hform)).add
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hmean))))
  have hmV : Measurable (fun (x : Fin k → ℝ) (i j : B) => V x i j) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => hVm i j
  have hGood : MeasurableSet {x | Good x} := hBasic.inter (hmV hMeas)
  have hAE : ∀ᵐ x, Good x := NestedRecordAE.ae_of_measurable (hg.mono (fun x hx => by
    obtain ⟨hx,hCov⟩ := hx
    have hfx (z : B → ℝ) : F x z = (hx.mass : ℂ) * gaussianWeylProfile hx.covariance hx.mean z := by
      change oscillatorCharacteristic (joinedKernel (Y x)) z = _
      rw [show Y x = (hx.mass : ℂ) • hx.state.coefficients from hx.kernel]
      change oscillatorCharacteristic ((hx.mass : ℂ) • joinedKernel hx.state.coefficients) z = _
      rw [characteristic_smul,hx.profile]
    have hp : p x = hx.mass := by
      change ‖F x 0‖ = _
      rw [hfx]
      simp [gaussianWeylProfile,Real.norm_eq_abs,abs_of_pos hx.mass_pos]
    have hv : V x = hx.covariance :=
      covarianceFromProfile_gaussian (F x) hx.mass hx.mass_pos hx.covariance hx.symmetric hx.mean hfx
    have hm' : m x = hx.mean :=
      meanFromProfile_gaussian (F x) hx.mass hx.mass_pos hx.covariance hx.mean hfx
    exact ⟨⟨hp.symm ▸ hx.mass_pos,fun i j => by
      rw [hv]
      exact congrFun (congrFun hx.symmetric i) j,
      fun t => by rw [hp,hv,hm',hfx]⟩,hv.symm ▸ hCov⟩)) hGood
  have hCp := (instrument_on_density_countable_ancilla hT ρ).1
  filter_upwards [hAE,hCp] with x hx hx'
  have hCond := hx.2
  replace hx := hx.1
  let e := Equiv.sumArrowEquivProdArrow J A ℕ
  have hPos : IsPosOp (M x) := posSemidef_finite_quad ((finite_quad_posSemidef hx'.2).submatrix e)
  have hTrace : IsTraceClass (M x) := traceClass_corner hx'.1 e e e.injective e.injective
  have hDiag (i : Occupation (J ⊕ A)) : (M x i i).im = 0 :=
    (RCLike.nonneg_iff.mp ((finite_quad_posSemidef hPos).diag_nonneg (i := i))).2
  have hTraceComplex : (∑' i, M x i i) = (p x : ℂ) := by
    have hz : F x 0 = ∑' i, M x i i := characteristic_zero _ hZero
    have hSum : Summable (fun i => M x i i) := diagonal_summable hTrace
    have hi : (∑' i, M x i i).im = 0 := by
      change Complex.imCLM (∑' i, M x i i) = _
      rw [Complex.imCLM.map_tsum hSum]
      simpa [hDiag]
    have hre : 0 ≤ (∑' i, M x i i).re := by
      change 0 ≤ Complex.reCLM (∑' i, M x i i)
      rw [Complex.reCLM.map_tsum hSum]
      exact tsum_nonneg (posOp_diag_nonneg hPos)
    have hreal : (∑' i, M x i i) = (((∑' i, M x i i).re : ℝ) : ℂ) :=
      Complex.ext rfl (hi.trans (Complex.ofReal_im _).symm)
    change _ = (‖F x 0‖ : ℂ)
    rw [hz, hreal]
    simp [Real.norm_eq_abs,abs_of_nonneg hre]
  have hp0 : 0 < p x := hx.1
  let Z : OscillatorKernel (J ⊕ A) := (p x)⁻¹ • M x
  have hZ : IsDensity Z := scaled_density hTrace hPos hp0 hTraceComplex
  have hNorm (z : B → ℝ) : oscillatorCharacteristic Z z = ((p x)⁻¹ : ℂ) * F x z := by
    have hc : Z = (((p x)⁻¹ : ℝ) : ℂ) • M x := by ext i j; rfl
    change oscillatorCharacteristic Z z = ((p x)⁻¹ : ℂ) * oscillatorCharacteristic (M x) z
    rw [hc, characteristic_smul, Complex.ofReal_inv]
  have hR (t : B → ℚ) : oscillatorCharacteristic Z (q t) = gaussianWeylProfile (V x) (m x) (q t) := by
    rw [hNorm,hx.2.2 t,← mul_assoc,← Complex.ofReal_inv,← Complex.ofReal_mul,inv_mul_cancel₀ hp0.ne',Complex.ofReal_one,one_mul]
  have hdq : DenseRange q := DenseRange.piMap fun _ => Rat.denseRange_cast
  have hG : Continuous (gaussianWeylProfile (V x) (m x)) := by
    unfold gaussianWeylProfile dotProduct Matrix.mulVec
    fun_prop
  have hReal (z : B → ℝ) : oscillatorCharacteristic Z z = gaussianWeylProfile (V x) (m x) z :=
    congrFun (hdq.equalizer (hC ⟨Z,hZ⟩) hG (funext hR)) z
  let Z' := Z.submatrix e.symm e.symm
  have he : joinedKernel Z' = Z := by ext i j; simp [joinedKernel,Z',e]
  have hd : IsDensity Z' := ⟨traceClass_corner hZ.1 _ _ e.symm.injective e.symm.injective,
    posSemidef_finite_quad ((finite_quad_posSemidef hZ.2.1).submatrix e.symm),
    e.symm.summable_iff.mpr hZ.2.2.1, (e.symm.tsum_eq (fun i => (Z i i).re)).trans hZ.2.2.2⟩
  have hK : Y x = (p x : ℂ) • Z' := by
    have hZ' : Z' = ((p x)⁻¹ : ℝ) • Y x := by ext i j; simp [Z',Z,M,joinedKernel,e,Matrix.smul_apply]
    rw [hZ',show ((p x)⁻¹ : ℝ) • Y x = (((p x)⁻¹ : ℝ) : ℂ) • Y x from rfl,
      smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ hp0.ne',Complex.ofReal_one,one_smul]
  refine ⟨⟨p x,hp0,⟨Z',hd⟩,V x,m x,funext fun i => funext fun j => hx.2.1 i j,hK,?_⟩,hCond⟩
  intro z
  change oscillatorCharacteristic (joinedKernel Z') z = _
  rw [he]
  exact hReal z

end GaussRepeaterNoGo.BranchVerification

open MeasureTheory Matrix
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorCovariance OscillatorKernel oscillatorCharacteristic)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State tensorApply)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open GaussEITomo (IsValidCov)

namespace GaussRepeaterNoGo.BranchVerification

private theorem nestedRecordAE_append {a b : ℕ} (f : (Fin (a+b) → ℝ) → Prop) :
    NestedRecordAE a (fun x => NestedRecordAE b (fun y => f (Fin.append x y))) ↔
      NestedRecordAE (a+b) f := by
  induction b with
  | zero =>
    change NestedRecordAE a (fun x => f (Fin.append x (0 : Fin 0 → ℝ))) ↔ NestedRecordAE a f
    have h (x : Fin a → ℝ) : Fin.append x (0 : Fin 0 → ℝ) = x := by
      funext i
      exact Fin.append_left x _ i
    simp only [h]
  | succ b ih =>
    change NestedRecordAE a (fun x => NestedRecordAE b
      (fun y => ∀ᵐ z : Fin 1 → ℝ, f (Fin.append x (Fin.snoc y (z 0))))) ↔
      NestedRecordAE (a+b) (fun y => ∀ᵐ z : Fin 1 → ℝ, f (Fin.snoc y (z 0)))
    simpa only [Fin.append_snoc] using (ih (fun y => ∀ᵐ z : Fin 1 → ℝ, f (Fin.snoc y (z 0))))

/-- The Gaussian branch of the operational repeater has the cut theorem's
fractional extendibility at the product transmissivity. -/
theorem repeater_joint_gaussian_cut {N s K : ℕ}
    (hW : ∀ (I : Type) [Fintype I], Nonempty (WeylKernelAction I))
    (hC : ∀ {I : Type} [Fintype I] (σ : State (Occupation I)), Continuous (oscillatorCharacteristic σ.coefficients))
    (hZero : ∀ m n, displacementMatrix 0 m n = if m = n then 1 else 0)
    (hVar : ∀ {I : Type} [Fintype I]
      {X : Matrix (Occupation I × Occupation (Fin N)) (Occupation I × Occupation (Fin N)) ℂ}
      (hX : JointGaussianData X) (a : JointQuadrature I (Fin N)), 0 < hX.covariance a a)
    (hValid : ∀ {I : Type} [Fintype I] [DecidableEq I]
      {X : Matrix (Occupation I × Occupation (Fin N)) (Occupation I × Occupation (Fin N)) ℂ}
      (hX : JointGaussianData X), IsValidCov hX.covariance)
    (hPhys : ∀ {I : Type} [Fintype I] [DecidableEq I]
      (X Y : OscillatorCovariance I) (d : I × Fin 2 → ℝ)
      (T : OscillatorKernel I → OscillatorKernel I), IsGaussianChannel X Y d T →
      IsPhysicalChannel X ((1/2 : ℝ) • (Y + Y.transpose)))
    (hLemma3 : ∀ (V : OscillatorCovariance (Fin N ⊕ Fin N)) (lam η : ℝ),
      0 ≤ lam → lam ≤ 1 → FracExt V η → FracExt (attenB lam V) (lam*η))
    (hLemma6 : ∀ (t : ℕ), 1 ≤ t → ∀ (n m : Fin t → ℕ)
      (B : ∀ l, OscillatorCovariance (Fin (n l) ⊕ Fin (m l))), (∀ l, IsValidCov (B l)) →
      ∀ (ξ : Fin t → ℝ), (∀ l, 0 ≤ ξ l ∧ ξ l ≤ 1) →
      ∀ {O : Type} [Fintype O] [DecidableEq O] (own : O → Fin (t+1)) (W : OscillatorCovariance O),
      SepReach (linkOwner (n := n) (m := m)) (linkQCM ξ B) O own W →
      FracExt (nodePairQCM own 0 (Fin.last t) W) (∏ l, ξ l))
    (γ : Fin (s+2) → ℝ) (hγ : ∀ i, 0 ≤ γ i ∧ γ i ≤ 1)
    (R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (hR : IsGaussianRepeaterChain N s γ K R)
    (ρ : State (Occupation (Fin N) × Occupation (Fin N))) (hρ : JointGaussianData ρ.coefficients) :
    ∀ᵐ x, ∃ hX : JointGaussianData (tensorApply (R x) ρ.coefficients),
      FracExt (receiverFirstSeed hX.covariance) (∏ l, γ l) := by
  classical
  obtain ⟨L,M,K₁,K₂,hK,e,Inj,P₁,Tr,P₂,Out,he,hInj,hP₁,hTr,hP₂,hOut,hInstr,hDef⟩ := hR
  subst K
  let I := ChainMode N s L M
  let WN := (hW (Fin N)).some
  let WI := (hW I).some
  let WNN := (hW (Fin N ⊕ Fin N)).some
  let WIN := (hW (I ⊕ Fin N)).some
  let Q := ρ.coefficients
  let lam := γ (Fin.last (s+1))
  let γ' : Fin (s+1) → ℝ := fun i => γ i.castSucc
  let η := ∏ i, γ' i
  let seed := receiverFirstSeed hρ.covariance
  have hSeed : IsValidCov seed := receiverFirstSeed_valid _ (hValid hρ)
  have hγ' (i : Fin (s+1)) : 0 ≤ γ' i ∧ γ' i ≤ 1 := hγ _
  have hProd : (∏ i, γ i) = lam * η := by rw [Fin.prod_univ_castSucc,mul_comm]
  let hinj := gaussian_reference_branch_channel WN WI WN WNN WIN
    (injX N s L M (γ 0)) (injY N s L M (γ 0)) 0 Inj hInj hρ
  have injEq := gaussian_reference_channel_covariance_exact WN WI WN WNN WIN _ _ _ Inj hInj
    (Matrix.diagonal_transpose _) hρ
  have hIni := injection_covariance_separates_preparations (N := N) (s := s) (L := L) (M := M) (γ 0) hρ.covariance
  have hDiag : OwnershipBlockDiagonal (preparationOwner (ownBefore (N := N) (s := s) (L := L) (M := M))) hinj.covariance := by
    dsimp only [hinj]
    rw [injEq]
    exact hIni.1
  have hInjProbe : incomingProbeBlock N s L M hinj.covariance = attenB (γ 0) seed := by
    dsimp only [hinj]
    rw [injEq]
    exact hIni.2
  have hOne := glocc_preparation_preserves_blocks_and_probe ownBefore WI WN WIN hC hZero
    (fun h a => hVar h a) hP₁ hinj hDiag
  have hBoth : NestedRecordAE K₁ (fun a => NestedRecordAE K₂ (fun b =>
      ∃ hZ : JointGaussianData (tensorApply (R (Fin.append a b)) Q),
        FracExt (receiverFirstSeed hZ.covariance) (∏ l, γ l))) := by
    refine hOne.mono fun a ha => ?_
    obtain ⟨hY,hYDiag,hYKeep⟩ := ha
    have hYProbe : incomingProbeBlock N s L M hY.covariance = attenB (γ 0) seed := by
      ext ⟨i,k⟩ ⟨j,l⟩
      have hi : preparationOwner (ownBefore (N := N) (s := s) (L := L) (M := M))
          (linkQuadratureEmbedding N s L M 0 (i,k)) = none := by cases i <;> rfl
      have hj : preparationOwner (ownBefore (N := N) (s := s) (L := L) (M := M))
          (linkQuadratureEmbedding N s L M 0 (j,l)) = none := by cases j <;> rfl
      exact (hYKeep _ _ hi hj).trans (congrFun (congrFun hInjProbe (i,k)) (j,l))
    let B := preparedLinkCovariances N s L M seed hY.covariance
    have hB := preparedLinkCovariances_valid N s L M seed hY.covariance hSeed (hValid hY)
    let ht := gaussian_reference_branch_channel WI WI WN WIN WIN _ _ _ Tr hTr hY
    have hT' := gaussian_reference_channel_covariance_exact WI WI WN WIN WIN _ _ _ Tr hTr
      (Matrix.diagonal_transpose _) hY
    have hreach : SepReach (linkOwner : TotalLinkMode N s L M → Fin (s+2)) (linkQCM γ' B)
        (I ⊕ Fin N) extendedOwnerAfter ht.covariance :=
      hT'.symm ▸ transmitted_chain_cut_reachable γ hY.covariance hYDiag seed (hValid hY) hYProbe
    have hOwner (i j : I) (h : ownAfter i = ownAfter j) :
        extendedOwnerAfter (Sum.inl i : I ⊕ Fin N) = extendedOwnerAfter (Sum.inl j : I ⊕ Fin N) := by
      have hi (i : I) : extendedOwnerAfter (Sum.inl i : I ⊕ Fin N) =
          ((ownAfter i).getD 0).succ := by rcases i with i | (⟨k,i⟩ | ⟨k,i⟩) <;> rfl
      rw [hi,hi,h]
    have hTwo := glocc_reference_covariance_reachable ownAfter linkOwner (linkQCM γ' B)
      extendedOwnerAfter hOwner WI WN WIN hC hZero (fun h a => hVar h a)
      (fun L B d T hT => physical_reference_block (hPhys L B d T hT)) (hP₂ a) ht hreach
    refine hTwo.mono fun b hb => ?_
    obtain ⟨hV,hVr⟩ := hb
    have hCut : FracExt (nodePairQCM extendedOwnerAfter 0 (Fin.last (s+1)) hV.covariance) η :=
      hLemma6 (s+1) (by omega) _ _ B hB γ' hγ' extendedOwnerAfter _ hVr
    let hOutData := gaussian_reference_branch_channel WI WN WN WIN WNN _ _ _ Out hOut hV
    have hOE := gaussian_reference_channel_covariance_exact WI WN WN WIN WNN _ _ _ Out hOut
      (by rw [Matrix.transpose_smul,Matrix.transpose_one]) hV
    have hF : FracExt (receiverFirstSeed hOutData.covariance) (∏ i, γ i) := by
      rw [hProd,hOE]
      exact receiverCovariance_fractional_extendible e he lam η (hγ _).1 (hγ _).2
        (fun W => hLemma3 W lam η (hγ _).1 (hγ _).2) _ hCut
    have hEq : R (Fin.append a b) = Out ∘ P₂ a b ∘ Tr ∘ P₁ a ∘ Inj := by
      funext X
      simpa [Function.comp_apply,Fin.append_left,Fin.append_right] using hDef (Fin.append a b) X
    rw [hEq]
    exact ⟨hOutData,hF⟩
  apply nested_gaussian_instrument_branches_with_covariance (K₁+K₂) R hInstr ρ
    (fun V => FracExt (receiverFirstSeed V) (∏ l, γ l)) ?_
      ((nestedRecordAE_append _).mp hBoth) hC hZero
  have hc := fracExt_isClosed (A := Fin N) (B := Fin N) (∏ l, γ l)
    (Finset.prod_nonneg fun i _ => (hγ i).1) (Finset.prod_le_one (fun i _ => (hγ i).1) fun i _ => (hγ i).2)
  let JQ := (Fin N ⊕ Fin N) × Fin 2
  let e := phaseModes (Equiv.sumComm (Fin N) (Fin N))
  have hm : Continuous (fun (V : JQ → JQ → ℝ) (i j : JQ) => V (e i) (e j)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply (e j)).comp (continuous_apply (e i))
  exact (hc.preimage hm).measurableSet

end GaussRepeaterNoGo.BranchVerification

open MeasureTheory Matrix Filter
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity State tensorApply)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14
  (OscillatorKernel oscillatorCharacteristic oscillatorWeylKernel)

namespace GaussRepeaterNoGo.BranchVerification

private def homodyneQuadratures {n : ℕ} (ξ : Fin n × Fin 2 → ℝ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun a => ξ (a,0)) (fun a => ξ (a,1))

private def homodyneProbe {n : ℕ} (t : Fin n ⊕ Fin n → ℝ) : Fin n × Fin 2 → ℝ :=
  fun a => if a.2 = 0 then t (Sum.inl a.1) else t (Sum.inr a.1)

private theorem stateCharacteristicContinuous {n : ℕ} {ρ : OscillatorKernel (Fin n)}
    (Q : (Fin n ⊕ Fin n → ℝ) → ℝ) (hQ : Integrable Q)
    (hχ : ∀ t, (∫ β : Fin n ⊕ Fin n → ℝ, Complex.exp (Complex.I * ((∑ j, t j * β j : ℝ) : ℂ)) * (Q β : ℂ)) =
      (Real.exp (-(∑ j, t j ^ 2) / 4) : ℂ) * oscillatorCharacteristic ρ (homodyneProbe t)) :
    Continuous (oscillatorCharacteristic ρ) := by
  have h := continuous_of_husimi_characteristic Q hQ (oscillatorCharacteristic ρ ∘ homodyneProbe) hχ
  have hq : Continuous (homodyneQuadratures (n := n)) := by
    exact continuous_pi fun a => by cases a <;> simp [homodyneQuadratures] <;> fun_prop
  convert h.comp hq using 1
  funext ξ
  congr 1
  funext ⟨a,k⟩
  fin_cases k <;> simp [homodyneProbe, homodyneQuadratures]

private theorem characteristic_continuity_relabel {I : Type} [Fintype I]
    (ρ : State (Occupation I))
    (hFin : ∀ (n : ℕ) (σ : State (Occupation (Fin n))), Continuous (oscillatorCharacteristic σ.coefficients)) :
    Continuous (oscillatorCharacteristic ρ.coefficients) := by
  classical
  let e := (Fintype.equivFin I).symm
  let q : Occupation (Fin (Fintype.card I)) ≃ Occupation I := Equiv.arrowCongr e (Equiv.refl ℕ)
  let σ : OscillatorKernel (Fin (Fintype.card I)) := ρ.coefficients.submatrix q q
  have hd : IsDensity σ := by
    refine ⟨traceClass_corner ρ.density.1 q q q.injective q.injective,
      posSemidef_finite_quad ((finite_quad_posSemidef ρ.density.2.1).submatrix q), ?_, ?_⟩
    · exact q.summable_iff.mpr ρ.density.2.2.1
    · exact (q.tsum_eq (fun i => (ρ.coefficients i i).re)).trans ρ.density.2.2.2
  let φ (ξ : I × Fin 2 → ℝ) (a : Fin (Fintype.card I) × Fin 2) := ξ (e a.1,a.2)
  have hφ : Continuous φ := continuous_pi (fun a => continuous_apply (e a.1,a.2))
  have he (ξ : I × Fin 2 → ℝ) (u v : Occupation (Fin (Fintype.card I))) :
      oscillatorWeylKernel (φ ξ) u v = oscillatorWeylKernel ξ (q u) (q v) := by
    unfold oscillatorWeylKernel
    rw [← e.prod_comp]
    apply Finset.prod_congr rfl
    intro j _
    have hq (w : Occupation (Fin (Fintype.card I))) : q w (e j) = w j := by
      change w (e.symm (e j)) = w j
      rw [e.symm_apply_apply]
    simp only [φ,hq]
  have hχ : oscillatorCharacteristic ρ.coefficients = oscillatorCharacteristic σ ∘ φ := by
    funext ξ
    change oscillatorCharacteristic ρ.coefficients ξ = oscillatorCharacteristic σ (φ ξ)
    unfold oscillatorCharacteristic
    simp only [σ, Matrix.submatrix_apply, he]
    calc
      _ = ∑' u : Occupation (Fin (Fintype.card I)), ∑' v : Occupation I,
          ρ.coefficients (q u) v * oscillatorWeylKernel ξ v (q u) := (q.tsum_eq _).symm
      _ = _ := by
        apply tsum_congr
        intro u
        exact (q.tsum_eq (fun v => ρ.coefficients (q u) v * oscillatorWeylKernel ξ v (q u))).symm
  rw [hχ]
  exact (hFin _ ⟨σ,hd⟩).comp hφ


end GaussRepeaterNoGo.BranchVerification


namespace GaussRepeaterNoGo.BranchVerification

theorem density_small_tail_positive_error {I : Type} [DecidableEq I]
    {X : Matrix I I ℂ} (hX : IsDensity X) (ε : ℝ) (hε : 0 < ε) (s : Finset I)
    (hs : 1 - ε / (2 * (3 + 2 * (ε/4)⁻¹)) < ∑ i ∈ s, (X i i).re) :
    ∃ (D E : Matrix I I ℂ),
      IsTraceClass D ∧ IsTraceClass E ∧ IsPosOp D ∧ IsPosOp E ∧
      X = finiteFockCorner s X + (D - E) ∧ realTrace D + realTrace E < ε := by
  let scale : ℝ := ε/4
  have hl : 0 < scale := by dsimp [scale]; positivity
  let e := ε / (2 * (3 + 2 * scale⁻¹))
  have he : 0 < e := by dsimp [e]; positivity
  have hta : realTrace X = 1 := hX.2.2.2
  let A := finiteFockCorner s X
  let B := outsideCorner s X
  have htA₁ : realTrace A ≤ 1 := by
    rw [realTrace_finiteFockCorner]
    rw [← hta]
    exact (sum_reDiag hX.1).sum_le_tsum s (fun i _ => posOp_diag_nonneg hX.2.1 i)
  have htB : realTrace B < e := by
    unfold B
    rw [realTrace_outsideCorner s hX.1, realTrace_finiteFockCorner, hta]
    dsimp only [e,scale]
    linarith
  let C := diagonalCongr (fun i => if i ∈ s then (Real.sqrt scale : ℂ) else ((Real.sqrt scale)⁻¹ : ℝ)) X
  let E := (scale : ℂ) • A + ((1 + scale⁻¹ : ℝ) : ℂ) • B
  let D := C + (2 : ℂ) • B
  have hsr : 0 < Real.sqrt scale := Real.sqrt_pos.2 hl
  have hscp : (Real.sqrt scale)^2 = scale := Real.sq_sqrt hl.le
  have hinv : (Real.sqrt scale)⁻¹ ^ 2 = scale⁻¹ := by rw [inv_pow,hscp]
  have hC : IsTraceClass C := diagonalCongr_traceClass _ (b := max (Real.sqrt scale) (Real.sqrt scale)⁻¹)
    (le_trans hsr.le (le_max_left _ _)) (fun i => by
      by_cases hi : i ∈ s
      · rw [if_pos hi, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsr.le]
        exact le_max_left _ _
      · rw [if_neg hi, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hsr.le)]
        exact le_max_right _ _) hX.1
  have hA := traceClass_finiteFockCorner s hX.1
  have hB := traceClass_outsideCorner s hX.1
  have hpA := positive_finiteFockCorner s hX.2.1
  have hpB := positive_outsideCorner s hX.2.1
  have hD : IsTraceClass D := traceClass_add hC (traceClass_scalar _ hB)
  have hE : IsTraceClass E := traceClass_add (traceClass_scalar _ hA) (traceClass_scalar _ hB)
  refine ⟨D,E,hD,hE, posOp_add (diagonalCongr_positive _ hX.2.1)
    (posOp_real_smul 2 zero_le_two hpB), posOp_add (posOp_real_smul scale hl.le hpA)
    (posOp_real_smul _ (by positivity) hpB),?_,?_⟩
  · ext i j
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
      simp only [A,B,C,D,E,finiteFockCorner_apply,outsideCorner_apply,diagonalCongr,hi,hj,
        not_true_eq_false,not_false_eq_true,and_true,and_false,false_and,if_true,if_false,
        Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Complex.star_def,Complex.conj_ofReal,
        zero_mul,mul_zero,add_zero,zero_add,sub_zero]
    · have hzc : (Real.sqrt scale : ℂ)^2 = (scale : ℂ) := by exact_mod_cast hscp
      linear_combination -X i j * hzc
    · have hzc : (Real.sqrt scale : ℂ) * ((Real.sqrt scale)⁻¹ : ℝ) = 1 := by exact_mod_cast mul_inv_cancel₀ hsr.ne'
      linear_combination -X i j * hzc
    · have hzc : ((Real.sqrt scale)⁻¹ : ℝ) * (Real.sqrt scale : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hsr.ne'
      linear_combination -X i j * hzc
    · have hzc : (((Real.sqrt scale)⁻¹ : ℝ) : ℂ)^2 = ((scale⁻¹ : ℝ) : ℂ) := by exact_mod_cast hinv
      push_cast at hzc ⊢
      linear_combination -X i j * hzc
  · have htC : realTrace C = scale * realTrace A + scale⁻¹ * realTrace B := by
      rw [← realTrace_real_smul scale, ← realTrace_real_smul scale⁻¹,
        ← realTrace_add (traceClass_scalar _ hA) (traceClass_scalar _ hB)]
      unfold realTrace
      apply tsum_congr
      intro i
      by_cases hi : i ∈ s
      · have hzc : (Real.sqrt scale : ℂ)^2 = (scale : ℂ) := by exact_mod_cast hscp
        have eq : C i i = (((scale : ℂ) • A + ((scale⁻¹ : ℝ) : ℂ) • B)) i i := by
          simp [C,diagonalCongr,A,B,finiteFockCorner_apply,outsideCorner_apply,hi,Complex.star_def]
          linear_combination X i i * hzc
        rw [eq]
      · have hzc : (((Real.sqrt scale)⁻¹ : ℝ) : ℂ)^2 = ((scale⁻¹ : ℝ) : ℂ) := by exact_mod_cast hinv
        have eq : C i i = (((scale : ℂ) • A + ((scale⁻¹ : ℝ) : ℂ) • B)) i i := by
          simp [C,diagonalCongr,A,B,finiteFockCorner_apply,outsideCorner_apply,hi,Complex.star_def]
          push_cast at hzc ⊢
          linear_combination X i i * hzc
        rw [eq]
    have hEa : realTrace E = scale * realTrace A + (1+scale⁻¹) * realTrace B := by
      change realTrace ((scale : ℂ) • A + ((1+scale⁻¹ : ℝ) : ℂ) • B) = _
      rw [realTrace_add (traceClass_scalar (scale : ℂ) (show IsTraceClass A from hA))
        (traceClass_scalar (((1+scale⁻¹ : ℝ) : ℂ)) (show IsTraceClass B from hB)), realTrace_real_smul, realTrace_real_smul]
    have hDa : realTrace D = realTrace C + 2 * realTrace B := by
      change realTrace (C + (2 : ℂ) • B) = _
      rw [realTrace_add hC (traceClass_scalar (2 : ℂ) (show IsTraceClass B from hB)),
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, realTrace_real_smul]
    rw [hEa,hDa,htC]
    have hbnd := mul_lt_mul_of_pos_left htB (show 0 < 3 + 2*scale⁻¹ by positivity)
    have hf : (3+2*scale⁻¹) * e = ε/2 := by unfold e; field_simp
    have hAA := mul_le_mul_of_nonneg_left htA₁ hl.le
    rw [hf] at hbnd
    dsimp [scale] at hbnd hAA ⊢
    linarith only [hbnd,hAA]



end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel tensorApply)

namespace GaussRepeaterNoGo.BranchVerification

private theorem density_reindex {I J : Type} {X : Matrix I I ℂ} (hX : IsDensity X)
    (e : J ≃ I) : IsDensity (X.submatrix e e) := by
  refine ⟨traceClass_corner hX.1 e e e.injective e.injective,
    posSemidef_finite_quad ((finite_quad_posSemidef hX.2.1).submatrix e),?_,?_⟩
  · exact e.summable_iff.mpr hX.2.2.1
  · change (∑' j, (X (e j) (e j)).re) = 1
    rw [e.tsum_eq (fun i => (X i i).re)]
    exact hX.2.2.2

private def prodFinOne (I : Type) : I × Fin 1 ≃ I where
  toFun := Prod.fst
  invFun := fun i => (i,0)
  left_inv := fun ⟨i,j⟩ => Prod.ext rfl (Subsingleton.elim 0 j)
  right_inv := fun _ => rfl

/-- The channel sends every density operator to a density operator. -/
theorem traceClassChannel_map_density {I J : Type} {T : Matrix I I ℂ → Matrix J J ℂ}
    (hT : IsTraceClassChannel T) {X : Matrix I I ℂ} (hX : IsDensity X) : IsDensity (T X) := by
  let Y := X.submatrix (prodFinOne I) (prodFinOne I)
  have hY : IsDensity Y := density_reindex hX (prodFinOne I)
  have h := hT.2.2.2 1 ⟨Y,hY⟩
  have h' := density_reindex h (prodFinOne J).symm
  exact h'

end GaussRepeaterNoGo.BranchVerification

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity State tensorApply productCoeff)

namespace GaussRepeaterNoGo.BranchVerification

private def ancillaCorner {I A : Type} (M : Matrix (I × A) (I × A) ℂ) (a b : A) : Matrix I I ℂ :=
  M.submatrix (fun i => (i,a)) (fun j => (j,b))

private theorem traceClass_ancillaCorner {I A : Type} {M : Matrix (I × A) (I × A) ℂ}
    (hM : IsTraceClass M) (a b : A) : IsTraceClass (ancillaCorner M a b) :=
  traceClass_corner hM _ _ (fun _ _ h => congrArg Prod.fst h) (fun _ _ h => congrArg Prod.fst h)

private theorem traceClass_ancilla_operator {I J A : Type} [Fintype A]
    (T : Matrix I I ℂ → Matrix J J ℂ) (M : Matrix (I × A) (I × A) ℂ)
    (h : ∀ a b, IsTraceClass (T (ancillaCorner M a b))) : IsTraceClass (tensorApply T M) := by
  classical
  have eq : tensorApply T M = ∑ a : A, ∑ b : A, productCoeff (T (ancillaCorner M a b)) (Matrix.single a b 1) := by
    ext ⟨i,c⟩ ⟨j,d⟩
    simp only [Matrix.sum_apply, productCoeff, Matrix.single_apply]
    have hsum (a : A) : (∑ b : A, T (ancillaCorner M a b) i j * (if a = c ∧ b = d then (1 : ℂ) else 0)) =
        if a = c then T (ancillaCorner M a d) i j else 0 := by
      by_cases ha : a = c <;> simp [ha, Finset.sum_ite_eq', Finset.sum_ite_eq]
    simp_rw [hsum]
    simp [Finset.sum_ite_eq', tensorApply,ancillaCorner, Matrix.submatrix_apply]
    rfl
  rw [eq]
  exact traceClass_sum _ _ (fun a _ => traceClass_sum _ _ (fun b _ =>
    traceClass_tensor (h a b) (traceClass_single a b 1)))

private theorem realTrace_fintype_ancilla {I A : Type} [Fintype A]
    {M : Matrix (I × A) (I × A) ℂ} (hM : IsTraceClass M) :
    realTrace M = ∑ a : A, realTrace (ancillaCorner M a a) := by
  let e := Equiv.prodComm A I
  unfold realTrace
  rw [← e.tsum_eq (fun k => (M k k).re)]
  have hs : Summable (fun p : A × I => (M (p.2,p.1) (p.2,p.1)).re) := e.summable_iff.mpr (sum_reDiag hM)
  change (∑' p : A × I, (M (p.2,p.1) (p.2,p.1)).re) = _
  rw [hs.tsum_prod,tsum_fintype]
  rfl

private theorem realTrace_finSum {A I : Type} (s : Finset A) (M : A → Matrix I I ℂ)
    (hM : ∀ i ∈ s, IsTraceClass (M i)) : realTrace (∑ i ∈ s, M i) = ∑ i ∈ s, realTrace (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [realTrace]
  | @insert a s ha ih =>
    have hs (j : A) (hj : j ∈ s) := hM j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, realTrace_add (hM a (Finset.mem_insert_self a s))
      (traceClass_sum s M hs), ih hs]

private theorem ae_map_finite_sum {Ω I J B : Type} [MeasureSpace Ω] {T : Ω → Matrix I I ℂ → Matrix J J ℂ}
    (hT : IsInstrument T) (s : Finset B) (M : B → Matrix I I ℂ) (hM : ∀ b ∈ s, IsTraceClass (M b)) :
    ∀ᵐ x, T x (∑ b ∈ s, M b) = ∑ b ∈ s, T x (M b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [hT.map_smul 0 (0 : Matrix I I ℂ) traceClass_zero] with x hx
    simpa using hx
  | @insert b s hb ih =>
    have hs (j : B) (hj : j ∈ s) := hM j (Finset.mem_insert_of_mem hj)
    filter_upwards [hT.map_add (M b) (∑ j ∈ s, M j) (hM b (Finset.mem_insert_self b s)) (traceClass_sum s M hs), ih hs] with x h₁ h₂
    simp [Finset.sum_insert hb,h₁,h₂]

private theorem density_ancilla_marginal {I A : Type} [Fintype A] (ρ : State (I × A)) :
    IsDensity (∑ a : A, ancillaCorner ρ.coefficients a a) := by
  have hs (a : A) := traceClass_ancillaCorner ρ.density.1 a a
  have htc := traceClass_sum Finset.univ _ (fun a _ => hs a)
  have hpos (a : A) : (ancillaCorner ρ.coefficients a a).PosSemidef :=
    (finite_quad_posSemidef ρ.density.2.1).submatrix _
  exact ⟨htc, posSemidef_finite_quad (Matrix.posSemidef_sum _ (fun a _ => hpos a)), sum_reDiag htc, by
    change realTrace (∑ a : A, ancillaCorner ρ.coefficients a a) = 1
    rw [realTrace_finSum _ _ (fun a _ => hs a), ← realTrace_fintype_ancilla ρ.density.1]
    exact ρ.density.2.2.2⟩

private theorem ae_amplified_traceClass {Ω I J A : Type} [MeasureSpace Ω] [Fintype A]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T) {X : Matrix (I × A) (I × A) ℂ}
    (hX : IsTraceClass X) : ∀ᵐ ω, IsTraceClass (tensorApply (T ω) X) := by
  have ht (a b : A) := hT.traceClass (ancillaCorner X a b) (traceClass_ancillaCorner hX a b)
  filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr (ht a)] with x hx
  exact traceClass_ancilla_operator _ X hx

private theorem ae_amplified_positive {Ω I J A : Type} [MeasureSpace Ω] [Fintype A]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T) (n : ℕ)
    (M : Matrix ((I × A) × Fin n) ((I × A) × Fin n) ℂ) (hM : IsTraceClass M) (hMp : IsPosOp M) :
    ∀ᵐ x, IsPosOp (tensorApply (tensorApply (T x) (A := A)) M) := by
  let q := Fintype.equivFin (A × Fin n)
  let g (K : Type) : (K × A) × Fin n ≃ K × Fin (Fintype.card (A × Fin n)) :=
    (Equiv.prodAssoc K A (Fin n)).trans (Equiv.prodCongr (Equiv.refl K) q)
  let S := M.submatrix (g I).symm (g I).symm
  have hs := traceClass_corner hM (g I).symm (g I).symm (g I).symm.injective (g I).symm.injective
  have hp := posSemidef_finite_quad ((finite_quad_posSemidef hMp).submatrix (g I).symm)
  filter_upwards [hT.completelyPositive _ S hs hp] with x hx
  have h := posSemidef_finite_quad ((finite_quad_posSemidef hx).submatrix (g J))
  have he : tensorApply (tensorApply (T x)) M = (tensorApply (T x) S).submatrix (g J) (g J) := by
    ext ⟨⟨i,a⟩,c⟩ ⟨⟨j,b⟩,d⟩
    change T x (fun u v => M ((u,a),c) ((v,b),d)) i j =
      T x (fun u v => M ((u,(q.symm (q (a,c))).1),(q.symm (q (a,c))).2)
        ((v,(q.symm (q (b,d))).1),(q.symm (q (b,d))).2)) i j
    simp
  rwa [he]

/-- Finite ancillary systems preserve the complete positivity, trace-class values and
normalization of an instrument with a measured classical record. -/
theorem instrument_finite_amplification {Ω I J A : Type} [MeasureSpace Ω] [Fintype A]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T) :
    IsInstrument (fun x => tensorApply (T x) (A := A)) := by
  refine ⟨?_,fun _ hX => ae_amplified_traceClass hT hX,?_,?_,ae_amplified_positive hT,?_⟩
  · intro X hX i j
    exact hT.measurable _ (traceClass_ancillaCorner hX i.2 j.2) i.1 j.1
  · intro X Y hX hY
    have h (a b : A) := hT.map_add _ _ (traceClass_ancillaCorner hX a b) (traceClass_ancillaCorner hY a b)
    filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr (h a)] with x hx
    ext ⟨i,a⟩ ⟨j,b⟩
    exact congrFun (congrFun (hx a b) i) j
  · intro c X hX
    have h (a b : A) := hT.map_smul c _ (traceClass_ancillaCorner hX a b)
    filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr (h a)] with x hx
    ext ⟨i,a⟩ ⟨j,b⟩
    exact congrFun (congrFun (hx a b) i) j
  · intro X hX
    let ρ : State (I × A) := ⟨X,hX⟩
    let Y := ∑ a : A, ancillaCorner X a a
    have hY : IsDensity Y := density_ancilla_marginal ρ
    have hx (a : A) := hT.traceClass (ancillaCorner X a a) (traceClass_ancillaCorner hX.1 a a)
    have he : ∀ᵐ x, realTrace (tensorApply (T x) X) = realTrace (T x Y) := by
      filter_upwards [ae_amplified_traceClass hT hX.1, ae_all_iff.mpr hx,
        ae_map_finite_sum hT Finset.univ (fun a => ancillaCorner X a a)
          (fun a _ => traceClass_ancillaCorner hX.1 a a)] with x h₁ h₂ h₃
      rw [realTrace_fintype_ancilla h₁, show T x Y = ∑ a, T x (ancillaCorner X a a) from h₃,
        realTrace_finSum _ _ (fun a _ => h₂ a)]
      rfl
    change (∫⁻ x, ENNReal.ofReal (realTrace (tensorApply (T x) X))) = 1
    refine (lintegral_congr_ae ?_).trans (hT.normalized Y hY)
    filter_upwards [he] with x hx
    exact congrArg ENNReal.ofReal hx

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity)
open QAlgorithms.Papers.Independent.Support50.P14 (oscillatorCharacteristic oscillatorWeylKernel)

namespace GaussRepeaterNoGo.BranchVerification

def occupationEquiv {I J : Type} (e : I ≃ J) : Occupation I ≃ Occupation J :=
  Equiv.arrowCongr e (Equiv.refl ℕ)

theorem reindex_density {I J : Type} {X : Matrix I I ℂ} (hX : IsDensity X) (f : J ≃ I) :
    IsDensity (X.submatrix f f) := by
  refine ⟨traceClass_corner hX.1 f f f.injective f.injective,
    posSemidef_finite_quad ((finite_quad_posSemidef hX.2.1).submatrix f),
    f.summable_iff.mpr hX.2.2.1,?_⟩
  exact (f.tsum_eq (fun a => (X a a).re)).trans hX.2.2.2

theorem characteristic_reindex_modes {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (X : Matrix (Occupation J) (Occupation J) ℂ) (z : I × Fin 2 → ℝ) :
    oscillatorCharacteristic (X.submatrix (occupationEquiv e) (occupationEquiv e)) z =
      oscillatorCharacteristic X (fun a => z (e.symm a.1,a.2)) := by
  let f := occupationEquiv e
  let z' (a : J × Fin 2) := z (e.symm a.1,a.2)
  have hW (u v : Occupation I) : oscillatorWeylKernel z u v =
      oscillatorWeylKernel z' (f u) (f v) := by
    unfold oscillatorWeylKernel
    rw [← e.prod_comp]
    simp [f,occupationEquiv,z']
  change (∑' u, ∑' v, X (f u) (f v) * oscillatorWeylKernel z v u) = _
  simp_rw [hW]
  calc
    _ = ∑' u : Occupation I, ∑' v : Occupation J, X (f u) v * oscillatorWeylKernel z' v (f u) :=
      tsum_congr (fun u => f.tsum_eq (fun v => X (f u) v * oscillatorWeylKernel z' v (f u)))
    _ = _ := f.tsum_eq (fun u : Occupation J => ∑' v : Occupation J, X u v * oscillatorWeylKernel z' v u)

theorem finite_mode_state_ext_characteristic {I : Type} [Fintype I]
    (hFin : ∀ {n : ℕ} (ρ σ : State (Occupation (Fin n))),
      (∀ z, oscillatorCharacteristic ρ.coefficients z = oscillatorCharacteristic σ.coefficients z) →
      ρ.coefficients = σ.coefficients)
    (ρ σ : State (Occupation I))
    (h : ∀ z, oscillatorCharacteristic ρ.coefficients z = oscillatorCharacteristic σ.coefficients z) :
    ρ.coefficients = σ.coefficients := by
  classical
  let e := (Fintype.equivFin I).symm
  let f := occupationEquiv e
  let ρ' : State (Occupation (Fin (Fintype.card I))) :=
    ⟨ρ.coefficients.submatrix f f,reindex_density ρ.density f⟩
  let σ' : State (Occupation (Fin (Fintype.card I))) :=
    ⟨σ.coefficients.submatrix f f,reindex_density σ.density f⟩
  have he := hFin ρ' σ' (fun z => by
    change oscillatorCharacteristic (ρ.coefficients.submatrix f f) z =
      oscillatorCharacteristic (σ.coefficients.submatrix f f) z
    rw [characteristic_reindex_modes e,characteristic_reindex_modes e]
    exact h _)
  ext i j
  have hE := congrFun (congrFun he (f.symm i)) (f.symm j)
  change ρ.coefficients (f (f.symm i)) (f (f.symm j)) = σ.coefficients (f (f.symm i)) (f (f.symm j)) at hE
  simpa only [Equiv.apply_symm_apply] using hE

theorem jointGaussian_data_eq_of_profile {I J : Type} [Fintype I] [Fintype J]
    (hFin : ∀ {n : ℕ} (ρ σ : State (Occupation (Fin n))),
      (∀ z, oscillatorCharacteristic ρ.coefficients z = oscillatorCharacteristic σ.coefficients z) →
      ρ.coefficients = σ.coefficients)
    {X Y : Matrix (Occupation I × Occupation J) (Occupation I × Occupation J) ℂ}
    (hX : JointGaussianData X) (hY : JointGaussianData Y)
    (hp : hX.mass = hY.mass) (hV : hX.covariance = hY.covariance) (hd : hX.mean = hY.mean) :
    X = Y := by
  let f := Equiv.sumArrowEquivProdArrow I J ℕ
  have hm := finite_mode_state_ext_characteristic hFin
    (⟨joinedKernel hX.state.coefficients,reindex_density hX.state.density f⟩ : State (Occupation (I ⊕ J)))
    (⟨joinedKernel hY.state.coefficients,reindex_density hY.state.density f⟩ : State (Occupation (I ⊕ J)))
    (fun z => by dsimp only; rw [hX.profile,hY.profile,hV,hd])
  have he : hX.state.coefficients = hY.state.coefficients := by
    ext i j
    have h' := congrFun (congrFun hm (f.symm i)) (f.symm j)
    change hX.state.coefficients (f (f.symm i)) (f (f.symm j)) =
      hY.state.coefficients (f (f.symm i)) (f (f.symm j)) at h'
    simpa only [Equiv.apply_symm_apply] using h'
  rw [hX.kernel,hY.kernel,hp,he]

end GaussRepeaterNoGo.BranchVerification

open MeasureTheory Filter Matrix
open scoped ENNReal
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity)

namespace GaussRepeaterNoGo.BranchVerification

private theorem ae_instrument_zero {Ω I J : Type} [MeasureSpace Ω] {T : Ω → Matrix I I ℂ → Matrix J J ℂ}
    (hT : IsInstrument T) : ∀ᵐ x, T x 0 = 0 := by
  filter_upwards [hT.map_smul 0 (0 : Matrix I I ℂ) traceClass_zero] with x hx
  simpa using hx

private theorem ae_instrument_sum {Ω I J L : Type} [MeasureSpace Ω]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    (s : Finset L) (A : L → Matrix I I ℂ) (hA : ∀ i ∈ s, IsTraceClass (A i)) :
    ∀ᵐ x, T x (∑ i ∈ s, A i) = ∑ i ∈ s, T x (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ae_instrument_zero hT
  | @insert i s hi ih =>
    have hs (j : L) (hj : j ∈ s) := hA j (Finset.mem_insert_of_mem hj)
    have hAdd := hT.map_add (A i) (∑ j ∈ s, A j) (hA i (Finset.mem_insert_self i s)) (traceClass_sum s A hs)
    filter_upwards [hAdd,ih hs] with x ha hxs
    simp only [Finset.sum_insert hi,ha,hxs]

private theorem ae_instrument_sub {Ω I J : Type} [MeasureSpace Ω]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    {A B : Matrix I I ℂ} (hA : IsTraceClass A) (hB : IsTraceClass B) :
    ∀ᵐ x, T x (A - B) = T x A - T x B := by
  have hn : IsTraceClass (-B) := by simpa using traceClass_scalar (-1) hB
  filter_upwards [hT.map_add A (-B) hA hn,hT.map_smul (-1) B hB] with x ha hs
  simpa [sub_eq_add_neg, show T x (-B) = -T x B by simpa using hs] using ha

private theorem determination_trace_measurable {Ω I J : Type} [MeasureSpace Ω] [Countable J]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T) {X : Matrix I I ℂ} (hX : IsTraceClass X) :
    Measurable (fun x => ENNReal.ofReal (realTrace (T x X))) := by
  apply Measurable.ennreal_ofReal
  exact Measurable.tsum (fun i => Complex.continuous_re.measurable.comp (hT.measurable X hX i i))

private theorem cutoff_expansion {I : Type} [DecidableEq I] (s : Finset I) (X : Matrix I I ℂ) :
    finiteFockCorner s X = ∑ i ∈ s, ∑ j ∈ s, (X i j) • Matrix.single i j (1 : ℂ) := by
  ext i j
  simp only [finiteFockCorner_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.single_apply,
    mul_ite,mul_one,mul_zero]
  have h (a : I) : (∑ b ∈ s, if a = i ∧ b = j then X a b else 0) =
      if a = i then (if j ∈ s then X a j else 0) else 0 := by
    by_cases ha : a = i <;> simp [ha,Finset.sum_ite_eq']
  simp_rw [h]
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [hi,hj,Finset.sum_ite_eq']

private theorem instruments_agree_cutoff {Ω I J : Type} [MeasureSpace Ω] [DecidableEq I]
    {T U : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T) (hU : IsInstrument U)
    (hUnits : ∀ i j, ∀ᵐ x, T x (Matrix.single i j 1) = U x (Matrix.single i j 1))
    (s : Finset I) (X : Matrix I I ℂ) : ∀ᵐ x, T x (finiteFockCorner s X) = U x (finiteFockCorner s X) := by
  rw [cutoff_expansion]
  let E (i j : I) := Matrix.single i j (1 : ℂ)
  have hE (i j : I) : IsTraceClass (E i j) := traceClass_single i j 1
  have hf (i j : I) : IsTraceClass (X i j • E i j) := traceClass_scalar _ (hE i j)
  have hin (i : I) : IsTraceClass (∑ j ∈ s, X i j • E i j) := traceClass_sum s _ (fun j _ => hf i j)
  have hh (i : I) : ∀ᵐ x, T x (∑ j ∈ s, X i j • E i j) = U x (∑ j ∈ s, X i j • E i j) := by
    have hj (j : I) : ∀ᵐ x, T x (X i j • E i j) = U x (X i j • E i j) := by
      filter_upwards [hT.map_smul (X i j) (E i j) (hE i j),hU.map_smul (X i j) (E i j) (hE i j),hUnits i j] with x h₁ h₂ h₃
      rw [h₁,h₂,h₃]
    have hs : ∀ᵐ x, ∀ j ∈ s, T x (X i j • E i j) = U x (X i j • E i j) := s.eventually_all.mpr fun j _ => hj j
    filter_upwards [ae_instrument_sum hT s _ (fun j _ => hf i j),ae_instrument_sum hU s _ (fun j _ => hf i j),hs] with x h₁ h₂ h₃
    rw [h₁,h₂]
    exact Finset.sum_congr rfl h₃
  have hss : ∀ᵐ x, ∀ i ∈ s, T x (∑ j ∈ s, X i j • E i j) = U x (∑ j ∈ s, X i j • E i j) := s.eventually_all.mpr fun i _ => hh i
  filter_upwards [ae_instrument_sum hT s _ (fun i _ => hin i),ae_instrument_sum hU s _ (fun i _ => hin i),hss] with x h₁ h₂ h₃
  rw [h₁,h₂]
  exact Finset.sum_congr rfl h₃

private theorem integrated_error_of_order_decomposition {Ω I J : Type} [MeasureSpace Ω] [Countable J]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    {X A D E : Matrix I I ℂ} (hA : IsTraceClass A) (hD : IsTraceClass D) (hE : IsTraceClass E)
    (hpD : IsPosOp D) (hpE : IsPosOp E) (he : X = A + (D-E)) (i j : J) :
    (∫⁻ x, ENNReal.ofReal ‖T x X i j - T x A i j‖) ≤ ENNReal.ofReal (realTrace D + realTrace E) := by
  have hDE : IsTraceClass (D-E) := by
    rw [sub_eq_add_neg]
    exact traceClass_add hD (by simpa using traceClass_scalar (-1) hE)
  have hle : ∀ᵐ x, ENNReal.ofReal ‖T x X i j - T x A i j‖ ≤
      ENNReal.ofReal (realTrace (T x D)) + ENNReal.ofReal (realTrace (T x E)) := by
    filter_upwards [hT.map_add A (D-E) hA hDE,ae_instrument_sub hT hD hE,
      hT.traceClass D hD,hT.traceClass E hE,ae_instrument_positive hT hD hpD,ae_instrument_positive hT hE hpE] with x ha hs htD htE hposD hposE
    have hdiff : T x X i j - T x A i j = T x D i j - T x E i j := by
      rw [he,ha,hs,Matrix.add_apply,Matrix.sub_apply]
      ring
    rw [hdiff, ← ENNReal.ofReal_add (realTrace_nonneg hposD) (realTrace_nonneg hposE)]
    exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (add_le_add
      (entry_norm_le_realTrace htD hposD i j) (entry_norm_le_realTrace htE hposE i j)))
  refine (lintegral_mono_ae hle).trans ?_
  rw [lintegral_add_left (determination_trace_measurable hT hD),instrument_integrated_pos_trace hT hD hpD,
    instrument_integrated_pos_trace hT hE hpE, ENNReal.ofReal_add (realTrace_nonneg hpD) (realTrace_nonneg hpE)]

/-- On arbitrary density operators, an instrument is determined up to null sets by the
countable family of matrix units. This includes infinite-support entangled inputs. -/
theorem instrument_ae_eq_on_density_of_matrix_units {Ω I J : Type} [MeasureSpace Ω] [Countable J]
    [DecidableEq I] {T U : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T) (hU : IsInstrument U)
    (hUnits : ∀ i j, ∀ᵐ x, T x (Matrix.single i j 1) = U x (Matrix.single i j 1))
    {X : Matrix I I ℂ} (hX : IsDensity X) : ∀ᵐ x, T x X = U x X := by
  have he (i j : J) : ∀ᵐ x, T x X i j = U x X i j := by
    let F (x : Ω) := ENNReal.ofReal ‖T x X i j - U x X i j‖
    have hm : Measurable F := ((hT.measurable X hX.1 i j).sub (hU.measurable X hX.1 i j)).norm.ennreal_ofReal
    have hz : (∫⁻ x, F x) = 0 := by
      apply le_antisymm ?_ bot_le
      apply ENNReal.le_of_forall_pos_le_add
      intro ε hε _
      have hε' : 0 < (ε : ℝ) / 2 := by exact div_pos (NNReal.coe_pos.mpr hε) zero_lt_two
      obtain ⟨s,D,E,hD,hE,hpD,hpE,hEq,he⟩ := density_finite_corner_positive_error hX _ hε'
      let A := finiteFockCorner s X
      let G (T : Ω → Matrix I I ℂ → Matrix J J ℂ) (x : Ω) :=
        ENNReal.ofReal ‖T x X i j - T x A i j‖
      have hA := traceClass_finiteFockCorner s hX.1
      have hc := instruments_agree_cutoff hT hU hUnits s X
      have hGT : Measurable (G T) := ((hT.measurable X hX.1 i j).sub (hT.measurable A hA i j)).norm.ennreal_ofReal
      have hle : ∀ᵐ x, F x ≤ G T x + G U x := by
        filter_upwards [hc] with x hx
        have hentry : T x A i j = U x A i j := congrFun (congrFun hx i) j
        have hdiff : T x X i j - U x X i j = (T x X i j - T x A i j) - (U x X i j - U x A i j) := by
          rw [hentry]; ring
        dsimp [F,G]
        rw [hdiff, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
      refine (lintegral_mono_ae hle).trans ?_
      rw [lintegral_add_left hGT]
      have huT := integrated_error_of_order_decomposition hT hA hD hE hpD hpE hEq i j
      have huU := integrated_error_of_order_decomposition hU hA hD hE hpD hpE hEq i j
      have hab : 0 ≤ realTrace D + realTrace E := add_nonneg (realTrace_nonneg hpD) (realTrace_nonneg hpE)
      refine (add_le_add huT huU).trans ?_
      change _ ≤ (0 : ℝ≥0∞) + ε
      rw [← ENNReal.ofReal_add hab hab,zero_add, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    filter_upwards [(lintegral_eq_zero_iff hm).mp hz] with x hx
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (ENNReal.ofReal_eq_zero.mp hx))
  have hall : ∀ᵐ x, ∀ i j : J, T x X i j = U x X i j := ae_all_iff.mpr (fun i => ae_all_iff.mpr (he i))
  filter_upwards [hall] with x hx
  exact Matrix.ext hx

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ENNReal ComplexOrder
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33
  (NuclearExpansion IsTraceClass IsTraceClassChannel IsDensity State tensorApply rankOne productCoeff)

namespace GaussRepeaterNoGo.BranchVerification

/-- Conjugation in the occupation basis by a bounded isometry. -/
noncomputable def isometricConjugation {I : Type}
    (U : Matrix I I ℂ) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  fun i j => matrixPairing (fun a b => star (U j a) * U i b) X

private theorem isometricEntryEffect {I : Type} (M : Matrix I I ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hU : ∀ z i, HasSum (fun j => M i j * z j) (U z i)) (i j : I) :
    ∃ F : Hilbert I →L[ℂ] Hilbert I,
      (∀ z a, HasSum (fun b => (star (M j a) * M i b) * z b) (F z a)) ∧
      ∀ x y, inner ℂ y (F x) = U x i * star (U y j) := by
  classical
  let v := U.toContinuousLinearMap.adjoint (numberBasis I j)
  have hj (y : Hilbert I) : inner ℂ v y = U y j := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact ((numberBasis I).repr_apply_apply (U y) j).symm
  have hv (a : I) : v a = star (M j a) := by
    have h := hj (numberBasis I a)
    rw [← inner_conj_symm, ← (numberBasis I).repr_apply_apply] at h
    have he := matrix_action_on_number M U hU j a
    change star (v a) = _ at h
    simpa only [star_star] using congrArg star (h.trans he)
  let F := ((lp.evalCLM ℂ (fun _ : I => ℂ) 2 i).comp U.toContinuousLinearMap).smulRight v
  refine ⟨F,?_,?_⟩
  · intro z a
    have hz := (hU z i).mul_left (star (M j a))
    have hval : F z a = star (M j a) * U z i := by
      change U z i * v a = star (M j a) * U z i
      rw [hv,mul_comm]
    rw [hval]
    exact hz.congr_fun fun b => by ring
  · intro x y
    change inner ℂ y (U x i • v) = _
    rw [inner_smul_right,← inner_conj_symm, hj]
    rfl

/-- The coefficient formula can use any nuclear expansion of the input. -/
theorem isometricConjugation_expansion {I : Type} (M : Matrix I I ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hU : ∀ z i, HasSum (fun j => M i j * z j) (U z i))
    {X : Matrix I I ℂ} (E : NuclearExpansion X) (i j : I) :
    isometricConjugation M X i j =
      ∑' k, U (E.left k) i * star (U (E.right k) j) := by
  obtain ⟨F,hF,h⟩ := isometricEntryEffect M U hU i j
  exact (BosonicLearn.effect_trace_pairing _ F hF X E).2.2.2.trans (tsum_congr fun k => h _ _)

private theorem isometricConjugation_traceClass {I : Type} (M : Matrix I I ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hU : ∀ z i, HasSum (fun j => M i j * z j) (U z i))
    {X : Matrix I I ℂ} (hX : IsTraceClass X) :
    IsTraceClass (isometricConjugation M X) := by
  obtain ⟨E⟩ := hX
  exact ⟨⟨U ∘ E.left,U ∘ E.right,by simpa using E.summable,
    isometricConjugation_expansion M U hU E⟩⟩

private theorem isometricConjugation_add {I : Type} (M : Matrix I I ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hU : ∀ z i, HasSum (fun j => M i j * z j) (U z i))
    {X Y : Matrix I I ℂ} (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    isometricConjugation M (X + Y) = isometricConjugation M X + isometricConjugation M Y := by
  obtain ⟨R⟩ := hX
  obtain ⟨S⟩ := hY
  ext i j
  obtain ⟨F,hF,_⟩ := isometricEntryEffect M U hU i j
  obtain ⟨hr,hrt,_,_⟩ := BosonicLearn.effect_trace_pairing _ F hF X R
  obtain ⟨hs,hst,_,_⟩ := BosonicLearn.effect_trace_pairing _ F hF Y S
  unfold isometricConjugation matrixPairing
  simp only [Matrix.add_apply,mul_add]
  simp_rw [fun a => (hr a).tsum_add (hs a)]
  exact hrt.tsum_add hst

private theorem isometricConjugation_smul {I : Type} (M : Matrix I I ℂ) (c : ℂ)
    (X : Matrix I I ℂ) : isometricConjugation M (c • X) = c • isometricConjugation M X := by
  ext i j
  exact matrixPairing_smul _ _ _

private theorem finite_gram_positive {I : Type} (f : ℕ → Hilbert I)
    (hf : Summable (fun k => ‖f k‖ * ‖f k‖)) :
    IsPosOp (fun i j => ∑' k, f k i * star (f k j)) := by
  intro T z
  have hs (i j : I) : Summable (fun k => f k i * star (f k j)) := by
    refine Summable.of_norm_bounded hf fun k => ?_
    rw [norm_mul,norm_star]
    exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) _ _) (lp.norm_apply_le_norm (by norm_num) _ _)
      (norm_nonneg _) (norm_nonneg _)
  have hs' (i j : I) : Summable (fun k => star (z i) * (f k i * star (f k j)) * z j) :=
    ((hs i j).mul_left _).mul_right _
  have he : (∑ i ∈ T, ∑ j ∈ T, star (z i) * (∑' k, f k i * star (f k j)) * z j) =
      ∑' k, ∑ i ∈ T, ∑ j ∈ T, star (z i) * (f k i * star (f k j)) * z j := by
    simp only [tsum_mul_left,tsum_mul_right]
    rw [Summable.tsum_finsetSum (fun i _ => summable_sum fun j _ => hs' i j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Summable.tsum_finsetSum (fun j _ => hs' i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← tsum_mul_left, ← tsum_mul_right]
  have hsq (k : ℕ) : (∑ i ∈ T, ∑ j ∈ T, star (z i) * (f k i * star (f k j)) * z j) =
      (‖∑ i ∈ T, star (z i) * f k i‖ ^ 2 : ℝ) := by
    let u := ∑ i ∈ T, star (z i) * f k i
    have hu : star u = ∑ j ∈ T, star (f k j) * z j := by simp [u,star_sum,star_mul]
    calc
      _ = u * star u := by
        rw [hu]
        unfold u
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        change u * star u = ((‖u‖ ^ 2 : ℝ) : ℂ)
        rw [Complex.star_def,Complex.mul_conj,Complex.sq_norm]
  rw [he]
  simp_rw [hsq]
  rw [← Complex.ofReal_tsum]
  exact ⟨Complex.ofReal_im _,by rw [Complex.ofReal_re]; exact tsum_nonneg fun _ => sq_nonneg _⟩

private theorem isometricConjugation_density {I : Type} [Countable I] (M : Matrix I I ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hU : ∀ z i, HasSum (fun j => M i j * z j) (U z i))
    {X : Matrix I I ℂ} (hX : IsDensity X) :
    IsDensity (isometricConjugation M X) := by
  classical
  obtain ⟨f,hf,ht,he⟩ := positive_gram_expansion hX.2.1 hX.2.2.1
  let E : NuclearExpansion X := ⟨f,f,hf,he⟩
  let Y := isometricConjugation M X
  have hY : IsTraceClass Y := isometricConjugation_traceClass M U hU hX.1
  have hEntry (i j : I) : Y i j = ∑' k, U (f k) i * star (U (f k) j) :=
    isometricConjugation_expansion M U hU E i j
  refine ⟨hY,?_,sum_reDiag hY,?_⟩
  · have hp := finite_gram_positive (U ∘ f) (by simpa using hf)
    have heY : Y = (fun i j => ∑' k, U (f k) i * star (U (f k) j)) := funext fun i => funext fun j => hEntry i j
    change IsPosOp Y
    rw [heY]
    exact hp
  · let E' : NuclearExpansion Y := ⟨U ∘ f,U ∘ f,by simpa using hf,hEntry⟩
    have hid : ∀ (z : Hilbert I) (i : I),
        HasSum (fun j => (1 : Matrix I I ℂ) i j * z j) (z i) := by
      classical
      intro z i
      refine (hasSum_ite_eq i (z i)).congr_fun fun j => ?_
      by_cases h : j = i
      · subst j; simp
      · simp [Matrix.one_apply,h,Ne.symm h]
    have htrace := (BosonicLearn.effect_trace_pairing _ (ContinuousLinearMap.id ℂ _) hid Y E').2.2.2
    have he' (i : I) : (∑' j, (1 : Matrix I I ℂ) i j * Y j i) = Y i i := by
      classical
      rw [tsum_eq_single i (by intro j hj; simp [Matrix.one_apply,Ne.symm hj])]
      simp
    simp_rw [he'] at htrace
    have hnorm (k : ℕ) : inner ℂ (U (f k)) (U (f k)) = ((‖f k‖ * ‖f k‖ : ℝ) : ℂ) := by
      rw [U.inner_map_map,inner_self_eq_norm_sq_to_K,pow_two,Complex.ofReal_mul]
      rfl
    simp only [E',Function.comp_apply,ContinuousLinearMap.id_apply,hnorm] at htrace
    change (∑' i, Complex.reCLM (Y i i)) = _
    rw [← Complex.reCLM.map_tsum (diagonal_summable hY),htrace,← Complex.ofReal_tsum]
    exact ht.trans hX.2.2.2

private theorem tsum_on_product_coordinate {I A : Type} (a : A)
    (f : I × A → ℂ) (h : ∀ p, p.2 ≠ a → f p = 0) :
    (∑' p, f p) = ∑' i, f (i,a) := by
  let e : I → I × A := fun i => (i,a)
  have he : Function.Injective e := fun i j hij => congrArg Prod.fst hij
  have hs : Function.support f ⊆ Set.range e := by
    intro p hp
    by_contra hn
    exact hp (h p (fun hpa => hn ⟨p.1, Prod.ext rfl hpa.symm⟩))
  exact (he.tsum_eq hs).symm

/-- The kernel formula for conjugation commutes with retaining off-diagonal
blocks of an arbitrary spectator basis. -/
theorem tensorApply_isometricConjugation {I A : Type} [DecidableEq A]
    (M : Matrix I I ℂ) (X : Matrix (I × A) (I × A) ℂ) :
    tensorApply (isometricConjugation M) X =
      isometricConjugation (productCoeff M (1 : Matrix A A ℂ)) X := by
  classical
  ext ⟨i,a⟩ ⟨j,b⟩
  unfold tensorApply isometricConjugation matrixPairing
  have h (v : I × A) : (∑' u : I × A,
      (star (productCoeff M (1 : Matrix A A ℂ) (j,b) v) *
        productCoeff M (1 : Matrix A A ℂ) (i,a) u) * X u v) =
      ∑' k : I, (star (productCoeff M (1 : Matrix A A ℂ) (j,b) v) * M i k) * X (k,a) v := by
    rw [tsum_on_product_coordinate a]
    · simp [productCoeff]
    · intro u hu
      simp [productCoeff,Matrix.one_apply,Ne.symm hu]
  simp_rw [h]
  rw [tsum_on_product_coordinate b]
  · simp [productCoeff]
  · intro v hv
    simp [productCoeff,Matrix.one_apply,Ne.symm hv]

/-- Every isometry of the full Hilbert space acts by a trace-preserving
completely positive map on the trace-class coefficient model. -/
theorem isometricConjugation_channel {I : Type} [Countable I] (M : Matrix I I ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hU : ∀ z i, HasSum (fun j => M i j * z j) (U z i)) :
    IsTraceClassChannel (isometricConjugation M) := by
  classical
  refine ⟨fun X hX => isometricConjugation_traceClass M U hU hX,
    fun X Y hX hY => isometricConjugation_add M U hU hX hY,
    (fun c X _ => isometricConjugation_smul M c X),?_⟩
  intro n ρ
  have hId : ∀ (z : Hilbert (Fin n)) (i : Fin n),
      HasSum (fun j => (1 : Matrix (Fin n) (Fin n) ℂ) i j * z j) ((LinearIsometry.id : Hilbert (Fin n) →ₗᵢ[ℂ] Hilbert (Fin n)) z i) := by
    intro z i
    refine (hasSum_ite_eq i (z i)).congr_fun fun j => ?_
    by_cases h : j = i
    · subst j; simp
    · simp [Matrix.one_apply,h,Ne.symm h]
  obtain ⟨UV,hUV⟩ := product_kernel_isometry M 1 U (LinearIsometry.id) hU hId
  rw [tensorApply_isometricConjugation]
  exact isometricConjugation_density _ UV hUV ρ.density

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ENNReal ComplexOrder
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass NuclearExpansion)

namespace GaussRepeaterNoGo.BranchVerification

theorem gram_kernel_of_vectors {I : Type} (f : ℕ → Hilbert I)
    (hf : Summable (fun k => ‖f k‖ * ‖f k‖)) :
    let J : Matrix I I ℂ := fun a b => ∑' k, f k a * star (f k b)
    IsTraceClass J ∧ IsPosOp J ∧ realTrace J = ∑' k, ‖f k‖ * ‖f k‖ := by
  classical
  let J : Matrix I I ℂ := fun a b => ∑' k, f k a * star (f k b)
  have hJ : IsTraceClass J := ⟨⟨f,f,hf,fun _ _ => rfl⟩⟩
  refine ⟨hJ,?_,?_⟩
  · intro s x
    have hs (i j : I) : Summable (fun k => f k i * star (f k j)) := by
      refine hf.of_norm_bounded fun k => ?_
      rw [norm_mul,norm_star]
      exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) (f k) i)
        (lp.norm_apply_le_norm (by norm_num) (f k) j) (norm_nonneg _) (norm_nonneg _)
    have he (i j) : HasSum (fun k => star (x i) * (f k i * star (f k j)) * x j)
        (star (x i) * J i j * x j) := ((hs i j).hasSum.mul_left _).mul_right _
    have sumHasSum (t : Finset I) {g : I → ℕ → ℂ} {a : I → ℂ}
        (hg : ∀ j ∈ t, HasSum (g j) (a j)) :
        HasSum (fun k => ∑ j ∈ t, g j k) (∑ j ∈ t, a j) := by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert b t hb ih =>
        simpa only [Finset.sum_insert hb] using
          (hg b (Finset.mem_insert_self _ _)).add (ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)))
    have hSum : HasSum (fun k => ∑ i ∈ s, ∑ j ∈ s, star (x i) * (f k i * star (f k j)) * x j)
        (∑ i ∈ s, ∑ j ∈ s, star (x i) * J i j * x j) :=
      sumHasSum s (fun i _ => sumHasSum s (fun j _ => he i j))
    have hn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, star (x i) * J i j * x j := by
      rw [← hSum.tsum_eq]
      apply tsum_nonneg
      intro k
      let v := ∑ i ∈ s, star (x i) * f k i
      have hv : ∑ j ∈ s, star (f k j) * x j = star v := by simp [v,star_sum,star_mul]
      have hq : (∑ i ∈ s, ∑ j ∈ s, star (x i) * (f k i * star (f k j)) * x j) =
          v * star v := by
        rw [← hv,Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [hq,Complex.star_def,Complex.mul_conj]
      exact (RCLike.ofReal_nonneg (K := ℂ)).mpr (Complex.normSq_nonneg _)
    exact ⟨(RCLike.nonneg_iff.mp hn).2,(RCLike.nonneg_iff.mp hn).1⟩
  · have hLp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hn (k : ℕ) : HasSum (fun i => ‖f k i‖^2) (‖f k‖ * ‖f k‖) := by
      have hS := (memℓp_gen_iff hLp).mp (f k).property
      have he := lp.norm_rpow_eq_tsum hLp (f k)
      have hs' : HasSum (fun i => ‖f k i‖ ^ (2 : ℝ≥0∞).toReal) (‖f k‖ ^ (2 : ℝ≥0∞).toReal) := by
        rw [he]
        exact hS.hasSum
      rw [← pow_two]
      have h2 (x : ℝ) : x ^ (2 : ℝ≥0∞).toReal = x ^ (2 : ℕ) := by norm_num
      simpa only [h2] using hs'
    have hProd : Summable fun z : ℕ × I => ‖f z.1 z.2‖^2 :=
      (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
        ⟨fun k => (hn k).summable,hf.congr (fun k => (hn k).tsum_eq.symm)⟩
    have hProd' : Summable (fun z : I × ℕ => ‖f z.2 z.1‖^2) :=
      (Equiv.prodComm I ℕ).summable_iff.mpr hProd
    have hd (i : I) : (J i i).re = ∑' k, ‖f k i‖^2 := by
      have hi : Summable (fun k => ‖f k i‖^2) := hProd'.prod_factor i
      have he (k : ℕ) : f k i * star (f k i) = ((‖f k i‖^2 : ℝ) : ℂ) := by
        rw [Complex.star_def,Complex.mul_conj,Complex.sq_norm]
      change (∑' k, f k i * star (f k i)).re = _
      simp_rw [he]
      exact congrArg Complex.re (Complex.ofRealCLM.map_tsum hi).symm
    change (∑' i, (J i i).re) = _
    simp_rw [hd]
    rw [← hProd'.tsum_prod]
    calc
      _ = ∑' p : ℕ × I, ‖f p.1 p.2‖^2 :=
        ((Equiv.prodComm ℕ I).tsum_eq (fun p : I × ℕ => ‖f p.2 p.1‖^2)).symm
      _ = _ := hProd.tsum_prod.trans (tsum_congr fun k => (hn k).tsum_eq)

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ENNReal ComplexOrder
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass)

namespace GaussRepeaterNoGo.BranchVerification

private theorem toRealTwo_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private theorem hilbert_square_sum {I : Type} (v : Hilbert I) :
    HasSum (fun i => ‖v i‖^2) (‖v‖^2) := by
  have hs := (memℓp_gen_iff toRealTwo_pos).mp v.property
  have he := lp.norm_rpow_eq_tsum toRealTwo_pos v
  have ht : HasSum (fun i => ‖v i‖ ^ (2 : ℝ≥0∞).toReal) (‖v‖ ^ (2 : ℝ≥0∞).toReal) := by
    rw [he]
    exact hs.hasSum
  have h2 (x : ℝ) : x ^ (2 : ℝ≥0∞).toReal = x ^ (2 : ℕ) := by norm_num
  simpa only [h2] using ht

def hilbertSlice {I J : Type} (v : Hilbert (I × J)) (j : J) : Hilbert I :=
  ⟨fun i => v (i,j), (memℓp_gen_iff toRealTwo_pos).mpr
    (((memℓp_gen_iff toRealTwo_pos).mp v.property).comp_injective
      (fun _ _ h => congrArg Prod.fst h))⟩

theorem hilbertSlice_square_sum {I J : Type} (v : Hilbert (I × J)) :
    HasSum (fun j => ‖hilbertSlice v j‖^2) (‖v‖^2) := by
  have hp := (Equiv.prodComm J I).hasSum_iff.mpr (hilbert_square_sum v)
  have hp' : HasSum (fun p : J × I => ‖v (p.2,p.1)‖^2) (‖v‖^2) := hp
  have h := hp'.summable.tsum_prod
  have he (j : J) : (∑' i, ‖v (i,j)‖^2) = ‖hilbertSlice v j‖^2 :=
    (hilbert_square_sum (hilbertSlice v j)).tsum_eq
  simp_rw [he] at h
  rw [← hp'.tsum_eq,h]
  exact ((hp'.summable.prod).congr (fun j => he j)).hasSum

noncomputable def purifiedKernel {I J : Type} (v : Hilbert (I × J)) : Matrix I I ℂ :=
  fun a b => ∑' k, v (a,k) * star (v (b,k))

theorem purifiedKernel_properties {I J : Type} [Countable J] (v : Hilbert (I × J)) :
    IsTraceClass (purifiedKernel v) ∧ IsPosOp (purifiedKernel v) ∧
      realTrace (purifiedKernel v) = ‖v‖^2 := by
  classical
  letI : Encodable J := Encodable.ofCountable J
  let f : ℕ → Hilbert I := Function.extend Encodable.encode (hilbertSlice v) 0
  have hF (j : J) : f (Encodable.encode j) = hilbertSlice v j :=
    Function.Injective.extend_apply Encodable.encode_injective _ _ _
  have h0 (k : ℕ) (hk : k ∉ Set.range (Encodable.encode (α := J))) : f k = 0 :=
    Function.extend_apply' _ _ _ hk
  have hf : HasSum (fun k => ‖f k‖ * ‖f k‖) (‖v‖^2) := by
    refine (Encodable.encode_injective.hasSum_iff (fun k hk => by rw [h0 k hk,norm_zero,zero_mul])).mp ?_
    change HasSum (fun j : J => ‖f (Encodable.encode j)‖ * ‖f (Encodable.encode j)‖) (‖v‖^2)
    simpa only [hF,pow_two] using hilbertSlice_square_sum v
  have he : (fun a b => ∑' k, f k a * star (f k b) : Matrix I I ℂ) = purifiedKernel v := by
    ext a b
    change (∑' k, f k a * star (f k b)) = ∑' j, v (a,j) * star (v (b,j))
    have hSupport : Function.support (fun k : ℕ => f k a * star (f k b)) ⊆ Set.range (Encodable.encode (α := J)) := by
      intro k hk
      by_contra hn
      exact hk (by simp [h0 k hn])
    rw [← Encodable.encode_injective.tsum_eq hSupport]
    exact tsum_congr fun j => by rw [hF]; rfl
  have h := gram_kernel_of_vectors f hf.summable
  dsimp only at h
  rw [he,hf.tsum_eq] at h
  exact h

theorem exists_purifying_vector {I : Type} [Countable I] {X : Matrix I I ℂ}
    (hX : IsTraceClass X) (hP : IsPosOp X) :
    ∃ v : Hilbert (I × ℕ), purifiedKernel v = X := by
  obtain ⟨f,hf,_,he⟩ := positive_gram_expansion hP (sum_reDiag hX)
  have hf' : Summable (fun k => ‖f k‖^2) := by simpa only [pow_two] using hf
  let u (p : I × ℕ) := f p.2 p.1
  have hu : Summable (fun p : I × ℕ => ‖u p‖^2) := by
    apply (Equiv.prodComm ℕ I).summable_iff.mp
    exact (summable_prod_of_nonneg fun _ => sq_nonneg _).mpr
      ⟨fun k => (hilbert_square_sum (f k)).summable,
        hf'.congr fun k => (hilbert_square_sum (f k)).tsum_eq.symm⟩
  let v : Hilbert (I × ℕ) := ⟨u,(memℓp_gen_iff toRealTwo_pos).mpr
    (by have h2 (x : ℝ) : x ^ (2 : ℝ≥0∞).toReal = x ^ (2 : ℕ) := by norm_num
        simpa only [h2] using hu)⟩
  exact ⟨v,by ext i j; exact (he i j).symm⟩

set_option maxHeartbeats 900000 in
noncomputable def relabelHilbert {I J : Type} (e : J ≃ I) : Hilbert I →ₗᵢ[ℂ] Hilbert J where
  toFun v := ⟨v ∘ e,(memℓp_gen_iff toRealTwo_pos).mpr
    (e.summable_iff.mpr ((memℓp_gen_iff toRealTwo_pos).mp v.property))⟩
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  norm_map' v := by
    let u : Hilbert J := ⟨v ∘ e,(memℓp_gen_iff toRealTwo_pos).mpr
      (e.summable_iff.mpr ((memℓp_gen_iff toRealTwo_pos).mp v.property))⟩
    change ‖u‖ = ‖v‖
    have hv : HasSum (fun j : J => ‖v (e j)‖^2) (‖v‖^2) :=
      e.hasSum_iff.mpr (hilbert_square_sum v)
    have hu := hilbert_square_sum u
    change HasSum (fun j : J => ‖v (e j)‖^2) (‖u‖^2) at hu
    exact (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg v)).mp (hu.unique hv)

theorem purifiedKernel_relabel {I J K : Type} (f : K ≃ J) (v : Hilbert (I × J)) :
    purifiedKernel (relabelHilbert (Equiv.prodCongr (Equiv.refl I) f) v) =
      purifiedKernel v := by
  ext a b
  exact f.tsum_eq (fun j => v (a,j) * star (v (b,j)))

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ComplexOrder ENNReal
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33
  (IsTraceClass IsTraceClassChannel NuclearExpansion IsDensity State tensorApply)

namespace GaussRepeaterNoGo.BranchVerification

private noncomputable def balanceVector {I : Type} (u v : Hilbert I) : Hilbert I :=
  (((Real.sqrt (‖u‖ * ‖v‖) / ‖u‖ : ℝ) : ℂ)) • u

private theorem norm_balanceVector {I : Type} (u v : Hilbert I) :
    ‖balanceVector u v‖ = Real.sqrt (‖u‖ * ‖v‖) := by
  by_cases hu : ‖u‖ = 0
  · simp [balanceVector,hu]
  unfold balanceVector
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_mul_cancel₀ _ hu]

private theorem balanceVector_cross {I : Type} (u v : Hilbert I) (i j : I) :
    balanceVector u v i * star (balanceVector v u j) = u i * star (v j) := by
  by_cases hu : ‖u‖ = 0
  · simp [norm_eq_zero.mp hu,balanceVector]
  by_cases hv : ‖v‖ = 0
  · simp [norm_eq_zero.mp hv,balanceVector]
  change ((Real.sqrt (‖u‖ * ‖v‖) / ‖u‖ : ℝ) : ℂ) * u i *
    star (((Real.sqrt (‖v‖ * ‖u‖) / ‖v‖ : ℝ) : ℂ) * v j) = _
  have h : (Real.sqrt (‖u‖ * ‖v‖) / ‖u‖) * (Real.sqrt (‖v‖ * ‖u‖) / ‖v‖) = 1 := by
    rw [mul_comm ‖v‖ ‖u‖,div_mul_div_comm,← pow_two, Real.sq_sqrt (by positivity),
      div_self (mul_ne_zero hu hv)]
  rw [star_mul,Complex.star_def,Complex.conj_ofReal,← Complex.star_def]
  calc
    _ = (((Real.sqrt (‖u‖ * ‖v‖) / ‖u‖) * (Real.sqrt (‖v‖ * ‖u‖) / ‖v‖) : ℝ) : ℂ) *
        (u i * star (v j)) := by push_cast; ring
    _ = _ := by rw [h,Complex.ofReal_one,one_mul]

private def twoColumns {I : Type} (u v : Hilbert I) : Hilbert (I × Fin 2) := by
  let w (p : I × Fin 2) := if p.2 = 0 then u p.1 else v p.1
  refine ⟨w,(memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr ?_⟩
  apply (Equiv.prodComm (Fin 2) I).summable_iff.mp
  apply summable_prod_of_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _) |>.mpr
  refine ⟨?_,summable_of_hasFiniteSupport (Set.toFinite _)⟩
  intro k
  fin_cases k
  · simpa [w] using (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp u.property
  · simpa [w] using (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp v.property

private theorem norm_twoColumns_sq {I : Type} (u v : Hilbert I) :
    ‖twoColumns u v‖ * ‖twoColumns u v‖ = ‖u‖^2 + ‖v‖^2 := by
  let hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h2 (x : ℝ) : x ^ ((2 : ℝ≥0∞).toReal) = x ^ (2 : ℕ) := by norm_num
  rw [← pow_two]
  simp_rw [← h2, lp.norm_rpow_eq_tsum hp]
  rw [← (Equiv.prodComm (Fin 2) I).tsum_eq]
  have hs := (memℓp_gen_iff hp).mp (twoColumns u v).property
  have hprod := ((Equiv.prodComm (Fin 2) I).summable_iff.mpr hs).tsum_prod
  dsimp only [Function.comp_apply] at hprod
  rw [hprod]
  rw [tsum_fintype,Fin.sum_univ_two]
  simp [twoColumns]

private theorem positive_completion_with_mass {I : Type} {X : Matrix I I ℂ} (E : NuclearExpansion X) :
    ∃ (Y : Matrix (I × Fin 2) (I × Fin 2) ℂ), IsTraceClass Y ∧ IsPosOp Y ∧
      realTrace Y = 2 * ∑' k, ‖E.left k‖ * ‖E.right k‖ ∧
      (∀ i j, Y (i,0) (j,1) = X i j) := by
  let z k := twoColumns (balanceVector (E.left k) (E.right k)) (balanceVector (E.right k) (E.left k))
  have hz (k : ℕ) : ‖z k‖ * ‖z k‖ = 2 * (‖E.left k‖ * ‖E.right k‖) := by
    rw [norm_twoColumns_sq,norm_balanceVector,norm_balanceVector,Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    ring
  let Y : Matrix (I × Fin 2) (I × Fin 2) ℂ := fun p q => ∑' k, z k p * star (z k q)
  have hs := (E.summable.mul_left 2).congr (fun k => (hz k).symm)
  obtain ⟨hY,hp,hTr⟩ := gram_kernel_of_vectors z hs
  change realTrace Y = _ at hTr
  rw [tsum_congr hz,tsum_mul_left] at hTr
  refine ⟨Y,hY,hp,hTr,?_⟩
  · intro i j
    rw [E.coefficients]
    exact tsum_congr fun k => balanceVector_cross _ _ _ _

private theorem density_scale_positive {I : Type} {X : Matrix I I ℂ}
    (hX : IsTraceClass X) (hp : IsPosOp X) (ht : 0 < realTrace X) :
    IsDensity ((((realTrace X)⁻¹ : ℝ) : ℂ) • X) := by
  refine ⟨traceClass_scalar _ hX,posOp_real_smul _ (inv_nonneg.mpr ht.le) hp,?_,?_⟩
  · exact sum_reDiag (traceClass_scalar _ hX)
  · change realTrace ((((realTrace X)⁻¹ : ℝ) : ℂ) • X) = 1
    rw [realTrace_real_smul,inv_mul_cancel₀ ht.ne']

theorem channel_amplification_preserves_positive_trace {I J A : Type} [Countable J] [Countable A]
    {T : Matrix I I ℂ → Matrix J J ℂ} (hT : IsTraceClassChannel T)
    {X : Matrix (I × A) (I × A) ℂ} (hX : IsTraceClass X) (hp : IsPosOp X) :
    IsTraceClass (tensorApply T X) ∧ IsPosOp (tensorApply T X) ∧
      realTrace (tensorApply T X) = realTrace X := by
  rcases (realTrace_nonneg hp).eq_or_lt with hz | hpos
  · rw [zero_of_positive_trace_zero hX hp hz.symm]
    have h0 : T 0 = 0 := by simpa using hT.2.2.1 0 0 traceClass_zero
    have he : tensorApply (A := A) T 0 = 0 := by
      ext i j
      exact congrFun (congrFun h0 i.1) j.1
    rw [he]
    exact ⟨traceClass_zero,posSemidef_finite_quad PosSemidef.zero,by simp [realTrace]⟩
  · let r := realTrace X
    let ρ : State (I × A) := ⟨((r⁻¹ : ℝ) : ℂ) • X,density_scale_positive hX hp hpos⟩
    have hY := traceClassChannel_map_density_countable_ancilla T hT ρ
    have hTr : realTrace (tensorApply T ρ.coefficients) = 1 := hY.2.2.2
    have he : tensorApply T X = (r : ℂ) • tensorApply T ρ.coefficients := by
      change _ = (r : ℂ) • tensorApply T (((r⁻¹ : ℝ) : ℂ) • X)
      rw [tensorApply_channel_smul hT _ hX,smul_smul,← Complex.ofReal_mul,
        mul_inv_cancel₀ hpos.ne',Complex.ofReal_one,one_smul]
    rw [he,realTrace_real_smul,hTr,mul_one]
    exact ⟨traceClass_scalar _ hY.1,posOp_real_smul _ hpos.le hY.2.1,rfl⟩

theorem traceClassChannel_entry_bound {I J : Type} [Countable J]
    {T : Matrix I I ℂ → Matrix J J ℂ} (hT : IsTraceClassChannel T)
    {X : Matrix I I ℂ} (E : NuclearExpansion X) (i j : J) :
    ‖T X i j‖ ≤ 2 * ∑' k, ‖E.left k‖ * ‖E.right k‖ := by
  obtain ⟨Y,hY,hp,hTr,he⟩ := positive_completion_with_mass E
  have h := channel_amplification_preserves_positive_trace hT hY hp
  have hh := entry_norm_le_realTrace h.1 h.2.1 (i,0) (j,1)
  have hx : tensorApply T Y (i,0) (j,1) = T X i j := by
    change T (fun u v => Y (u,0) (v,1)) i j = _
    simp_rw [he]
  rwa [hx,h.2.2,hTr] at hh

theorem traceClassChannel_tensor_countable {I J A : Type} [Countable I] [Countable J] [Countable A]
    {T : Matrix I I ℂ → Matrix J J ℂ} (hT : IsTraceClassChannel T) :
    IsTraceClassChannel (tensorApply (A := A) T) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro X hX
    obtain ⟨E⟩ := hX
    obtain ⟨Y,hY,hp,_,hXy⟩ := positive_completion_with_mass E
    let e (K : Type) : K × (A × Fin 2) ≃ (K × A) × Fin 2 := (Equiv.prodAssoc K A (Fin 2)).symm
    let U := Y.submatrix (e I) (e I)
    have hU : IsTraceClass U := traceClass_corner hY (e I) (e I) (e I).injective (e I).injective
    have hpU : IsPosOp U := posSemidef_finite_quad ((finite_quad_posSemidef hp).submatrix _)
    have hW : IsTraceClass (tensorApply T U) := by
      have hp' := realTrace_nonneg hpU
      rcases hp'.eq_or_lt with hz | hpos
      · rw [zero_of_positive_trace_zero hU hpU hz.symm]
        have hzero : tensorApply (A := A × Fin 2) T 0 = 0 := by
          ext i j
          change T 0 i.1 j.1 = 0
          simpa using congrFun (congrFun (hT.2.2.1 0 0 traceClass_zero) i.1) j.1
        rw [hzero]
        exact traceClass_zero
      · let r := realTrace U
        let ρ : State (I × (A × Fin 2)) := ⟨((r⁻¹ : ℝ) : ℂ) • U,density_scale_positive hU hpU hpos⟩
        have hd := traceClassChannel_map_density_countable_ancilla T hT ρ
        have hh := traceClass_scalar (r : ℂ) hd.1
        rw [tensorApply_channel_smul (T := T) hT _ hU,smul_smul,← Complex.ofReal_mul,
          mul_inv_cancel₀ hpos.ne',Complex.ofReal_one,one_smul] at hh
        exact hh
    let a (k : Fin 2) (p : J × A) := (p.1,p.2,k)
    have ha (k : Fin 2) : Function.Injective (a k) := fun u v h =>
      Prod.ext (congrArg (fun q : J × (A × Fin 2) => q.1) h)
        (congrArg (fun q : J × (A × Fin 2) => q.2.1) h)
    have hC := traceClass_corner hW (a 0) (a 1) (ha 0) (ha 1)
    convert hC using 1
    ext i j
    change T (fun u v => X (u,i.2) (v,j.2)) i.1 j.1 =
      T (fun u v => Y ((u,i.2),0) ((v,j.2),1)) i.1 j.1
    simp_rw [hXy]
  · intro X Y hX hY
    ext i j
    let eI (a : A) (u : I) := (u,a)
    have he (a : A) : Function.Injective (eI a) := fun _ _ h => congrArg Prod.fst h
    exact congrFun (congrFun (hT.2.1 (X.submatrix (eI i.2) (eI j.2))
      (Y.submatrix (eI i.2) (eI j.2)) (traceClass_corner hX _ _ (he _) (he _))
      (traceClass_corner hY _ _ (he _) (he _))) i.1) j.1
  · exact fun c X hX => tensorApply_channel_smul hT c hX
  · intro n ρ
    let eI := Equiv.prodAssoc I A (Fin n)
    let eJ := Equiv.prodAssoc J A (Fin n)
    let σ : State (I × (A × Fin n)) :=
      ⟨ρ.coefficients.submatrix eI.symm eI.symm,reindex_density ρ.density eI.symm⟩
    have hs := reindex_density (traceClassChannel_map_density_countable_ancilla T hT σ) eJ
    exact hs

end GaussRepeaterNoGo.BranchVerification

open Matrix Filter
open scoped ENNReal Topology
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsTraceClassChannel NuclearExpansion)

namespace GaussRepeaterNoGo.BranchVerification

private theorem two_holder : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
  simpa using Real.HolderConjugate.two_two

private noncomputable def columnNorms {I : Type} (v : Hilbert (I × ℕ)) : Hilbert ℕ :=
  ⟨fun k => (‖hilbertSlice v k‖ : ℂ), (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr (by
    have h (r : ℝ) : r ^ (2 : ℝ≥0∞).toReal = r ^ (2 : ℕ) := by norm_num
    simpa [h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using
      (hilbertSlice_square_sum v).summable)⟩

private theorem norm_columnNorms {I : Type} (v : Hilbert (I × ℕ)) : ‖columnNorms v‖ = ‖v‖ := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (columnNorms v)
  have h₂ (r : ℝ) : r ^ (2 : ℝ≥0∞).toReal = r ^ (2 : ℕ) := by norm_num
  simp only [h₂] at h
  change ‖columnNorms v‖^2 = ∑' k, ‖(‖hilbertSlice v k‖ : ℂ)‖^2 at h
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    (hilbertSlice_square_sum v).tsum_eq] at h
  nlinarith [norm_nonneg (columnNorms v), norm_nonneg v]

private noncomputable def mixedPurification {I : Type} (u v : Hilbert (I × ℕ)) : Matrix I I ℂ :=
  fun i j => ∑' k, u (i,k) * star (v (j,k))

private def mixedPurification_expansion {I : Type} (u v : Hilbert (I × ℕ)) :
    NuclearExpansion (mixedPurification u v) where
  left := hilbertSlice u
  right := hilbertSlice v
  summable := by
    have h := lp.summable_mul two_holder (columnNorms u) (columnNorms v)
    change Summable (fun k => ‖(‖hilbertSlice u k‖ : ℂ)‖ * ‖(‖hilbertSlice v k‖ : ℂ)‖) at h
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using h
  coefficients := fun _ _ => rfl

private theorem mixedPurification_image_bound {I J : Type} [Countable J]
    {T : Matrix I I ℂ → Matrix J J ℂ} (hT : IsTraceClassChannel T)
    (u v : Hilbert (I × ℕ)) (i j : J) :
    ‖T (mixedPurification u v) i j‖ ≤ 2 * (‖u‖ * ‖v‖) := by
  refine (traceClassChannel_entry_bound hT (mixedPurification_expansion u v) i j).trans ?_
  have h := lp.tsum_mul_le_mul_norm' two_holder (columnNorms u) (columnNorms v)
  change ∑' k, ‖(‖hilbertSlice u k‖ : ℂ)‖ * ‖(‖hilbertSlice v k‖ : ℂ)‖ ≤ _ at h
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),norm_columnNorms] at h
  exact mul_le_mul_of_nonneg_left h (by norm_num)

private theorem mixed_terms_summable {I : Type} (u v : Hilbert (I × ℕ)) (i j : I) :
    Summable (fun k => u (i,k) * star (v (j,k))) := by
  let E := mixedPurification_expansion u v
  refine E.summable.of_norm_bounded fun k => ?_
  change ‖(hilbertSlice u k) i * star ((hilbertSlice v k) j)‖ ≤ _
  rw [norm_mul,norm_star]
  exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) _ _) (lp.norm_apply_le_norm (by norm_num) _ _)
    (norm_nonneg _) (norm_nonneg _)

private theorem purifiedKernel_sub {I : Type} (u v : Hilbert (I × ℕ)) :
    purifiedKernel u - purifiedKernel v =
      mixedPurification (u-v) u + mixedPurification v (u-v) := by
  ext i j
  change (∑' k, u (i,k) * star (u (j,k))) - (∑' k, v (i,k) * star (v (j,k))) =
    (∑' k, (u-v) (i,k) * star (u (j,k))) + (∑' k, v (i,k) * star ((u-v) (j,k)))
  rw [← (mixed_terms_summable u u i j).tsum_sub (mixed_terms_summable v v i j),
    ← (mixed_terms_summable (u-v) u i j).tsum_add (mixed_terms_summable v (u-v) i j)]
  refine tsum_congr fun k => ?_
  change u (i,k) * star (u (j,k)) - v (i,k) * star (v (j,k)) =
    (u (i,k)-v (i,k)) * star (u (j,k)) + v (i,k) * star (u (j,k)-v (j,k))
  rw [star_sub]
  ring

theorem purifiedKernel_channel_tendsto {I J : Type} [Countable J]
    {T : Matrix I I ℂ → Matrix J J ℂ} (hT : IsTraceClassChannel T)
    {v : ℕ → Hilbert (I × ℕ)} {u : Hilbert (I × ℕ)} (hu : Tendsto v atTop (𝓝 u))
    (i j : J) : Tendsto (fun k => T (purifiedKernel (v k)) i j) atTop (𝓝 (T (purifiedKernel u) i j)) := by
  have hZero : Tendsto (fun k => ‖v k-u‖) atTop (𝓝 0) := by
    simpa using (hu.sub (tendsto_const_nhds (x := u))).norm
  have h₁ := hZero.mul hu.norm
  have h₂ := tendsto_const_nhds (x := ‖u‖) |>.mul hZero
  have hlim : Tendsto (fun k => 2 * (‖v k-u‖ * ‖v k‖) + 2 * (‖u‖ * ‖v k-u‖)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul h₁ |>.add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul h₂)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hlim
  let X := purifiedKernel (v k)
  let Y := purifiedKernel u
  have hX : IsTraceClass X := (purifiedKernel_properties (v k)).1
  have hY : IsTraceClass Y := (purifiedKernel_properties u).1
  have hsub : T (X-Y) = T X - T Y := by
    have hy : IsTraceClass (-Y) := by simpa using traceClass_scalar (-1) hY
    rw [sub_eq_add_neg,hT.2.1 _ _ hX hy,show -Y = (-1 : ℂ) • Y by simp,hT.2.2.1 _ _ hY]
    simp [sub_eq_add_neg]
  let M := mixedPurification (v k-u) (v k)
  let N := mixedPurification u (v k-u)
  have he : T X - T Y = T M + T N := by
    rw [← hsub,purifiedKernel_sub]
    exact hT.2.1 _ _ ⟨mixedPurification_expansion _ _⟩ ⟨mixedPurification_expansion _ _⟩
  change ‖(T X - T Y) i j‖ ≤ _
  rw [he,Matrix.add_apply]
  exact (norm_add_le _ _).trans (add_le_add
    (mixedPurification_image_bound hT _ _ _ _) (mixedPurification_image_bound hT _ _ _ _))

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ENNReal
open QAlgorithms.RealRegisters (Hilbert)

namespace GaussRepeaterNoGo.BranchVerification

private theorem hilbertTwo_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private def pullHilbert {I J : Type} (v : Hilbert I) (e : J → I) (he : Function.Injective e) :
    Hilbert J :=
  ⟨v ∘ e,(memℓp_gen_iff hilbertTwo_pos).mpr
    (((memℓp_gen_iff hilbertTwo_pos).mp v.property).comp_injective he)⟩

set_option maxHeartbeats 1000000 in
private def hilbertProduct {I J : Type} (u : Hilbert I) (v : Hilbert J) : Hilbert (I × J) := by
  refine ⟨fun p => u p.1 * v p.2,(memℓp_gen_iff hilbertTwo_pos).mpr ?_⟩
  simp_rw [norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  have hu := (memℓp_gen_iff hilbertTwo_pos).mp u.property
  have hv := (memℓp_gen_iff hilbertTwo_pos).mp v.property
  exact hu.mul_of_nonneg hv (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    (fun _ => Real.rpow_nonneg (norm_nonneg _) _)

private def tensorPurifications {I H J B K : Type} (u : Hilbert ((I × H) × J))
    (v : Hilbert ((B × I) × K)) (i : I) : Hilbert ((B × H) × (J × K)) :=
  pullHilbert
    (hilbertProduct
      (pullHilbert u (fun p : H × J => ((i,p.1),p.2)) (fun _ _ e =>
        Prod.ext (congrArg (fun p : (I × H) × J => p.1.2) e) (congrArg (fun p : (I × H) × J => p.2) e)))
      (pullHilbert v (fun p : B × K => ((p.1,i),p.2)) (fun _ _ e =>
        Prod.ext (congrArg (fun p : (B × I) × K => p.1.1) e) (congrArg (fun p : (B × I) × K => p.2) e))))
    (fun p => ((p.1.2,p.2.1),(p.1.1,p.2.2))) (fun _ _ e =>
      Prod.ext
        (Prod.ext (congrArg (fun p : (H × J) × (B × K) => p.2.1) e)
          (congrArg (fun p : (H × J) × (B × K) => p.1.1) e))
        (Prod.ext (congrArg (fun p : (H × J) × (B × K) => p.1.2) e)
          (congrArg (fun p : (H × J) × (B × K) => p.2.2) e)))

noncomputable def contractPurifications {I H J B K : Type} (u : Hilbert ((I × H) × J))
    (v : Hilbert ((B × I) × K)) (w : I → ℝ) (s : Finset I) :
    Hilbert ((B × H) × (J × K)) :=
  ∑ i ∈ s, ((w i : ℂ)⁻¹) • tensorPurifications u v i

theorem contractPurifications_eval {I H J B K : Type} (u : Hilbert ((I × H) × J))
    (v : Hilbert ((B × I) × K)) (w : I → ℝ) (s : Finset I) (b : B) (h : H) (j : J) (k : K) :
    contractPurifications u v w s ((b,h),(j,k)) =
      ∑ i ∈ s, ((w i : ℂ)⁻¹) * (u ((i,h),j) * v ((b,i),k)) := by
  change (lp.evalCLM ℂ (fun _ : (B × H) × (J × K) => ℂ) 2 ((b,h),(j,k)))
    (∑ i ∈ s, ((w i : ℂ)⁻¹) • tensorPurifications u v i) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

private theorem mixed_inner_summable {I : Type} (u v : Hilbert I) :
    Summable (fun i => ‖u i * star (v i)‖) := by
  simp_rw [norm_mul,norm_star]
  exact lp.summable_mul (p := 2) (q := 2) (by simpa using Real.HolderConjugate.two_two) u v

theorem contractPurifications_kernel {I H J B K : Type} (u : Hilbert ((I × H) × J))
    (v : Hilbert ((B × I) × K)) (w : I → ℝ) (s : Finset I) (b c : B) (h g : H) :
    purifiedKernel (contractPurifications u v w s) (b,h) (c,g) =
      ∑ i ∈ s, ∑ l ∈ s, ((w i : ℂ) * (w l : ℂ))⁻¹ *
        purifiedKernel u (i,h) (l,g) * purifiedKernel v (b,i) (c,l) := by
  let f (i l : I) (j : J) := u ((i,h),j) * star (u ((l,g),j))
  let d (i l : I) (k : K) := v ((b,i),k) * star (v ((c,l),k))
  let a (i l : I) : ℂ := ((w i : ℂ) * (w l : ℂ))⁻¹
  have hu (i l) : Summable fun j => ‖f i l j‖ :=
    mixed_inner_summable
      (pullHilbert u (fun j => ((i,h),j)) (fun _ _ h => congrArg Prod.snd h))
      (pullHilbert u (fun j => ((l,g),j)) (fun _ _ h => congrArg Prod.snd h))
  have hv (i l) : Summable fun k => ‖d i l k‖ :=
    mixed_inner_summable
      (pullHilbert v (fun k => ((b,i),k)) (fun _ _ h => congrArg Prod.snd h))
      (pullHilbert v (fun k => ((c,l),k)) (fun _ _ h => congrArg Prod.snd h))
  change (∑' p : J × K, contractPurifications u v w s ((b,h),p) *
      star (contractPurifications u v w s ((c,g),p))) =
    ∑ i ∈ s, ∑ l ∈ s, a i l * (∑' j, f i l j) * (∑' k, d i l k)
  have hTerm (p : J × K) : contractPurifications u v w s ((b,h),p) *
      star (contractPurifications u v w s ((c,g),p)) =
      ∑ i ∈ s, ∑ l ∈ s, a i l * (f i l p.1 * d i l p.2) := by
    rw [contractPurifications_eval,contractPurifications_eval,star_sum,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    simp only [star_mul,star_inv,Complex.star_def,Complex.conj_ofReal,map_inv₀,a,f,d,_root_.mul_inv_rev]
    ring
  simp_rw [hTerm]
  have hs (i l) : Summable (fun p : J × K => a i l * (f i l p.1 * d i l p.2)) :=
    ((hu i l).mul_norm (hv i l)).of_norm.mul_left _
  have hS {α : Type} (t : Finset I) (g : I → α → ℂ) (hg : ∀ i ∈ t, Summable (g i)) :
      (∑' i, ∑ j ∈ t, g j i) = ∑ j ∈ t, ∑' i, g j i := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert b t hb ih =>
      simp only [Finset.sum_insert hb]
      have ht (i : I) (hi : i ∈ t) := hg i (Finset.mem_insert_of_mem hi)
      rw [(hg b (Finset.mem_insert_self _ _)).tsum_add (summable_sum ht),ih ht]
  rw [hS _ _ (fun i _ => summable_sum (fun l _ => hs i l))]
  apply Finset.sum_congr rfl
  intro i _
  rw [hS _ _ (fun l _ => hs i l)]
  apply Finset.sum_congr rfl
  intro l _
  rw [tsum_mul_left, ← tsum_mul_tsum_of_summable_norm (hu i l) (hv i l),mul_assoc]

end GaussRepeaterNoGo.BranchVerification

open Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33
  (IsTraceClass IsTraceClassChannel tensorApply)

namespace GaussRepeaterNoGo.BranchVerification

private theorem traceClassChannel_finiteSum {A B K : Type}
    (T : Matrix A A ℂ → Matrix B B ℂ) (hT : IsTraceClassChannel T)
    (s : Finset K) (M : K → Matrix A A ℂ) (hM : ∀ k ∈ s, IsTraceClass (M k)) :
    T (∑ k ∈ s, M k) = ∑ k ∈ s, T (M k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [zero_smul] using hT.2.2.1 0 0 traceClass_zero
  | @insert k s hk ih =>
    have ht (j : K) (hj : j ∈ s) := hM j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hk,Finset.sum_insert hk,hT.2.1 _ _
      (hM k (Finset.mem_insert_self _ _)) (traceClass_sum _ _ ht),ih ht]

/-- On a finite input corner, applying a channel to the output half of a
weighted Choi kernel commutes with reconstructing the map. The two output
bases may be infinite. -/
theorem recoverChoiCorner_channel_factor {I A B : Type} [Fintype I]
    (w : I → ℝ) (J : Matrix (I × A) (I × A) ℂ) (hJ : IsTraceClass J)
    (T : Matrix A A ℂ → Matrix B B ℂ) (hT : IsTraceClassChannel T)
    (X : Matrix I I ℂ) :
    recoverChoiCorner w (fun p q : I × B =>
      tensorApply T (J.submatrix (fun z : A × I => (z.2,z.1)) (fun z : A × I => (z.2,z.1))) (p.2,p.1) (q.2,q.1)) X = T (recoverChoiCorner w J X) := by
  let J₀ (i j : I) := J.submatrix (fun a : A => (i,a)) (fun b : A => (j,b))
  let c (i j : I) : ℂ := ((w i : ℂ) * (w j : ℂ))⁻¹ * X i j
  have h₀ (i j : I) : IsTraceClass (J₀ i j) :=
    traceClass_corner hJ _ _ (fun _ _ h => congrArg Prod.snd h) (fun _ _ h => congrArg Prod.snd h)
  have h₁ (i j : I) : IsTraceClass (c i j • J₀ i j) := traceClass_scalar _ (h₀ _ _)
  have hre : recoverChoiCorner w J X = ∑ i, ∑ j, c i j • J₀ i j := by
    ext a b
    simp [recoverChoiCorner,Matrix.sum_apply,Matrix.smul_apply,c,J₀]
  rw [hre,traceClassChannel_finiteSum T hT Finset.univ _ (fun i _ => traceClass_sum _ _ (fun j _ => h₁ i j))]
  simp_rw [fun i => traceClassChannel_finiteSum T hT Finset.univ (fun j => c i j • J₀ i j) (fun j _ => h₁ i j)]
  simp_rw [fun i j => hT.2.2.1 (c i j) (J₀ i j) (h₀ i j)]
  ext a b
  simp only [recoverChoiCorner,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,tensorApply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rfl

end GaussRepeaterNoGo.BranchVerification

open Matrix MeasureTheory
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (tensorApply IsDensity rankOne)

namespace GaussRepeaterNoGo.BranchVerification

noncomputable def multimodeSchmidtWeight {I : Type} [Fintype I] (r : ℝ) (u : Occupation I) : ℝ :=
  ∏ i, Real.sqrt (1-r^2) * r^(u i)

theorem multimodeSchmidtWeight_pos {I : Type} [Fintype I] {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (u : Occupation I) :
    0 < multimodeSchmidtWeight r u := by
  unfold multimodeSchmidtWeight
  have h : 0 < 1 - r^2 := by nlinarith
  exact Finset.prod_pos (fun i _ => mul_pos (Real.sqrt_pos.2 h) (pow_pos hr _))

theorem multimodeSqueezedProbe_slice {I : Type} [Fintype I] [DecidableEq (Occupation I)]
    (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) (i j : Occupation I) :
    (show Matrix (Occupation I) (Occupation I) ℂ from
      fun a b => (multimodeSqueezedProbe r hr hr').coefficients (a,i) (b,j)) =
      ((multimodeSchmidtWeight r i : ℂ) * (multimodeSchmidtWeight r j : ℂ)) • Matrix.single i j 1 := by
  classical
  ext a b
  rw [multimodeSqueezedProbe_entries,Matrix.smul_apply,Matrix.single_apply]
  have hEq (k : I) : (squeezedProbeState r hr hr').coefficients
      (pairingOccupations I (a,i) k) (pairingOccupations I (b,j) k) =
      (if a k = i k then (↑(Real.sqrt (1-r^2) * r^(i k)) : ℂ) else 0) *
      (if b k = j k then (↑(Real.sqrt (1-r^2) * r^(j k)) : ℂ) else 0) := by
    change squeezedProbeCoeff r ![a k,i k] * star (squeezedProbeCoeff r ![b k,j k]) = _
    by_cases ha : a k = i k <;> by_cases hb : b k = j k <;>
      simp [squeezedProbeCoeff,ha,hb,Complex.star_def]
  simp_rw [hEq]
  by_cases ha : a = i <;> by_cases hb : b = j
  · subst a
    subst b
    simp [multimodeSchmidtWeight,← Finset.prod_mul_distrib]
  · obtain ⟨k,hk⟩ : ∃ k, b k ≠ j k := by simpa [funext_iff] using hb
    rw [Finset.prod_eq_zero (Finset.mem_univ k)]
    · simp [hb,Ne.symm hb]
    · simp [hk]
  · obtain ⟨k,hk⟩ : ∃ k, a k ≠ i k := by simpa [funext_iff] using ha
    rw [Finset.prod_eq_zero (Finset.mem_univ k)]
    · simp [ha,Ne.symm ha]
    · simp [hk]
  · obtain ⟨k,hk⟩ : ∃ k, a k ≠ i k := by simpa [funext_iff] using ha
    rw [Finset.prod_eq_zero (Finset.mem_univ k)]
    · simp [ha,Ne.symm ha]
    · simp [hk]

/-- Taking the reference slice of the multimode probe recovers the action
on a number-basis matrix unit multiplied by a strictly positive weight. -/
theorem instrument_multimode_choi_slice {Ω I J : Type} [MeasureSpace Ω] [Fintype I]
    {T : Ω → Matrix (Occupation I) (Occupation I) ℂ → Matrix J J ℂ}
    (hT : IsInstrument T) {r : ℝ} (hr : 0 < r) (hr' : r < 1) (i j : Occupation I) :
    ∀ᵐ x, (show Matrix J J ℂ from fun a b => tensorApply (T x)
      (multimodeSqueezedProbe r hr.le hr').coefficients (a,i) (b,j)) =
      ((multimodeSchmidtWeight r i : ℂ) * (multimodeSchmidtWeight r j : ℂ)) •
        T x (Matrix.single i j 1) := by
  classical
  filter_upwards [hT.map_smul ((multimodeSchmidtWeight r i : ℂ) * (multimodeSchmidtWeight r j : ℂ))
    (Matrix.single i j 1) (traceClass_single i j 1)] with x hx
  change T x (fun a b => (multimodeSqueezedProbe r hr.le hr').coefficients (a,i) (b,j)) = _
  rw [multimodeSqueezedProbe_slice,hx]

/-- A faithful multimode squeezed probe determines an instrument on
arbitrary density inputs, including inputs with infinite number support. -/
theorem instrument_ae_eq_of_multimode_choi {Ω I J : Type} [MeasureSpace Ω] [Fintype I] [Countable J]
    {T U : Ω → Matrix (Occupation I) (Occupation I) ℂ → Matrix J J ℂ}
    (hT : IsInstrument T) (hU : IsInstrument U) {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hProbe : ∀ᵐ x, tensorApply (T x) (multimodeSqueezedProbe r hr.le hr').coefficients =
      tensorApply (U x) (multimodeSqueezedProbe r hr.le hr').coefficients)
    {X : Matrix (Occupation I) (Occupation I) ℂ} (hX : IsDensity X) :
    ∀ᵐ x, T x X = U x X := by
  classical
  apply instrument_ae_eq_on_density_of_matrix_units hT hU _ hX
  intro i j
  let c : ℂ := (multimodeSchmidtWeight r i : ℂ) * (multimodeSchmidtWeight r j : ℂ)
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (multimodeSchmidtWeight_pos hr hr' i).ne')
    (Complex.ofReal_ne_zero.mpr (multimodeSchmidtWeight_pos hr hr' j).ne')
  filter_upwards [hProbe,instrument_multimode_choi_slice hT hr hr' i j,
    instrument_multimode_choi_slice hU hr hr' i j] with x hx ht hu
  have hs : c • T x (Matrix.single i j 1) = c • U x (Matrix.single i j 1) := by rw [← ht,← hu,hx]
  ext a b
  exact mul_left_cancel₀ hc (congrFun (congrFun hs a) b)

end GaussRepeaterNoGo.BranchVerification

open Matrix MeasureTheory
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsTraceClassChannel tensorApply)

namespace GaussRepeaterNoGo.BranchVerification

private theorem finiteCorner_sum_matrixUnits {I : Type} [DecidableEq I]
    (s : Finset I) (X : Matrix I I ℂ) :
    finiteFockCorner s X = ∑ i ∈ s, ∑ j ∈ s, X i j • Matrix.single i j (1 : ℂ) := by
  ext i j
  simp only [finiteFockCorner_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.single_apply,
    mul_ite,mul_one,mul_zero]
  have h (a : I) : (∑ b ∈ s, if a = i ∧ b = j then X a b else 0) =
      if a = i then (if j ∈ s then X a j else 0) else 0 := by
    by_cases ha : a = i <;> simp [ha,Finset.sum_ite_eq']
  simp_rw [h]
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [hi,hj,Finset.sum_ite_eq']

theorem instrument_ae_sum_of_traceClass {Ω I O J : Type} [MeasureSpace Ω]
    {P : Ω → Matrix I I ℂ → Matrix O O ℂ} (hP : IsInstrument P)
    (s : Finset J) (X : J → Matrix I I ℂ) (hX : ∀ i ∈ s, IsTraceClass (X i)) :
    ∀ᵐ x, P x (∑ i ∈ s, X i) = ∑ i ∈ s, P x (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [hP.map_smul 0 0 traceClass_zero] with x h
    simpa using h
  | @insert i s hi ih =>
    have hs (j : J) (hj : j ∈ s) := hX j (Finset.mem_insert_of_mem hj)
    filter_upwards [hP.map_add (X i) (∑ j ∈ s, X j) (hX i (Finset.mem_insert_self _ _))
      (traceClass_sum s X hs),ih hs] with x ha hb
    rw [Finset.sum_insert hi,Finset.sum_insert hi,ha,hb]

theorem instrument_ae_corner_matrixUnits {Ω I O : Type} [MeasureSpace Ω] [DecidableEq I]
    {P : Ω → Matrix I I ℂ → Matrix O O ℂ} (hP : IsInstrument P)
    (s : Finset I) (X : Matrix I I ℂ) :
    ∀ᵐ x, P x (finiteFockCorner s X) = ∑ i ∈ s, ∑ j ∈ s, X i j • P x (Matrix.single i j 1) := by
  rw [finiteCorner_sum_matrixUnits]
  let M (i j : I) : Matrix I I ℂ := X i j • Matrix.single i j 1
  have hM (i j : I) := traceClass_scalar (X i j) (traceClass_single i j 1)
  have hSum (i : I) : ∀ᵐ x, P x (∑ j ∈ s, M i j) = ∑ j ∈ s, X i j • P x (Matrix.single i j 1) := by
    have hUnit : ∀ᵐ x, ∀ j ∈ s, P x (M i j) = X i j • P x (Matrix.single i j 1) :=
      s.eventually_all.mpr (fun j _ => hP.map_smul _ _ (traceClass_single i j 1))
    filter_upwards [instrument_ae_sum_of_traceClass hP s (M i) (fun j _ => hM i j),hUnit] with x hs h
    rw [hs]
    exact Finset.sum_congr rfl h
  filter_upwards [instrument_ae_sum_of_traceClass hP s (fun i => ∑ j ∈ s, M i j)
    (fun i _ => traceClass_sum s (M i) (fun j _ => hM i j)),s.eventually_all.mpr (fun i _ => hSum i)] with x hs h
  rw [hs]
  exact Finset.sum_congr rfl h

def logicalInputCorner {I H : Type} [DecidableEq I] (s : Finset I)
    (E : Matrix (I × H) (I × H) ℂ) : Matrix (I × H) (I × H) ℂ :=
  fun p q => if p.1 ∈ s ∧ q.1 ∈ s then E p q else 0

noncomputable def finiteWeightedChoiCompose {I B H : Type} (w : I → ℝ)
    (Z : Matrix (B × I) (B × I) ℂ) (E : Matrix (I × H) (I × H) ℂ) (s : Finset I) :
    Matrix (B × H) (B × H) ℂ := fun p q =>
  ∑ i ∈ s, ∑ j ∈ s, ((w i : ℂ) * (w j : ℂ))⁻¹ * E (i,p.2) (j,q.2) * Z (p.1,i) (q.1,j)

private theorem twoCornerSums {I : Type} (s : Finset I) (f : I → I → ℂ) :
    (∑ i : s, ∑ j : s, f i j) = ∑ i ∈ s, ∑ j ∈ s, f i j := by
  calc
    _ = ∑ i : s, ∑ j ∈ s, f i j :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_coe_sort s (f i))
    _ = _ := Finset.sum_coe_sort s (fun i => ∑ j ∈ s, f i j)

theorem finiteWeightedChoiCompose_push {I B O H : Type}
    (w : I → ℝ) (Z : Matrix (B × I) (B × I) ℂ) (hZ : IsTraceClass Z)
    (E : Matrix (I × H) (I × H) ℂ) (s : Finset I)
    (C : Matrix B B ℂ → Matrix O O ℂ) (hC : IsTraceClassChannel C) :
    tensorApply C (finiteWeightedChoiCompose w Z E s) =
      finiteWeightedChoiCompose w (tensorApply C Z) E s := by
  classical
  ext ⟨b,h⟩ ⟨c,g⟩
  let f : s → I := Subtype.val
  let F : s × B ↪ B × I :=
    ⟨fun a => (a.2,a.1.val),fun a b h => Prod.ext (Subtype.ext (congrArg Prod.snd h)) (congrArg Prod.fst h)⟩
  let J := Z.submatrix F F
  let X : Matrix s s ℂ := fun i j => E (i.val,h) (j.val,g)
  have he := recoverChoiCorner_channel_factor (fun i => w (f i)) J
    (traceClass_corner hZ F F F.injective F.injective) C hC X
  have hIn : recoverChoiCorner (fun i => w (f i)) J X =
      (fun u v => finiteWeightedChoiCompose w Z E s (u,h) (v,g) : Matrix B B ℂ) := by
    ext u v
    exact twoCornerSums s (fun i j => ((w i : ℂ) * (w j : ℂ))⁻¹ *
      E (i,h) (j,g) * Z (u,i) (v,j))
  have hOut := congrFun (congrFun he b) c
  rw [hIn] at hOut
  change C (fun u v => finiteWeightedChoiCompose w Z E s (u,h) (v,g)) b c = _
  rw [← hOut]
  exact twoCornerSums s (fun i j => ((w i : ℂ) * (w j : ℂ))⁻¹ *
    E (i,h) (j,g) * tensorApply C Z (b,i) (c,j))

theorem instrument_ae_compose_weighted_choi_on_corner {Ω I B O H : Type}
    [MeasureSpace Ω] [Countable H] [DecidableEq I]
    {P : Ω → Matrix I I ℂ → Matrix O O ℂ} (hP : IsInstrument P)
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (E : Matrix (I × H) (I × H) ℂ) (s : Finset I) :
    ∀ᵐ x, ∀ (Z : Matrix (B × I) (B × I) ℂ)
      (C : Matrix B B ℂ → Matrix O O ℂ), IsTraceClass Z → IsTraceClassChannel C →
      (∀ i j, (fun u v => tensorApply C Z (u,i) (v,j) : Matrix O O ℂ) =
        ((w i : ℂ) * (w j : ℂ)) • P x (Matrix.single i j 1)) →
      tensorApply (P x) (logicalInputCorner s E) =
        tensorApply C (finiteWeightedChoiCompose w Z E s) := by
  have hA : ∀ᵐ x, ∀ h g : H, P x (finiteFockCorner s (fun i j => E (i,h) (j,g))) =
      ∑ i ∈ s, ∑ j ∈ s, E (i,h) (j,g) • P x (Matrix.single i j 1) :=
    ae_all_iff.mpr fun h => ae_all_iff.mpr fun g =>
      instrument_ae_corner_matrixUnits hP s (fun i j => E (i,h) (j,g))
  filter_upwards [hA] with x hx
  intro Z C hZ hC hData
  rw [finiteWeightedChoiCompose_push w Z hZ E s C hC]
  ext ⟨b,h⟩ ⟨c,g⟩
  have he : (fun i j => logicalInputCorner s E (i,h) (j,g) : Matrix I I ℂ) =
      finiteFockCorner s (fun i j => E (i,h) (j,g)) := by
    ext i j
    exact (finiteFockCorner_apply s (fun i j => E (i,h) (j,g)) i j).symm
  change P x (fun i j => logicalInputCorner s E (i,h) (j,g)) b c = _
  rw [he]
  rw [hx]
  simp only [Matrix.sum_apply,finiteWeightedChoiCompose,Matrix.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he := congrFun (congrFun (hData i j) b) c
  change tensorApply C Z (b,i) (c,j) = _ at he
  rw [he,Matrix.smul_apply,smul_eq_mul]
  have hn : (w i : ℂ) * (w j : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (hw i).ne') (Complex.ofReal_ne_zero.mpr (hw j).ne')
  calc
    _ = E (i,h) (j,g) * ((((w i : ℂ) * (w j : ℂ))⁻¹ * ((w i : ℂ) * (w j : ℂ))) *
        P x (Matrix.single i j 1) b c) := by rw [inv_mul_cancel₀ hn,one_mul]
    _ = _ := by ring

end GaussRepeaterNoGo.BranchVerification

open MeasureTheory Filter
open scoped ENNReal
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass)

namespace GaussRepeaterNoGo.BranchVerification

theorem ae_geometric_output_trace {Ω I J : Type} [MeasureSpace Ω] [Countable J]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    (X : ℕ → Matrix I I ℂ)
    (hX : ∀ k, IsTraceClass (X k)) (hp : ∀ k, IsPosOp (X k))
    (htr : ∀ k, realTrace (X k) ≤ ((1/4 : ℝ)^k)^2) :
    ∀ᵐ x, ∀ᶠ k in atTop, realTrace (T x (X k)) < (1/4 : ℝ)^k := by
  let bad (k : ℕ) := {x : Ω | ENNReal.ofReal ((1/4 : ℝ)^k) ≤ ENNReal.ofReal (realTrace (T x (X k)))}
  have hk (k : ℕ) : volume (bad k) ≤ ENNReal.ofReal ((1/4 : ℝ)^k) := by
    let t := (1/4 : ℝ)^k
    have ht : 0 < t := by dsimp [t]; positivity
    have hm : Measurable (fun x => ENNReal.ofReal (realTrace (T x (X k)))) :=
      Measurable.ennreal_ofReal (Measurable.tsum fun j =>
        Complex.continuous_re.measurable.comp (hT.measurable _ (hX k) j j))
    have hInt : (∫⁻ x, ENNReal.ofReal (realTrace (T x (X k)))) = ENNReal.ofReal (realTrace (X k)) :=
      instrument_integrated_pos_trace hT (hX k) (hp k)
    have hMark := meas_ge_le_lintegral_div (μ := volume) hm.aemeasurable
      (ε := ENNReal.ofReal t) (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top
    change volume (bad k) ≤ _ at hMark
    rw [hInt] at hMark
    apply hMark.trans
    rw [ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top]
    rw [← ENNReal.ofReal_mul ht.le,← pow_two]
    exact ENNReal.ofReal_le_ofReal (htr k)
  have hs : Summable (fun k : ℕ => (1/4 : ℝ)^k) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hts : (∑' k, volume (bad k)) ≠ ∞ := by
    apply ne_of_lt
    refine (ENNReal.tsum_le_tsum hk).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_eventually_notMem hts] with x hx
  refine hx.mono fun k hk => ?_
  apply lt_of_not_ge
  intro h
  exact hk (ENNReal.ofReal_le_ofReal h)

end GaussRepeaterNoGo.BranchVerification

open Matrix Filter MeasureTheory
open scoped Topology
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity tensorApply)

namespace GaussRepeaterNoGo.BranchVerification

private theorem logicalInputCorner_as_corner {I H : Type} [DecidableEq I] [Fintype H]
    [DecidableEq H] (s : Finset I) (X : Matrix (I × H) (I × H) ℂ) :
    logicalInputCorner s X = finiteFockCorner (s ×ˢ Finset.univ) X := by
  ext i j
  simp [logicalInputCorner,finiteFockCorner_apply,Finset.mem_product]

private theorem exists_many_input_modes {I H : Type} [DecidableEq I] [Fintype H] [DecidableEq H]
    {X : Matrix (I × H) (I × H) ℂ} (hX : IsDensity X) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset I, 1 - ε < ∑ i ∈ s ×ˢ Finset.univ, (X i i).re := by
  have ht : HasSum (fun i => (X i i).re) 1 := by
    rw [← hX.2.2.2]
    exact (sum_reDiag hX.1).hasSum
  obtain ⟨t,ht⟩ := ((tendsto_order.1 ht).1 (1-ε) (by linarith)).exists
  have hSub : t ⊆ t.image Prod.fst ×ˢ (Finset.univ : Finset H) := by
    intro a ha
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst ha,Finset.mem_univ _⟩
  exact ⟨t.image Prod.fst,ht.trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun i _ _ => posOp_diag_nonneg hX.2.1 i))⟩

private theorem instrument_ae_sub_of_traceClass {Ω I J : Type} [MeasureSpace Ω]
    {P : Ω → Matrix I I ℂ → Matrix J J ℂ} (hP : IsInstrument P)
    {X Y : Matrix I I ℂ} (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    ∀ᵐ x, P x (X-Y) = P x X-P x Y := by
  have hn : IsTraceClass (-Y) := by simpa using traceClass_scalar (-1) hY
  filter_upwards [hP.map_add X (-Y) hX hn,hP.map_smul (-1) Y hY] with x h₁ h₂
  simpa [sub_eq_add_neg,show P x (-Y) = -P x Y by simpa using h₂] using h₁

/-- A single increasing sequence of finite photon-label sets gives both convergence
of a fixed encoded state and summable bounds on the intervening bands. -/
theorem logical_choi_cutoff_limits {Ω I J H : Type} [MeasureSpace Ω] [Countable J]
    [DecidableEq I] [Fintype H] [DecidableEq H]
    {P : Ω → Matrix I I ℂ → Matrix J J ℂ} (hP : IsInstrument P)
    {X : Matrix (I × H) (I × H) ℂ} (hX : IsDensity X) :
    ∃ s : ℕ → Finset I, Monotone s ∧
      (∀ᵐ x, ∀ i j, Tendsto (fun k => tensorApply (P x) (logicalInputCorner (s k) X) i j)
        atTop (𝓝 (tensorApply (P x) X i j))) ∧
      (∀ᵐ x, ∀ᶠ k in atTop,
        realTrace (tensorApply (P x) (logicalInputCorner (s (k+1) \ s k) X)) < (1/4 : ℝ)^k) := by
  classical
  let e (k : ℕ) := ((1/4 : ℝ)^k)^2
  let d (k : ℕ) := e k / (2 * (3 + 2 * (e k/4)⁻¹))
  have he (k : ℕ) : 0 < e k := by dsimp [e]; positivity
  have hd (k : ℕ) : 0 < d k := by dsimp [d]; positivity
  have hd' (k : ℕ) : d k ≤ e k := by
    apply div_le_self (he k).le
    have hn : 0 ≤ (e k/4)⁻¹ := by positivity
    nlinarith
  choose t ht using fun k => exists_many_input_modes hX (d k) (hd k)
  let s (k : ℕ) := (Finset.range (k+1)).biUnion t
  have hs : Monotone s := fun a b h => Finset.biUnion_subset_biUnion_of_subset_left t
    (Finset.range_mono (Nat.succ_le_succ h))
  have hLarge (k : ℕ) : 1 - d k < ∑ i ∈ s k ×ˢ Finset.univ, (X i i).re := by
    apply (ht k).trans_le
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => posOp_diag_nonneg hX.2.1 i)
    exact Finset.product_subset_product
      (Finset.subset_biUnion_of_mem t (Finset.mem_range.mpr (Nat.lt_succ_self k))) (fun _ h => h)
  let V (k : ℕ) := logicalInputCorner (s k) X
  let B (k : ℕ) := logicalInputCorner (s (k+1) \ s k) X
  have hV (k : ℕ) : IsTraceClass (V k) := by
    rw [show V k = _ from logicalInputCorner_as_corner _ _]
    exact traceClass_finiteFockCorner _ hX.1
  have hB (k : ℕ) : IsTraceClass (B k) := by
    rw [show B k = _ from logicalInputCorner_as_corner _ _]
    exact traceClass_finiteFockCorner _ hX.1
  have hpB (k : ℕ) : IsPosOp (B k) := by
    rw [show B k = _ from logicalInputCorner_as_corner _ _]
    exact positive_finiteFockCorner _ hX.2.1
  have htrB (k : ℕ) : realTrace (B k) ≤ e k := by
    have hDisj : Disjoint ((s (k+1) \ s k) ×ˢ (Finset.univ : Finset H))
        (s k ×ˢ (Finset.univ : Finset H)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact (Finset.mem_sdiff.mp (Finset.mem_product.mp hx).1).2 (Finset.mem_product.mp hy).1
    have hLe := (sum_reDiag hX.1).sum_le_tsum
      (((s (k+1) \ s k) ×ˢ (Finset.univ : Finset H)) ∪ (s k ×ˢ Finset.univ))
      (fun i _ => posOp_diag_nonneg hX.2.1 i)
    rw [Finset.sum_union hDisj,hX.2.2.2] at hLe
    have hl := hLarge k
    rw [show B k = _ from logicalInputCorner_as_corner _ _,realTrace_finiteFockCorner]
    linarith [hd' k]
  let Q (x : Ω) := tensorApply (P x) (A := H)
  have hQ : IsInstrument Q := instrument_finite_amplification hP
  refine ⟨s,hs,?_,ae_geometric_output_trace hQ B hB hpB htrB⟩
  have hErr (k : ℕ) := density_small_tail_positive_error hX (e k) (he k)
    (s k ×ˢ Finset.univ) (hLarge k)
  choose D F hD hF hpD hpF hEq hSmall using hErr
  have hsum (k : ℕ) : IsTraceClass (D k - F k) := by
    rw [sub_eq_add_neg]
    exact traceClass_add (hD k) (by simpa using traceClass_scalar (-1) (hF k))
  have hDiff : ∀ᵐ x, ∀ k, Q x X - Q x (V k) = Q x (D k) - Q x (F k) := by
    apply ae_all_iff.mpr
    intro k
    filter_upwards [hQ.map_add (V k) (D k - F k) (hV k) (hsum k),
      instrument_ae_sub_of_traceClass hQ (hD k) (hF k)] with x ha hb
    have h' : X = V k + (D k - F k) := (hEq k).trans (by rw [show V k = _ from logicalInputCorner_as_corner _ _])
    rw [h',ha,hb,add_sub_cancel_left]
  have hPosTrace : ∀ᵐ x, ∀ k, IsTraceClass (Q x (D k)) ∧ IsPosOp (Q x (D k)) ∧
      IsTraceClass (Q x (F k)) ∧ IsPosOp (Q x (F k)) := by
    apply ae_all_iff.mpr
    intro k
    filter_upwards [hQ.traceClass _ (hD k),ae_instrument_positive hQ (hD k) (hpD k),
      hQ.traceClass _ (hF k),ae_instrument_positive hQ (hF k) (hpF k)] with x h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  have hDp (k : ℕ) : realTrace (D k) ≤ e k :=
    (le_add_of_nonneg_right (realTrace_nonneg (hpF k))).trans (hSmall k).le
  have hFp (k : ℕ) : realTrace (F k) ≤ e k :=
    (le_add_of_nonneg_left (realTrace_nonneg (hpD k))).trans (hSmall k).le
  filter_upwards [hDiff,hPosTrace,ae_geometric_output_trace hQ D hD hpD hDp,
    ae_geometric_output_trace hQ F hF hpF hFp] with x hDiff hPos hDa hFa
  intro i j
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun k : ℕ => 2 * (1/4 : ℝ)^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/4 : ℝ)) (by norm_num)).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_ hlim
  filter_upwards [hDa,hFa] with k hd hf
  have heq := congrFun (congrFun (hDiff k) i) j
  change Q x X i j - Q x (V k) i j = Q x (D k) i j - Q x (F k) i j at heq
  change ‖Q x (V k) i j - Q x X i j‖ ≤ _
  rw [norm_sub_rev,heq]
  obtain ⟨hDc,hDp,hFc,hFp⟩ := hPos k
  have hD' := (entry_norm_le_realTrace hDc hDp i j).trans hd.le
  have hF' := (entry_norm_le_realTrace hFc hFp i j).trans hf.le
  exact (norm_sub_le _ _).trans (by linarith)

end GaussRepeaterNoGo.BranchVerification

open Matrix Filter MeasureTheory
open scoped Topology
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsTraceClassChannel tensorApply)

namespace GaussRepeaterNoGo.BranchVerification

private theorem contractPurifications_sdiff {I H J B K : Type} [DecidableEq I]
    (u : Hilbert ((I × H) × J)) (v : Hilbert ((B × I) × K)) (w : I → ℝ)
    {s t : Finset I} (hst : s ⊆ t) :
    contractPurifications u v w t - contractPurifications u v w s =
      contractPurifications u v w (t \ s) := by
  unfold contractPurifications
  rw [← Finset.sum_sdiff hst,add_sub_cancel_right]

private theorem linear_geometric_limit {F : Type} [NormedAddCommGroup F] [CompleteSpace F]
    (u : ℕ → F) (hu : ∀ᶠ k in atTop, ‖u (k+1) - u k‖ ≤ (1/2 : ℝ)^k) :
    ∃ v : F, Tendsto u atTop (𝓝 v) := by
  have hSum : Summable (fun k : ℕ => (1/2 : ℝ)^k) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs : Summable (fun k => dist (u k) (u (k+1))) := by
    refine hSum.of_norm_bounded_eventually ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hu] with k hk
    rwa [Real.norm_eq_abs,abs_of_nonneg dist_nonneg,dist_comm,dist_eq_norm]
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hs)

/-- A weighted physical Choi preimage induces an exact logical Choi preimage whenever
the same finite cutoffs converge on the instrument and the output traces of their bands
decay geometrically. The limit is taken on purifying vectors in Hilbert norm. -/
theorem exact_logical_choi_from_weighted_preimage {Ω I B O H : Type}
    [MeasureSpace Ω] [Countable I] [Countable B] [Countable O] [Countable H] [DecidableEq I]
    {P : Ω → Matrix I I ℂ → Matrix O O ℂ} (hP : IsInstrument P)
    (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (E : Matrix (I × H) (I × H) ℂ) (hE : IsTraceClass E) (hEp : IsPosOp E)
    (s : ℕ → Finset I) (hs : Monotone s)
    (hLim : ∀ᵐ x, ∀ i j, Tendsto (fun k => tensorApply (P x) (logicalInputCorner (s k) E) i j)
      atTop (𝓝 (tensorApply (P x) E i j)))
    (hBand : ∀ᵐ x, ∀ᶠ k in atTop,
      realTrace (tensorApply (P x) (logicalInputCorner (s (k+1) \ s k) E)) < (1/4 : ℝ)^k) :
    ∀ᵐ x, ∀ (Z : Matrix (B × I) (B × I) ℂ)
      (C : Matrix B B ℂ → Matrix O O ℂ), IsTraceClass Z → IsPosOp Z → IsTraceClassChannel C →
      (∀ i j, (fun u v => tensorApply C Z (u,i) (v,j) : Matrix O O ℂ) =
        ((w i : ℂ) * (w j : ℂ)) • P x (Matrix.single i j 1)) →
      ∃ J : Matrix (B × H) (B × H) ℂ, IsTraceClass J ∧ IsPosOp J ∧
        tensorApply C J = tensorApply (P x) E := by
  classical
  have hS := ae_all_iff.mpr (fun k : ℕ => instrument_ae_compose_weighted_choi_on_corner (B := B) hP w hw E (s k))
  have hD := ae_all_iff.mpr (fun k : ℕ =>
    instrument_ae_compose_weighted_choi_on_corner (B := B) hP w hw E (s (k+1) \ s k))
  obtain ⟨u,hu⟩ := exists_purifying_vector hE hEp
  filter_upwards [hS,hD,hLim,hBand] with x hS hD hLim hBand
  intro Z C hZ hZp hC hData
  obtain ⟨v,hv⟩ := exists_purifying_vector hZ hZp
  let e := Equiv.prodCongr (Equiv.refl (B × H)) Nat.pairEquiv.symm
  let f (t : Finset I) := contractPurifications u v w t
  have hPurify (t : Finset I) : purifiedKernel (f t) = finiteWeightedChoiCompose w Z E t := by
    ext ⟨b,h⟩ ⟨c,g⟩
    change purifiedKernel (contractPurifications u v w t) (b,h) (c,g) = _
    rw [contractPurifications_kernel,hu,hv]
    rfl
  have hStep : ∀ᶠ k in atTop, ‖f (s (k+1)) - f (s k)‖ ≤ (1/2 : ℝ)^k := by
    filter_upwards [hBand] with k hk
    let t := s (k+1) \ s k
    have ht := (purifiedKernel_properties (f t))
    have hp := channel_amplification_preserves_positive_trace hC ht.1 ht.2.1
    have hEq : tensorApply C (purifiedKernel (f t)) = tensorApply (P x) (logicalInputCorner t E) := by
      rw [hPurify,← hD k Z C hZ hC hData]
    rw [hEq,ht.2.2] at hp
    rw [contractPurifications_sdiff u v w (hs (Nat.le_succ k))]
    have hh : ‖f t‖^2 < ((1/2 : ℝ)^k)^2 := by
      calc
        _ = realTrace (tensorApply (P x) (logicalInputCorner t E)) := hp.2.2.symm
        _ < (1/4 : ℝ)^k := hk
        _ = _ := by rw [pow_two,← mul_pow]; norm_num
    exact le_of_lt ((sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hh)
  obtain ⟨c,hc⟩ := linear_geometric_limit (fun k => f (s k)) hStep
  let J := purifiedKernel c
  have hJ := purifiedKernel_properties c
  refine ⟨J,hJ.1,hJ.2.1,?_⟩
  ext i j
  have hC' := traceClassChannel_tensor_countable (A := H) hC
  let g := relabelHilbert e
  have hG (v : Hilbert ((B × H) × (ℕ × ℕ))) : purifiedKernel (g v) = purifiedKernel v :=
    purifiedKernel_relabel Nat.pairEquiv.symm v
  have hr : Tendsto (fun k => g (f (s k))) atTop (𝓝 (g c)) :=
    g.continuous.tendsto c |>.comp hc
  have ht := purifiedKernel_channel_tendsto hC' hr i j
  change Tendsto (fun k => tensorApply C (purifiedKernel (g (f (s k)))) i j) atTop
    (𝓝 (tensorApply C (purifiedKernel (g c)) i j)) at ht
  rw [hG c] at ht
  have ht' : Tendsto (fun k => tensorApply C (purifiedKernel (f (s k))) i j) atTop
      (𝓝 (tensorApply C J i j)) :=
    ht.congr (fun k => congrFun (congrFun (congrArg (tensorApply C (A := H)) (hG (f (s k)))) i) j)
  apply tendsto_nhds_unique ht'
  exact (hLim i j).congr (fun k => by
    have hh : tensorApply C (purifiedKernel (f (s k))) = tensorApply (P x) (logicalInputCorner (s k) E) := by
      rw [hPurify,← hS k Z C hZ hC hData]
    exact congrFun (congrFun hh i) j |>.symm)

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33
  (IsTraceClass IsTraceClassChannel IsDensity State tensorApply)

namespace GaussRepeaterNoGo.BranchVerification

theorem finite_matrix_traceClass {I : Type} [Fintype I] (X : Matrix I I ℂ) :
    IsTraceClass X := by
  classical
  rw [show X = ∑ i, ∑ j, Matrix.single i j (X i j) from by
    ext a b
    simp only [Matrix.sum_apply,Matrix.single_apply]
    have he (i : I) :
        (∑ j, if i = a ∧ j = b then X i j else 0) = if i = a then X i b else 0 := by
      by_cases hi : i = a <;> simp [hi,Finset.sum_ite_eq']
    simp_rw [he]
    simp [apply_ite,Finset.sum_ite_eq']]
  exact traceClass_sum _ _ (fun i _ => traceClass_sum _ _ (fun j _ => traceClass_single i j _))

private def bellEntries (d : ℕ) (p : Fin d × Fin d) : ℂ := if p.1 = p.2 then 1 else 0

noncomputable def bellMatrix (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (((d : ℝ)⁻¹ : ℝ) : ℂ) • vecMulVec (bellEntries d) (star (bellEntries d))

theorem bellMatrix_slice (d : ℕ) (i j : Fin d) :
    (show Matrix (Fin d) (Fin d) ℂ from fun u v => bellMatrix d (u,i) (v,j)) =
      (((d : ℝ)⁻¹ : ℝ) : ℂ) • Matrix.single i j 1 := by
  ext u v
  change bellMatrix d (u,i) (v,j) = (((d : ℝ)⁻¹ : ℝ) : ℂ) * Matrix.single i j 1 u v
  by_cases hu : u = i <;> by_cases hv : v = j <;>
    simp [bellMatrix,bellEntries,Matrix.smul_apply,Matrix.vecMulVec_apply,Matrix.single_apply,hu,hv] <;>
      first | (intro h; exact (hu h.symm).elim) | (intro h; exact (hv h.symm).elim)

theorem bellMatrix_density (d : ℕ) (hd : 0 < d) : IsDensity (bellMatrix d) := by
  have hPSD : (bellMatrix d).PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star (bellEntries d)).smul
      (RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg _)))
  refine ⟨finite_matrix_traceClass _,posSemidef_finite_quad hPSD,sum_reDiag (finite_matrix_traceClass _),?_⟩
  have hdiag (i j : Fin d) : (bellMatrix d (i,j) (i,j)).re = if i = j then (d : ℝ)⁻¹ else 0 := by
    by_cases h : i = j <;>
      simp [bellMatrix,bellEntries,Matrix.smul_apply,Matrix.vecMulVec_apply,h]
  rw [tsum_fintype,Fintype.sum_prod_type]
  simp_rw [hdiag]
  simp [Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul, ne_of_gt (Nat.cast_pos.mpr hd : (0:ℝ) < d)]

/-- The unnormalized finite-input Choi kernel of a channel is positive
trace class. This includes an infinite output basis. -/
theorem traceClassChannel_choi {d : ℕ} (hd : 0 < d) {B : Type}
    {T : Matrix (Fin d) (Fin d) ℂ → Matrix B B ℂ} (hT : IsTraceClassChannel T) :
    IsTraceClass (fun p q : Fin d × B => T (Matrix.single p.1 q.1 1) p.2 q.2) ∧
    IsPosOp (fun p q : Fin d × B => T (Matrix.single p.1 q.1 1) p.2 q.2) := by
  let ρ : State (Fin d × Fin d) := ⟨bellMatrix d,bellMatrix_density d hd⟩
  let e : Fin d × B ≃ B × Fin d := Equiv.prodComm _ _
  let M := (tensorApply T ρ.coefficients).submatrix e e
  have ht := hT.2.2.2 d ρ
  have hm : IsTraceClass M := traceClass_corner ht.1 _ _ e.injective e.injective
  have hp : IsPosOp M := posSemidef_finite_quad ((finite_quad_posSemidef ht.2.1).submatrix e)
  have he : ((d : ℝ) : ℂ) • M = (fun p q : Fin d × B => T (Matrix.single p.1 q.1 1) p.2 q.2) := by
    ext ⟨i,b⟩ ⟨j,c⟩
    change ((d : ℝ) : ℂ) * T (fun u v => bellMatrix d (u,i) (v,j)) b c = _
    have hmap := hT.2.2.1 (((d : ℝ)⁻¹ : ℝ) : ℂ) (Matrix.single i j 1) (traceClass_single i j 1)
    have hentry := congrFun (congrFun ((congrArg T (bellMatrix_slice d i j)).trans hmap) b) c
    rw [hentry]
    change ((d : ℝ) : ℂ) * ((((d : ℝ)⁻¹ : ℝ) : ℂ) * T (Matrix.single i j 1) b c) = _
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), Complex.ofReal_one, one_mul]
  exact he ▸ ⟨traceClass_scalar _ hm, posOp_real_smul _ (Nat.cast_nonneg _) hp⟩

/-- A diagonal matrix unit is a density. -/
theorem single_one_density {I : Type} [Fintype I] [DecidableEq I] (i : I) :
    IsDensity (Matrix.single i i (1 : ℂ)) := by
  have he : Matrix.single i i (1 : ℂ) = diagonal (fun j => if j = i then 1 else 0) := by
    ext a b
    by_cases ha : a = i <;> by_cases hb : b = i <;>
      simp_all [Matrix.single_apply,Matrix.diagonal_apply,eq_comm]
  refine ⟨traceClass_single _ _ _, ?_, sum_reDiag (traceClass_single _ _ _), ?_⟩
  · rw [he]
    exact posSemidef_finite_quad (PosSemidef.diagonal (fun j => by split <;> simp))
  · rw [he,tsum_fintype]
    simp [apply_ite,Finset.sum_ite_eq']

theorem traceClassChannel_diag_unit_le_one {I B : Type} [Fintype I] [DecidableEq I]
    (T : Matrix I I ℂ → Matrix B B ℂ) (hT : IsTraceClassChannel T) (i : I) (b : B) :
    (T (Matrix.single i i 1) b b).re ≤ 1 := by
  have h := traceClassChannel_map_density hT (single_one_density i)
  rw [← h.2.2.2]
  exact h.2.2.1.le_tsum b (fun j _ => posOp_diag_nonneg h.2.1 j)

end GaussRepeaterNoGo.BranchVerification

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace GaussRepeaterNoGo.BranchVerification

/-- The trace profile of a density under an instrument is a normalized
Lebesgue-integrable probability density. -/
theorem instrument_trace_probability {Ω I J : Type} [MeasureSpace Ω] [Countable J]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    {X : Matrix I I ℂ} (hX : IsDensity X) :
    Integrable (fun x => realTrace (T x X)) ∧ (∫ x, realTrace (T x X)) = 1 := by
  let p (x : Ω) := realTrace (T x X)
  have hmeas : Measurable p := Measurable.tsum
    (fun i => Complex.continuous_re.measurable.comp (hT.measurable X hX.1 i i))
  have hn : (∫⁻ x, ENNReal.ofReal (p x)) = 1 := hT.normalized X hX
  have hp : 0 ≤ᵐ[volume] p := (ae_instrument_positive hT hX.1 hX.2.1).mono fun _ hx => realTrace_nonneg hx
  have hi : Integrable p := by
    refine ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).mpr ?_⟩
    rw [hn]
    exact ENNReal.one_lt_top
  refine ⟨hi,?_⟩
  exact ENNReal.ofReal_eq_one.mp ((ofReal_integral_eq_lintegral_ofReal hi hp).trans hn)

/-- The maximally mixed input used to measure the probability of a
postselected code branch. -/
noncomputable def logicalMixed (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  (((d : ℝ)⁻¹ : ℝ) : ℂ) • 1

theorem logicalMixed_density {d : ℕ} (hd : 0 < d) : IsDensity (logicalMixed d) := by
  have htc : QAlgorithms.Papers.Independent.Dependency50.P33.IsTraceClass (logicalMixed d) :=
    finite_matrix_traceClass _
  have hn : 0 ≤ ((d : ℝ)⁻¹ : ℝ) := inv_nonneg.mpr (Nat.cast_nonneg _)
  refine ⟨htc,posOp_real_smul _ hn (posSemidef_finite_quad PosSemidef.one),
    sum_reDiag htc,?_⟩
  change realTrace (logicalMixed d) = 1
  rw [logicalMixed,realTrace_real_smul]
  simp [realTrace,tsum_fintype,Finset.sum_const,nsmul_eq_mul,ne_of_gt (Nat.cast_pos.mpr hd : (0:ℝ) < d)]

theorem instrument_logical_probability {Ω J K : Type} [MeasureSpace Ω] [Countable K] {d : ℕ} (hd : 0 < d)
    (E : Matrix (Fin d) (Fin d) ℂ → Matrix J J ℂ) (hE : IsTraceClassChannel E)
    {T : Ω → Matrix J J ℂ → Matrix K K ℂ} (hT : IsInstrument T) :
    Integrable (fun x => realTrace (T x (E (logicalMixed d)))) ∧
      (∫ x, realTrace (T x (E (logicalMixed d)))) = 1 :=
  instrument_trace_probability hT (traceClassChannel_map_density hE (logicalMixed_density hd))

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33
  (IsTraceClass IsTraceClassChannel productCoeff)

namespace GaussRepeaterNoGo.BranchVerification

/-- In an eigenbasis of the finite input marginal, a positive Choi kernel is a
diagonal filter followed by a channel. Zero-weight input directions are
completed by a replacement state. -/
theorem diagonal_choi_filter {I B : Type} [Fintype I] [DecidableEq I] [Nonempty B]
    (J : Matrix (I × B) (I × B) ℂ) (hJ : IsTraceClass J) (hp : J.PosSemidef)
    (w : I → ℝ) (hMarginal : ∀ i j, ∑' b : B, J (i,b) (j,b) =
      if i = j then (w i : ℂ) * (w i : ℂ) else 0) :
    ∃ E : Matrix I I ℂ → Matrix B B ℂ, IsTraceClassChannel E ∧
      ∀ X, recoverChoiCorner (fun _ => 1) J X =
        E (fun i j => (w i : ℂ) * (w j : ℂ) * X i j) := by
  classical
  let b₀ : B := Classical.choice ‹Nonempty B›
  let N : Matrix I I ℂ := diagonal (fun i => if w i = 0 then 1 else 0)
  let Q : Matrix B B ℂ := Matrix.single b₀ b₀ 1
  let F := productCoeff N Q
  let v (i : I) : ℝ := if w i = 0 then 1 else w i
  have hv (i : I) : v i ≠ 0 := by by_cases hi : w i = 0 <;> simp [v,hi]
  have hN : IsTraceClass N := by
    have he : N = ∑ i, Matrix.single i i (if w i = 0 then 1 else 0) := by
      ext i j
      by_cases hij : i = j <;>
        simp [N, Matrix.sum_apply, Matrix.single_apply, Matrix.diagonal_apply, hij, Finset.sum_ite_eq',
          show ∀ k, (k = i ∧ k = j) ↔ k = i ∧ i = j from fun k => by aesop]
    rw [he]
    exact traceClass_sum _ _ (fun i _ => traceClass_single _ _ _)
  have hF : IsTraceClass F := traceClass_tensor hN (traceClass_single _ _ _)
  have hFp : F.PosSemidef := by
    have he : F = diagonal (fun p : I × B => if w p.1 = 0 ∧ p.2 = b₀ then 1 else 0) := by
      ext ⟨i,b⟩ ⟨j,c⟩
      by_cases hi : i = j <;> by_cases hb : b = c <;> by_cases h₀ : b = b₀ <;> by_cases hw : w i = 0 <;>
        simp_all [F,N,Q,productCoeff,Matrix.single_apply,Prod.ext_iff,eq_comm]
    rw [he]
    exact PosSemidef.diagonal fun p => by split <;> simp
  have hJrow (i : I) (hi : w i = 0) (b : B) : J (i,b) (i,b) = 0 := by
    let M := J.submatrix (fun v : B => (i,v)) (fun v : B => (i,v))
    have hM := traceClass_corner hJ (fun v : B => (i,v)) (fun v : B => (i,v))
      (fun _ _ h => congrArg Prod.snd h) (fun _ _ h => congrArg Prod.snd h)
    have hpM : IsPosOp M := posSemidef_finite_quad (hp.submatrix _)
    have hs := diagonal_summable hM
    have hz : realTrace M = 0 := by
      have h := congrArg Complex.reCLM (hMarginal i i)
      rw [if_pos rfl,hi] at h
      have he := Complex.reCLM.map_tsum hs
      change Complex.reCLM (∑' j : B, J (i,j) (i,j)) = _ at h
      change (∑' j : B, Complex.reCLM (M j j)) = 0
      rw [← he]
      simpa [M] using h
    have hm := zero_of_positive_trace_zero hM hpM hz
    exact congrFun (congrFun hm b) b
  have hJvanish (i j : I) (b c : B) (h : w i = 0 ∨ w j = 0) : J (i,b) (j,c) = 0 := by
    have hb := entry_sq_le_diag (posSemidef_finite_quad hp) (i,b) (j,c)
    rcases h with h | h
    · rw [hJrow i h b] at hb
      simp only [Complex.zero_re, zero_mul] at hb
      exact norm_eq_zero.mp (by nlinarith)
    · rw [hJrow j h c] at hb
      simp only [Complex.zero_re, mul_zero] at hb
      exact norm_eq_zero.mp (by nlinarith)
  have hNorm (i j : I) : ∑' b : B, (J+F) (i,b) (j,b) =
      if i = j then (v i : ℂ) * (v i : ℂ) else 0 := by
    have hs (M : Matrix (I × B) (I × B) ℂ) (hM : IsTraceClass M) :
        Summable (fun b : B => M (i,b) (j,b)) :=
      diagonal_summable (traceClass_corner hM (fun b : B => (i,b)) (fun b : B => (j,b))
        (fun _ _ h => congrArg Prod.snd h) (fun _ _ h => congrArg Prod.snd h))
    simp only [Matrix.add_apply]
    rw [(hs J hJ).tsum_add (hs F hF), hMarginal]
    have he : (∑' b : B, F (i,b) (j,b)) = N i j := by
      rw [tsum_eq_single b₀]
      · simp [F,productCoeff,Q,Matrix.single_apply]
      · intro b hb
        simp [F,productCoeff,Q,Matrix.single_apply,Ne.symm hb,hb]
    rw [he]
    by_cases hij : i = j
    · subst j
      by_cases hi : w i = 0 <;> simp [N,v,hi]
    · simp [N,v,hij]
  let E := recoverChoiCorner v (J+F)
  refine ⟨E,recoverChoiCorner_channel _ hv _ (traceClass_add hJ hF) (hp.add hFp) hNorm,?_⟩
  intro X
  ext b c
  simp only [E,recoverChoiCorner,Complex.ofReal_one,mul_one,inv_one,one_mul,Matrix.add_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : w i = 0
  · simp [hi,hJvanish i j b c (Or.inl hi)]
  by_cases hj : w j = 0
  · simp [hj,hJvanish i j b c (Or.inr hj)]
  have hf : F (i,b) (j,c) = 0 := by
    by_cases h : i = j
    · subst j
      simp [F,N,productCoeff,hi]
    · simp [F,N,productCoeff,h]
  have hv₀ : (w i : ℂ) * (w j : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hi) (Complex.ofReal_ne_zero.mpr hj)
  simp only [v,if_neg hi,if_neg hj,hf,add_zero,← mul_assoc,inv_mul_cancel₀ hv₀,one_mul]

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ComplexOrder

namespace GaussRepeaterNoGo.BranchVerification

private noncomputable def krausAction {d : ℕ} {K : Type} [Fintype K]
    (A : K → Matrix (Fin d) (Fin d) ℂ) (M : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ k, A k * M * (A k)ᴴ

private theorem krausAction_on_matrix_units {d : ℕ} {K : Type} [Fintype K]
    (A : K → Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    krausAction A (Matrix.single i j 1) i j = ∑ k, A k i i * star (A k j j) := by
  simp only [krausAction, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  have hs (c : Fin d) : ((A k * Matrix.single i j 1 : Matrix (Fin d) (Fin d) ℂ)) i c = if c = j then A k i i else 0 := by
    by_cases hc : c = j
    · subst c
      simp [Matrix.mul_single_apply_same]
    · rw [Matrix.mul_single_apply_of_ne (1 : ℂ) i j i c hc (A k), if_neg hc]
  rw [Matrix.mul_apply]
  simp only [hs, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.conjTranspose_apply]

/-- The entanglement-fidelity numerator for a Kraus map is the sum of squared Kraus traces. -/
theorem kraus_entanglement_fidelity_numerator {d : ℕ} {K : Type} [Fintype K]
    (A : K → Matrix (Fin d) (Fin d) ℂ) :
    (∑ i, ∑ j, (krausAction A (Matrix.single i j 1) i j).re) =
      ∑ k, Complex.normSq (Matrix.trace (A k)) := by
  simp_rw [krausAction_on_matrix_units, Complex.re_sum]
  have hex (i : Fin d) : (∑ j, ∑ k, (A k i i * star (A k j j)).re) =
      ∑ k, ∑ j, (A k i i * star (A k j j)).re := Finset.sum_comm
  simp_rw [hex]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  let t (i : Fin d) := A k i i
  change (∑ i, ∑ j, (t i * star (t j)).re) = Complex.normSq (∑ i, t i)
  calc
    _ = (∑ i, ∑ j, t i * star (t j)).re := by simp [Complex.re_sum]
    _ = ((∑ i, t i) * star (∑ j, t j)).re := by
      congr 1
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, star_sum]
    _ = _ := by rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- Each diagonal response vector of a trace-preserving Kraus family has norm at most one. -/
theorem diagonal_kraus_response_norm {d : ℕ} {K : Type} [Fintype K]
    (A : K → Matrix (Fin d) (Fin d) ℂ) (hA : ∑ k, (A k)ᴴ * A k = 1) (i : Fin d) :
    ‖(WithLp.toLp 2 (fun k => A k i i) : EuclideanSpace ℂ K)‖ ≤ 1 := by
  have h1 : ∑ k, ∑ j, Complex.normSq (A k j i) = 1 := by
    have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => (M i i).re) hA
    have ht (z : ℂ) : (star z * z).re = Complex.normSq z := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, ht, Matrix.one_apply_eq, Complex.one_re] using h
  have h2 : ∑ k, Complex.normSq (A k i i) ≤ 1 := by
    rw [← h1]
    apply Finset.sum_le_sum
    intro k _
    exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (A k j i)) (Finset.mem_univ i)
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa only [EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp, Complex.sq_norm, one_pow] using h2

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ComplexOrder MatrixOrder

namespace GaussRepeaterNoGo.BranchVerification

/-- A positive weighted Choi operator on finite bases gives Kraus operators after removing its input weights. -/
theorem recoverChoiCorner_kraus {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (w : A → ℝ) (J : Matrix (A × B) (A × B) ℂ) (hJ : J.PosSemidef) :
    ∃ D : (A × B) → Matrix B A ℂ, ∀ X : Matrix A A ℂ,
      recoverChoiCorner w J X = ∑ k, D k * X * (D k)ᴴ := by
  classical
  obtain ⟨W,hW⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hJ.nonneg
  have hW' : J = Wᴴ * W := hW
  let D (k : A × B) : Matrix B A ℂ := fun i u => (w u : ℂ)⁻¹ * star (W k (u,i))
  refine ⟨D,?_⟩
  intro X
  ext i j
  have hD (k : A × B) (v : A) : (D k)ᴴ v j = (w v : ℂ)⁻¹ * W k (v,j) := by
    rw [Matrix.conjTranspose_apply]
    change star ((w v : ℂ)⁻¹ * star (W k (v,j))) = _
    simp [star_mul, Complex.star_def, mul_comm]
  have hJE (u v : A) : J (u,i) (v,j) = ∑ k, star (W k (u,i)) * W k (v,j) := by
    rw [hW', Matrix.mul_apply]
    rfl
  simp only [recoverChoiCorner, hJE, Matrix.sum_apply, Matrix.mul_apply, hD,
    Finset.mul_sum, Finset.sum_mul]
  have hex (u : A) : (∑ v : A, ∑ k : A × B,
      ((w u : ℂ) * (w v : ℂ))⁻¹ * X u v * (star (W k (u,i)) * W k (v,j))) =
      ∑ k : A × B, ∑ v : A, ((w u : ℂ) * (w v : ℂ))⁻¹ * X u v * (star (W k (u,i)) * W k (v,j)) := Finset.sum_comm
  simp_rw [hex]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [_root_.mul_inv_rev]
  dsimp [D]
  ring

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ComplexOrder

namespace GaussRepeaterNoGo.BranchVerification

/-- Entanglement fidelity of a finite logical completely positive map does
not depend on the basis used to diagonalize its encoder filter. -/
theorem entFidelity_choi_unitary_basis {d : ℕ}
    (J : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (hJ : J.PosSemidef)
    (w : Fin d → ℝ) (U : Matrix (Fin d) (Fin d) ℂ) (hU : U * Uᴴ = 1) :
    entFidelity (fun X => Uᴴ * recoverChoiCorner w J (U * X * Uᴴ) * U) =
      entFidelity (recoverChoiCorner w J) := by
  obtain ⟨K,hK⟩ := recoverChoiCorner_kraus w J hJ
  let L (k : Fin d × Fin d) := Uᴴ * K k * U
  have he (X : Matrix (Fin d) (Fin d) ℂ) :
      Uᴴ * recoverChoiCorner w J (U * X * Uᴴ) * U = ∑ k, L k * X * (L k)ᴴ := by
    rw [hK,Matrix.mul_sum,Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [L,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  have ht (k : Fin d × Fin d) : Matrix.trace (L k) = Matrix.trace (K k) := by
    dsimp only [L]
    rw [Matrix.trace_mul_comm (Uᴴ * K k) U, ← Matrix.mul_assoc,hU,one_mul]
  have h₁ := kraus_entanglement_fidelity_numerator L
  have h₂ := kraus_entanglement_fidelity_numerator K
  change (∑ i, ∑ j, (((∑ k, L k * Matrix.single i j (1 : ℂ) * (L k)ᴴ) : Matrix (Fin d) (Fin d) ℂ) i j).re) =
    ∑ k, Complex.normSq (Matrix.trace (L k)) at h₁
  change (∑ i, ∑ j, (((∑ k, K k * Matrix.single i j (1 : ℂ) * (K k)ᴴ) : Matrix (Fin d) (Fin d) ℂ) i j).re) =
    ∑ k, Complex.normSq (Matrix.trace (K k)) at h₂
  unfold entFidelity
  simp_rw [he,hK]
  rw [h₁,h₂]
  simp_rw [ht]

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsTraceClassChannel tensorApply)

namespace GaussRepeaterNoGo.BranchVerification

theorem finite_unitary_conjugation_channel {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (hM : Mᴴ * M = 1) :
    IsTraceClassChannel (fun X => M * X * Mᴴ) := by
  classical
  have hO (i j : I) : HasSum (fun k => star (M k i) * M k j) (if i = j then 1 else 0) := by
    have h : (∑ k, star (M k i) * M k j) = if i = j then 1 else 0 :=
      (congrFun (congrFun hM i) j).trans Matrix.one_apply
    rw [← h]
    exact hasSum_fintype _
  obtain ⟨U,hU⟩ := kernel_isometry_of_orthonormal_columns M hO
  have ht := isometricConjugation_channel M U hU
  have he : isometricConjugation M = fun X => M * X * Mᴴ := by
    funext X
    ext i j
    simp only [isometricConjugation,matrixPairing,tsum_fintype,Matrix.mul_apply,conjTranspose_apply,
      Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  rwa [he] at ht

noncomputable def choiMarginal {I B : Type} (J : Matrix (I × B) (I × B) ℂ) : Matrix I I ℂ :=
  fun i j => ∑' b, J (i,b) (j,b)

private theorem diagonalCorner_summable {I B : Type}
    {J : Matrix (I × B) (I × B) ℂ} (hJ : IsTraceClass J) (i j : I) :
    Summable (fun b => J (i,b) (j,b)) :=
  diagonal_summable (traceClass_corner hJ (fun b => (i,b)) (fun b => (j,b))
    (fun _ _ h => congrArg Prod.snd h) (fun _ _ h => congrArg Prod.snd h))

theorem choiMarginal_positive {I B : Type} [Fintype I]
    {J : Matrix (I × B) (I × B) ℂ} (hJ : IsTraceClass J) (hp : J.PosSemidef) :
    (choiMarginal J).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_,fun x => ?_⟩
  · apply Matrix.IsHermitian.ext
    intro i j
    change star (∑' b, J (j,b) (i,b)) = ∑' b, J (i,b) (j,b)
    have h := Complex.conjCLE.map_tsum (L := .unconditional B) (f := fun b => J (j,b) (i,b))
    change star (∑' b, J (j,b) (i,b)) = ∑' b, star (J (j,b) (i,b)) at h
    rw [h]
    exact tsum_congr (fun b => hp.isHermitian.apply (i,b) (j,b))
  · rw [Matrix.dot_mulVec_eq_sum_sum]
    let f (j i : I) (b : B) := star x i * J (i,b) (j,b) * x j
    have h (j i : I) : Summable (f j i) :=
      ((diagonalCorner_summable hJ i j).mul_left _).mul_right _
    have hf (j i : I) : star x i * choiMarginal J i j * x j = ∑' b, f j i b := by
      unfold f choiMarginal
      rw [tsum_mul_right,tsum_mul_left]
    simp_rw [hf]
    have hs (j : I) : (∑ i, ∑' b, f j i b) = ∑' b, ∑ i, f j i b :=
      (Summable.tsum_finsetSum (fun i _ => h j i)).symm
    simp_rw [hs]
    rw [← Summable.tsum_finsetSum (fun j _ => summable_sum (fun i _ => h j i))]
    apply tsum_nonneg
    intro b
    have hpos := (hp.submatrix (fun i => (i,b))).dotProduct_mulVec_nonneg x
    rw [Matrix.dot_mulVec_eq_sum_sum] at hpos
    exact hpos

private theorem choiMarginal_realTrace {I B : Type} [Fintype I]
    {J : Matrix (I × B) (I × B) ℂ} (hJ : IsTraceClass J) :
    (Matrix.trace (choiMarginal J)).re = realTrace J := by
  unfold Matrix.trace choiMarginal realTrace
  simp only [Matrix.diag_apply,Complex.re_sum]
  have h (i : I) := Complex.reCLM.map_tsum (diagonalCorner_summable hJ i i)
  change (∑ i, Complex.reCLM (∑' b, J (i,b) (i,b))) = _
  simp_rw [h]
  change (∑ i, ∑' b, (J (i,b) (i,b)).re) = _
  have ht := (sum_reDiag hJ).tsum_prod
  change (∑' p : I × B, (J p p).re) = ∑' i : I, ∑' b : B, (J (i,b) (i,b)).re at ht
  exact (tsum_fintype (L := .unconditional I) (f := fun i : I => ∑' b : B, (J (i,b) (i,b)).re)).symm.trans ht.symm

noncomputable def rotateChoiReference {I B : Type} [Fintype I]
    (M : Matrix I I ℂ) (J : Matrix (I × B) (I × B) ℂ) : Matrix (I × B) (I × B) ℂ :=
  tensorApply (fun X => M * X * Mᴴ) J

theorem rotateChoiReference_slice {I B : Type} [Fintype I]
    (M : Matrix I I ℂ) (J : Matrix (I × B) (I × B) ℂ) (i j : I) (b c : B) :
    rotateChoiReference M J (i,b) (j,c) =
      ∑ u, ∑ v, M i u * J (u,b) (v,c) * star (M j v) := by
  let Y : Matrix I I ℂ := fun i j => J (i,b) (j,c)
  change (M * Y * Mᴴ) i j = _
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply (M := M) (N := Y),conjTranspose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem rotateChoiReference_marginal {I B : Type} [Fintype I]
    (M : Matrix I I ℂ) {J : Matrix (I × B) (I × B) ℂ} (hJ : IsTraceClass J) :
    choiMarginal (rotateChoiReference M J) = M * choiMarginal J * Mᴴ := by
  ext i j
  change (∑' b, rotateChoiReference M J (i,b) (j,b)) = _
  simp_rw [rotateChoiReference_slice]
  have hs (u v : I) : Summable (fun b => M i u * J (u,b) (v,b) * star (M j v)) :=
    ((diagonalCorner_summable hJ u v).mul_left _).mul_right _
  rw [Summable.tsum_finsetSum (fun u _ => summable_sum (fun v _ => hs u v))]
  simp_rw [Summable.tsum_finsetSum (fun v _ => hs _ v),tsum_mul_right,tsum_mul_left]
  simp only [choiMarginal,Matrix.mul_apply,Finset.sum_mul,conjTranspose_apply]
  rw [Finset.sum_comm]

theorem rotateChoiReference_recover {I B : Type} [Fintype I]
    (M : Matrix I I ℂ) (J : Matrix (I × B) (I × B) ℂ) (X : Matrix I I ℂ) :
    recoverChoiCorner (fun _ => 1) (rotateChoiReference M J) X =
      recoverChoiCorner (fun _ => 1) J (M.transpose * X * (M.transpose)ᴴ) := by
  ext b c
  let g (i j u v : I) := X i j * (M i u * J (u,b) (v,c) * star (M j v))
  have hLeft : recoverChoiCorner (fun _ => 1) (rotateChoiReference M J) X b c =
      ∑ i, ∑ j, ∑ u, ∑ v, g i j u v := by
    simp only [recoverChoiCorner,Complex.ofReal_one,mul_one,inv_one,one_mul,rotateChoiReference_slice,
      Finset.mul_sum,g]
  have hRight : recoverChoiCorner (fun _ => 1) J (M.transpose * X * (M.transpose)ᴴ) b c =
      ∑ u, ∑ v, ∑ j, ∑ i, g i j u v := by
    simp only [recoverChoiCorner,Complex.ofReal_one,mul_one,inv_one,one_mul,Matrix.mul_apply,
      Matrix.transpose_apply,conjTranspose_apply,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro j _
    exact Finset.sum_congr rfl (fun i _ => by unfold g; ring)
  rw [hLeft,hRight]
  calc
    _ = ∑ i, ∑ u, ∑ j, ∑ v, g i j u v := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ u, ∑ i, ∑ j, ∑ v, g i j u v := Finset.sum_comm
    _ = ∑ u, ∑ i, ∑ v, ∑ j, g i j u v :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    _ = ∑ u, ∑ v, ∑ i, ∑ j, g i j u v := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))

theorem logicalChoi_diagonalize {d : ℕ} {B : Type} [Countable B] [Nonempty B]
    (J : Matrix (Fin d × B) (Fin d × B) ℂ) (hJ : IsTraceClass J) (hp : IsPosOp J) :
    ∃ (w : Fin d → ℝ) (U : Matrix (Fin d) (Fin d) ℂ)
      (F : Matrix (Fin d) (Fin d) ℂ → Matrix B B ℂ),
      (∀ i, 0 ≤ w i) ∧ U*Uᴴ = 1 ∧ Uᴴ*U = 1 ∧ IsTraceClassChannel F ∧
      (∑ i, (w i)^2) = realTrace J ∧
      ∀ X, recoverChoiCorner (fun _ => 1) J (U * X * Uᴴ) =
        F (fun i j => (w i : ℂ) * (w j : ℂ) * X i j) := by
  classical
  let M := choiMarginal J
  have hM : M.PosSemidef := choiMarginal_positive hJ (finite_quad_posSemidef hp)
  let V : Matrix (Fin d) (Fin d) ℂ := hM.isHermitian.eigenvectorUnitary
  have hVV : V * Vᴴ = 1 := by
    exact Unitary.coe_mul_star_self _
  have hVV' : Vᴴ * V = 1 := by
    exact Unitary.coe_star_mul_self _
  let U := Vᴴ.transpose
  have hUV : Uᴴ = V.transpose := by
    ext i j
    simp [U,Matrix.conjTranspose_apply]
  have hUU : U * Uᴴ = 1 := by
    rw [hUV,show U = Vᴴ.transpose from rfl,← Matrix.transpose_mul,hVV,Matrix.transpose_one]
  have hUU' : Uᴴ * U = 1 := by
    rw [hUV,show U = Vᴴ.transpose from rfl,← Matrix.transpose_mul,hVV',Matrix.transpose_one]
  let w (i : Fin d) := Real.sqrt (hM.isHermitian.eigenvalues i)
  have hw (i : Fin d) : w i ^ 2 = hM.isHermitian.eigenvalues i := Real.sq_sqrt (hM.eigenvalues_nonneg i)
  let J' := rotateChoiReference Vᴴ J
  have hC := finite_unitary_conjugation_channel Vᴴ (by rw [Matrix.conjTranspose_conjTranspose,hVV])
  have hJ' := channel_amplification_preserves_positive_trace hC hJ hp
  have hDiag : choiMarginal J' = diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ)) := by
    have h := hM.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [rotateChoiReference_marginal _ hJ,Matrix.conjTranspose_conjTranspose]
    rw [Unitary.conjStarAlgAut_apply,Unitary.coe_star,star_star] at h
    change Vᴴ * M * V = _ at h
    exact h
  have hM' (i j) : (∑' b, J' (i,b) (j,b)) =
      if i = j then (w i : ℂ) * (w i : ℂ) else 0 := by
    change choiMarginal J' i j = _
    rw [hDiag,Matrix.diagonal_apply]
    have he : (w i : ℂ) * (w i : ℂ) = (hM.isHermitian.eigenvalues i : ℂ) := by
      rw [← Complex.ofReal_mul,← pow_two,hw]
    split <;> simp_all
  obtain ⟨F,hF,hRec⟩ := diagonal_choi_filter J' hJ'.1 (finite_quad_posSemidef hJ'.2.1) w hM'
  refine ⟨w,U,F,fun _ => Real.sqrt_nonneg _,hUU,hUU',hF,?_,?_⟩
  · simp_rw [hw]
    rw [← choiMarginal_realTrace hJ, hM.isHermitian.trace_eq_sum_eigenvalues]
    simp
  · intro X
    rw [← rotateChoiReference_recover Vᴴ J X]
    exact hRec X

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ComplexOrder ENNReal
open QAlgorithms.Papers.Independent.Dependency50.P33
  (IsTraceClass IsDensity State IsTraceClassChannel tensorApply productCoeff)

namespace GaussRepeaterNoGo.BranchVerification

theorem density_productCoeff {I J : Type} {X : Matrix I I ℂ} {Y : Matrix J J ℂ}
    (hX : IsDensity X) (hY : IsDensity Y) : IsDensity (productCoeff X Y) := by
  have hT := traceClass_tensor hX.1 hY.1
  have hP := ((finite_quad_posSemidef hX.2.1).submatrix (Prod.fst : I × J → I)).hadamard
    ((finite_quad_posSemidef hY.2.1).submatrix (Prod.snd : I × J → J))
  refine ⟨hT,posSemidef_finite_quad hP,sum_reDiag hT,?_⟩
  have hdiag (i j) : (productCoeff X Y (i,j) (i,j)).re = (X i i).re * (Y j j).re := by
    have hI := RCLike.nonneg_iff.mp ((finite_quad_posSemidef hX.2.1).diag_nonneg (i := i))
    have hi : (X i i).im = 0 := hI.2
    simp [productCoeff,Complex.mul_re,hi]
  rw [(sum_reDiag hT).tsum_prod]
  simp_rw [hdiag,tsum_mul_left,hY.2.2.2,mul_one]
  exact hX.2.2.2

private noncomputable def referenceMarginal {I J : Type} (X : Matrix (I × J) (I × J) ℂ) : Matrix J J ℂ :=
  fun a b => ∑' i, X (i,a) (i,b)

private theorem referenceMarginal_density {I J : Type} [Fintype J]
    {X : Matrix (I × J) (I × J) ℂ} (hX : IsDensity X) :
    IsDensity (referenceMarginal X) := by
  have hCorner (a b : J) : Summable (fun i => X (i,a) (i,b)) :=
    diagonal_summable (traceClass_corner hX.1 _ _ (fun _ _ h => congrArg Prod.fst h)
      (fun _ _ h => congrArg Prod.fst h))
  have hM (a b : J) : (referenceMarginal X a b).re = ∑' i, (X (i,a) (i,b)).re :=
    Complex.reCLM.map_tsum (hCorner a b)
  let f := Equiv.prodComm J I
  have hX' := reindex_density hX f
  have hp : (referenceMarginal X).PosSemidef :=
    choiMarginal_positive hX'.1 (finite_quad_posSemidef hX'.2.1)
  have ht : IsTraceClass (referenceMarginal X) := finite_matrix_traceClass _
  refine ⟨ht,posSemidef_finite_quad hp,sum_reDiag ht,?_⟩
  simp_rw [hM]
  have hs : Summable (fun p : J × I => (X (p.2,p.1) (p.2,p.1)).re) :=
    f.summable_iff.mpr hX.2.2.1
  calc
    _ = ∑' p : J × I, (X (p.2,p.1) (p.2,p.1)).re := hs.tsum_prod.symm
    _ = _ := (f.tsum_eq _).trans hX.2.2.2

noncomputable def replacementChannel {I J : Type} (τ : State J) (X : Matrix I I ℂ) :
    Matrix J J ℂ := (∑' i, X i i) • τ.coefficients

theorem replacementChannel_isChannel {I J : Type} (τ : State J) :
    IsTraceClassChannel (replacementChannel (I := I) τ) := by
  refine ⟨fun X _ => traceClass_scalar _ τ.density.1,?_,?_,?_⟩
  · intro X Y hX hY
    simp only [replacementChannel,Matrix.add_apply,(diagonal_summable hX).tsum_add (diagonal_summable hY),add_smul]
  · intro c X hX
    simp only [replacementChannel,Matrix.smul_apply,smul_eq_mul,tsum_mul_left,smul_smul]
  · intro n ρ
    have h := density_productCoeff τ.density (referenceMarginal_density ρ.density)
    convert h using 1
    ext ⟨i,a⟩ ⟨j,b⟩
    change (∑' k, ρ.coefficients (k,a) (k,b)) * τ.coefficients i j =
      τ.coefficients i j * (∑' k, ρ.coefficients (k,a) (k,b))
    ac_rfl

theorem replacementChannel_product {I J H : Type} (τ : State J) (Y : State I) (X : State H) :
    tensorApply (replacementChannel τ) (productCoeff Y.coefficients X.coefficients) =
      productCoeff τ.coefficients X.coefficients := by
  have ht : ∑' i, Y.coefficients i i = 1 := by
    apply Complex.ext
    · rw [show (∑' i, Y.coefficients i i).re = ∑' i, (Y.coefficients i i).re from
        Complex.reCLM.map_tsum (diagonal_summable Y.density.1)]
      exact Y.density.2.2.2
    · rw [show (∑' i, Y.coefficients i i).im = ∑' i, (Y.coefficients i i).im from
        Complex.imCLM.map_tsum (diagonal_summable Y.density.1)]
      have hi (i : I) : (Y.coefficients i i).im = 0 :=
        (RCLike.nonneg_iff.mp ((finite_quad_posSemidef Y.density.2.1).diag_nonneg (i := i))).2
      rw [show (fun i => (Y.coefficients i i).im) = fun _ => 0 from funext hi]
      simp
  ext ⟨i,a⟩ ⟨j,b⟩
  change (∑' k, Y.coefficients k k * X.coefficients a b) * τ.coefficients i j =
    τ.coefficients i j * X.coefficients a b
  rw [tsum_mul_right,ht,one_mul,mul_comm]

end GaussRepeaterNoGo.BranchVerification

open Matrix MeasureTheory
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33
  (State IsTraceClass IsTraceClassChannel tensorApply productCoeff)
open QAlgorithms.Papers.Independent.Support50.P14
  (OscillatorCovariance OscillatorKernel oscillatorCharacteristic oscillatorWeylKernel)
open GaussEITomo (IsValidCov)

namespace GaussRepeaterNoGo.BranchVerification

private theorem gaussianWeylProfile_directSum {I J : Type} [Fintype I] [Fintype J]
    (V : OscillatorCovariance I) (W : OscillatorCovariance J)
    (m : I × Fin 2 → ℝ) (n : J × Fin 2 → ℝ)
    (x : I × Fin 2 → ℝ) (y : J × Fin 2 → ℝ) :
    gaussianWeylProfile (referenceBlock V W) (phaseJoin m n) (phaseJoin x y) =
      gaussianWeylProfile V m x * gaussianWeylProfile W n y := by
  have hm : referenceBlock V W *ᵥ phaseJoin x y = phaseJoin (V *ᵥ x) (W *ᵥ y) := by
    funext ⟨i,q⟩
    cases i <;> simp [Matrix.mulVec,dotProduct,referenceBlock,phaseJoin,Fintype.sum_prod_type,
      Fintype.sum_sum_type,Finset.sum_add_distrib]
  unfold gaussianWeylProfile
  rw [hm,phaseJoin_dot,phaseJoin_dot,← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem product_characteristic {I J : Type} [Fintype I] [Fintype J]
    (WI : WeylKernelAction I) (WJ : WeylKernelAction J) (WIJ : WeylKernelAction (I ⊕ J))
    (ρ : State (Occupation I)) (σ : State (Occupation J))
    (x : I × Fin 2 → ℝ) (y : J × Fin 2 → ℝ) :
    oscillatorCharacteristic (joinedKernel (productCoeff ρ.coefficients σ.coefficients)) (phaseJoin x y) =
      oscillatorCharacteristic ρ.coefficients x * oscillatorCharacteristic σ.coefficients y := by
  let e := Equiv.sumArrowEquivProdArrow I J ℕ
  have hX := traceClass_tensor ρ.density.1 σ.density.1
  have hY : IsTraceClass (joinedKernel (productCoeff ρ.coefficients σ.coefficients)) :=
    traceClass_corner hX e e e.injective e.injective
  rw [oscillator_pairing_eq WIJ _ hY,oscillator_pairing_eq WI _ ρ.density.1,
    oscillator_pairing_eq WJ _ σ.density.1]
  exact (oscillator_pairing_disjoint x y (productCoeff ρ.coefficients σ.coefficients)).symm.trans
    (matrixPairing_product _ _ (WI.apply x) (WJ.apply y) (WI.row x) (WJ.row y) ρ.density.1 σ.density.1)

private theorem tensorApply_product_coeff {I J H : Type} {T : Matrix I I ℂ → Matrix J J ℂ}
    (hT : IsTraceClassChannel T) {X : Matrix I I ℂ} (hX : IsTraceClass X) (Y : Matrix H H ℂ) :
    tensorApply T (productCoeff X Y) = productCoeff (T X) Y := by
  ext ⟨i,a⟩ ⟨j,b⟩
  have he : (fun u v => X u v * Y a b : Matrix I I ℂ) = Y a b • X := by
    ext u v
    exact mul_comm _ _
  change T (fun u v => X u v * Y a b) i j = T X i j * Y a b
  rw [he,hT.2.2.1 _ _ hX]
  exact mul_comm _ _

theorem gaussian_product_branch_factor {N : ℕ}
    (WN : WeylKernelAction (Fin N)) (WNN : WeylKernelAction (Fin N ⊕ Fin N))
    (hExt : ∀ {n : ℕ} (ρ σ : State (Occupation (Fin n))),
      (∀ z, oscillatorCharacteristic ρ.coefficients z = oscillatorCharacteristic σ.coefficients z) →
      ρ.coefficients = σ.coefficients)
    (hState : ∀ V : OscillatorCovariance (Fin N), IsValidCov V →
      ∀ m : Fin N × Fin 2 → ℝ, ∃ σ : State (Occupation (Fin N)),
        ∀ z, oscillatorCharacteristic σ.coefficients z = gaussianWeylProfile V m z)
    {X : Matrix (Occupation (Fin N) × Occupation (Fin N)) (Occupation (Fin N) × Occupation (Fin N)) ℂ}
    (hX : JointGaussianData X) (hV : IsValidCov hX.covariance)
    (hCross : OwnershipBlockDiagonal
      ((Sum.elim (fun _ : Fin N => false) (fun _ : Fin N => true)) ∘ Prod.fst)
      (receiverFirstSeed hX.covariance))
    (A : OscillatorKernel (Fin N) → OscillatorKernel (Fin N)) (hA : IsTraceClassChannel A) :
    ∃ (σ : State (Occupation (Fin N) × Occupation (Fin N))) (T : OscillatorKernel (Fin N) → OscillatorKernel (Fin N)),
      IsTraceClassChannel T ∧ X = (hX.mass : ℂ) • tensorApply T (tensorApply A σ.coefficients) := by
  let l : Fin N ↪ Fin N ⊕ Fin N := Function.Embedding.inl
  let r : Fin N ↪ Fin N ⊕ Fin N := Function.Embedding.inr
  let V := hX.covariance.submatrix (phaseModes l) (phaseModes l)
  let W := hX.covariance.submatrix (phaseModes r) (phaseModes r)
  let m := hX.mean ∘ phaseModes l
  let n := hX.mean ∘ phaseModes r
  obtain ⟨τ,hτ⟩ := hState V (valid_covariance_subsystem l _ hV) m
  obtain ⟨ω,hω⟩ := hState W (valid_covariance_subsystem r _ hV) n
  let σ : State (Occupation (Fin N) × Occupation (Fin N)) :=
    ⟨productCoeff τ.coefficients ω.coefficients,density_productCoeff τ.density ω.density⟩
  have hBlock : referenceBlock V W = hX.covariance := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · exact (hCross (Sum.inr i,a) (Sum.inl j,b) (by change true ≠ false; decide)).symm
    · exact (hCross (Sum.inl i,a) (Sum.inr j,b) (by change false ≠ true; decide)).symm
    · rfl
  have hMean : phaseJoin m n = hX.mean := by
    funext ⟨i,a⟩
    cases i <;> rfl
  have hProfile (z : (Fin N ⊕ Fin N) × Fin 2 → ℝ) :
      oscillatorCharacteristic (joinedKernel σ.coefficients) z = gaussianWeylProfile hX.covariance hX.mean z := by
    let x := z ∘ phaseModes l
    let y := z ∘ phaseModes r
    have he : phaseJoin x y = z := by funext ⟨i,a⟩; cases i <;> rfl
    rw [← he,← hBlock,← hMean, gaussianWeylProfile_directSum]
    exact (product_characteristic WN WN WNN τ ω x y).trans (congrArg₂ (· * ·) (hτ x) (hω y))
  let hσ : JointGaussianData ((hX.mass : ℂ) • σ.coefficients) :=
    ⟨hX.mass,hX.mass_pos,σ,hX.covariance,hX.mean,hX.symmetric,rfl,hProfile⟩
  have hMain := jointGaussian_data_eq_of_profile hExt hX hσ rfl rfl rfl
  let T := replacementChannel (I := Occupation (Fin N)) τ
  refine ⟨σ,T,replacementChannel_isChannel τ,hMain.trans ?_⟩
  change _ = (hX.mass : ℂ) • tensorApply T (tensorApply A (productCoeff τ.coefficients ω.coefficients))
  rw [tensorApply_product_coeff hA τ.density.1]
  exact congrArg ((hX.mass : ℂ) • ·)
    (replacementChannel_product τ (⟨A τ.coefficients,traceClassChannel_map_density hA τ.density⟩) ω).symm

end GaussRepeaterNoGo.BranchVerification

open MeasureTheory Set
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClassChannel tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel)

namespace GaussRepeaterNoGo.BranchVerification

private theorem recordless_volume_univ (n : ℕ) :
    (volume : Measure (Fin n → Fin 0 → ℝ)) Set.univ = 1 := by
  have he : Set.pi (Set.univ : Set (Fin n)) (fun _ => (Set.univ : Set (Fin 0 → ℝ))) =
      (Set.univ : Set (Fin n → Fin 0 → ℝ)) := by ext x; simp
  rw [← he,volume_pi_pi]
  have h0 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    rw [volume_pi,Measure.pi_empty_univ]
  simp only [h0,Finset.prod_const_one]

private theorem recordless_eq_zero {n : ℕ} (x : Fin n → Fin 0 → ℝ) : x = 0 := by
  funext i j
  exact Fin.elim0 j

private theorem ae_recordless_iff {n : ℕ} {p : (Fin n → Fin 0 → ℝ) → Prop} :
    (∀ᵐ x ∂volume, p x) ↔ p 0 := by
  classical
  constructor
  · intro h
    by_contra hn
    rw [ae_iff] at h
    have he : {x | ¬p x} = Set.univ := by
      ext x
      rw [recordless_eq_zero x]
      simp [hn]
    rw [he,recordless_volume_univ] at h
    exact one_ne_zero h
  · intro h
    exact Filter.Eventually.of_forall (fun x => by simpa only [recordless_eq_zero x] using h)

 /-- An instrument with no classical record is a trace-preserving channel. -/
theorem recordless_instrument_is_channel {I J : Type} {m : ℕ}
    {Q : (Fin m → Fin 0 → ℝ) → Matrix I I ℂ → Matrix J J ℂ}
    (hQ : IsInstrument Q) : IsTraceClassChannel (Q 0) := by
  refine ⟨fun X hX => ae_recordless_iff.mp (hQ.traceClass X hX),
    fun X Y hX hY => ae_recordless_iff.mp (hQ.map_add X Y hX hY),
    fun c X hX => ae_recordless_iff.mp (hQ.map_smul c X hX),?_⟩
  intro k ρ
  let X := ρ.coefficients
  have hQk := instrument_finite_amplification (A := Fin k) hQ
  have htr := ae_recordless_iff.mp (hQk.traceClass X ρ.density.1)
  have hpos := ae_recordless_iff.mp (ae_instrument_positive hQk ρ.density.1 ρ.density.2.1)
  refine ⟨htr,hpos,sum_reDiag htr,?_⟩
  have hn := hQk.normalized X ρ.density
  have hconst :
      (fun x => ENNReal.ofReal (realTrace (tensorApply (Q x) X))) =
        fun _ : Fin m → Fin 0 → ℝ => ENNReal.ofReal (realTrace (tensorApply (Q 0) X)) := by
    funext x
    rw [recordless_eq_zero x]
  change (∫⁻ x, ENNReal.ofReal (realTrace (tensorApply (Q x) X))) = 1 at hn
  rw [hconst,lintegral_const,recordless_volume_univ,mul_one] at hn
  exact ENNReal.ofReal_eq_one.mp hn

/-- On a block with no classical record, an encoder and decoder with the
target entanglement fidelity give a code for the original channel. -/
theorem recordless_code_of_fidelity {N n d : ℕ} {ε : ℝ}
    (A : OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (Q : (Fin n → Fin 0 → ℝ) → OscillatorKernel (Fin n × Fin N) → OscillatorKernel (Fin n × Fin N))
    (hQ : IsTensorPowerInstr (fun _ : Fin 0 → ℝ => A) n Q)
    (E : Matrix (Fin d) (Fin d) ℂ → OscillatorKernel (Fin n × Fin N))
    (D : OscillatorKernel (Fin n × Fin N) → Matrix (Fin d) (Fin d) ℂ)
    (hE : IsTraceClassChannel E) (hD : IsTraceClassChannel D)
    (hF : 1 - ε ≤ entFidelity (fun X => D (Q 0 (E X)))) :
    IsCode (fun _ : Fin 0 → ℝ => A) n d ε := by
  letI : IsProbabilityMeasure (volume : Measure (Fin n → Fin 0 → ℝ)) := ⟨recordless_volume_univ n⟩
  have hz (x : Fin n → Fin 0 → ℝ) : x = 0 := by
    funext i j
    exact Fin.elim0 j
  have h :
      (fun x : Fin n → Fin 0 → ℝ => entFidelity (fun X => D (Q x (E X)))) =
        fun _ => entFidelity (fun X => D (Q 0 (E X))) := by
    funext x
    rw [hz x]
  refine ⟨E,Q,fun _ => D,hE,hQ,fun _ => hD,?_⟩
  rw [h]
  exact ⟨integrable_const _, by simpa only [integral_const,probReal_univ,one_smul] using hF⟩

end GaussRepeaterNoGo.BranchVerification

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity IsTraceClassChannel State tensorApply)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel)

namespace GaussRepeaterNoGo.BranchVerification

def relabelChannel {I I' J J' : Type} (e : I' ≃ I) (f : J' ≃ J)
    (T : Matrix I I ℂ → Matrix J J ℂ) (X : Matrix I' I' ℂ) : Matrix J' J' ℂ :=
  (T (X.submatrix e.symm e.symm)).submatrix f f

theorem relabelChannel_isChannel {I I' J J' : Type} (e : I' ≃ I) (f : J' ≃ J)
    {T : Matrix I I ℂ → Matrix J J ℂ} (hT : IsTraceClassChannel T) :
    IsTraceClassChannel (relabelChannel e f T) := by
  have ht (X : Matrix I' I' ℂ) (hX : IsTraceClass X) :
      IsTraceClass (X.submatrix e.symm e.symm) := traceClass_corner hX _ _ e.symm.injective e.symm.injective
  refine ⟨fun X hX => traceClass_corner (hT.1 _ (ht X hX)) _ _ f.injective f.injective,?_,?_,?_⟩
  · intro X Y hX hY
    exact congrArg (fun Z : Matrix J J ℂ => Z.submatrix f f)
      (hT.2.1 _ _ (ht X hX) (ht Y hY))
  · intro c X hX
    exact congrArg (fun Z : Matrix J J ℂ => Z.submatrix f f) (hT.2.2.1 c _ (ht X hX))
  · intro n ρ
    let en := Equiv.prodCongr e (Equiv.refl (Fin n))
    let fn := Equiv.prodCongr f (Equiv.refl (Fin n))
    let ρ' : State (I × Fin n) :=
      ⟨ρ.coefficients.submatrix en.symm en.symm,reindex_density ρ.density en.symm⟩
    exact reindex_density (hT.2.2.2 n ρ') fn

private def productKernelChannel {I J K L : Type}
    (T : Matrix I I ℂ → Matrix J J ℂ) (S : Matrix K K ℂ → Matrix L L ℂ) :
    Matrix (I × K) (I × K) ℂ → Matrix (J × L) (J × L) ℂ :=
  tensorApply T ∘ relabelChannel (Equiv.prodComm I K) (Equiv.prodComm I L) (tensorApply S)

private theorem productKernelChannel_isChannel {I J K L : Type}
    [Countable I] [Countable J] [Countable K] [Countable L]
    {T : Matrix I I ℂ → Matrix J J ℂ} {S : Matrix K K ℂ → Matrix L L ℂ}
    (hT : IsTraceClassChannel T) (hS : IsTraceClassChannel S) :
    IsTraceClassChannel (productKernelChannel T S) :=
  traceClassChannel_comp (relabelChannel_isChannel _ _ (traceClassChannel_tensor_countable hS))
    (traceClassChannel_tensor_countable hT)

private theorem productKernelChannel_product {I J K L : Type}
    {T : Matrix I I ℂ → Matrix J J ℂ} {S : Matrix K K ℂ → Matrix L L ℂ}
    (hT : IsTraceClassChannel T) (hS : IsTraceClassChannel S)
    {X : Matrix I I ℂ} {Y : Matrix K K ℂ} (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    productKernelChannel T S (fun p q => X p.1 q.1 * Y p.2 q.2) =
      fun p q => T X p.1 q.1 * S Y p.2 q.2 := by
  ext p q
  change T (fun i j => S (fun k l => X i j * Y k l) p.2 q.2) p.1 q.1 = _
  change T (fun i j => S (X i j • Y) p.2 q.2) p.1 q.1 = _
  simp_rw [fun i j => hS.2.2.1 (X i j) Y hY]
  change T (fun i j => X i j * S Y p.2 q.2) p.1 q.1 = _
  have he : (fun i j => X i j * S Y p.2 q.2) = (S Y p.2 q.2) • X := by
    ext i j
    exact mul_comm _ _
  rw [he,hT.2.2.1 _ _ hX]
  exact mul_comm _ _

def finitePower {I : Type} :
    (n : ℕ) → (Fin n → Matrix I I ℂ → Matrix I I ℂ) → Matrix (Fin n → I) (Fin n → I) ℂ → Matrix (Fin n → I) (Fin n → I) ℂ
  | 0, _ => id
  | n+1, T => relabelChannel (Fin.consEquiv (fun _ : Fin (n+1) => I)).symm
      (Fin.consEquiv (fun _ : Fin (n+1) => I)).symm (productKernelChannel (T 0) (finitePower n (fun i => T i.succ)))

theorem finitePower_isChannel {I : Type} [Countable I]
    (n : ℕ) (T : Fin n → Matrix I I ℂ → Matrix I I ℂ) (hT : ∀ i, IsTraceClassChannel (T i)) :
    IsTraceClassChannel (finitePower n T) := by
  induction n with
  | zero => exact ⟨fun _ h => h,fun _ _ _ _ => rfl,fun _ _ _ => rfl,fun _ ρ => ρ.density⟩
  | succ n ih =>
    exact relabelChannel_isChannel _ _ (productKernelChannel_isChannel (hT 0) (ih (fun i => T i.succ) (fun i => hT i.succ)))

theorem finitePower_product {I : Type} [Countable I]
    (n : ℕ) (T : Fin n → Matrix I I ℂ → Matrix I I ℂ) (hT : ∀ i, IsTraceClassChannel (T i))
    (M : Fin n → Matrix I I ℂ) (hM : ∀ i, IsTraceClass (M i)) :
    (IsTraceClass (fun a b : Fin n → I => ∏ i, M i (a i) (b i))) ∧
    finitePower n T (fun a b => ∏ i, M i (a i) (b i)) =
      (fun a b => ∏ i, T i (M i) (a i) (b i)) := by
  induction n with
  | zero =>
    classical
    let z : Fin 0 → I := Fin.elim0
    refine ⟨?_,by ext a b; simp [finitePower,id]⟩
    have h0 : (fun a b : Fin 0 → I => ∏ i, M i (a i) (b i)) = Matrix.single z z 1 := by
      ext a b
      rw [Subsingleton.elim a z,Subsingleton.elim b z]
      simp
    rw [h0]
    exact traceClass_single z z 1
  | succ n ih =>
    obtain ⟨ht,he⟩ := ih (fun i => T i.succ) (fun i => hT i.succ) (fun i => M i.succ) (fun i => hM i.succ)
    let e := (Fin.consEquiv (fun _ : Fin (n+1) => I)).symm
    let X : Matrix I I ℂ := M 0
    let Y : Matrix (Fin n → I) (Fin n → I) ℂ := fun a b => ∏ i, M i.succ (a i) (b i)
    have hp : (fun a b : Fin (n+1) → I => ∏ i, M i (a i) (b i)) =
        (show Matrix (I × (Fin n → I)) (I × (Fin n → I)) ℂ from fun p q => X p.1 q.1 * Y p.2 q.2).submatrix e e := by
      ext i j
      exact Fin.prod_univ_succ _
    refine ⟨?_,?_⟩
    · rw [hp]
      exact traceClass_corner (traceClass_tensor (hM 0) ht) e e e.injective e.injective
    · let C : Matrix (I × (Fin n → I)) (I × (Fin n → I)) ℂ :=
        fun p q => X p.1 q.1 * Y p.2 q.2
      rw [hp]
      change (productKernelChannel (T 0) (finitePower n (fun i => T i.succ))
        ((C.submatrix e e).submatrix e.symm e.symm)).submatrix e e = _
      have hcancel : (C.submatrix e e).submatrix e.symm e.symm = C := by ext a b; simp
      rw [hcancel,productKernelChannel_product (hT 0) (finitePower_isChannel n _ (fun i => hT i.succ)) (hM 0) ht]
      change (show Matrix (I × (Fin n → I)) (I × (Fin n → I)) ℂ from
        fun p q => T 0 X p.1 q.1 * finitePower n (fun i => T i.succ) Y p.2 q.2).submatrix e e = _
      rw [he]
      ext i j
      exact (Fin.prod_univ_succ (fun k => T k (M k) (i k) (j k))).symm

def curryOccupation (n N : ℕ) : Occupation (Fin n × Fin N) ≃ (Fin n → Occupation (Fin N)) :=
  Equiv.curry _ _ _

private theorem channel_as_recordless_instrument {I J : Type} {n : ℕ}
    {T : Matrix I I ℂ → Matrix J J ℂ} (hT : IsTraceClassChannel T)
    (hVolume : volume (Set.univ : Set (Fin n → Fin 0 → ℝ)) = 1) :
    IsInstrument (fun _ : Fin n → Fin 0 → ℝ => T) := by
  refine ⟨fun _ _ _ _ => measurable_const,fun X hX => Filter.Eventually.of_forall fun _ => hT.1 X hX,
    fun X Y hx hy => Filter.Eventually.of_forall fun _ => hT.2.1 X Y hx hy,
    fun c X hx => Filter.Eventually.of_forall fun _ => hT.2.2.1 c X hx,?_,?_⟩
  · intro m X hX hp
    refine Filter.Eventually.of_forall fun _ => ?_
    rcases (realTrace_nonneg hp).eq_or_lt with hz | hpos
    · have h0 : T 0 = 0 := by simpa using hT.2.2.1 0 0 traceClass_zero
      rw [zero_of_positive_trace_zero hX hp hz.symm]
      have hZ : tensorApply (A := Fin m) T 0 = 0 := by
        ext i j
        exact congrFun (congrFun h0 i.1) j.1
      rw [hZ]
      exact posSemidef_finite_quad PosSemidef.zero
    · let p := realTrace X
      let Y := ((p⁻¹ : ℝ) : ℂ) • X
      have htY : IsTraceClass Y := traceClass_scalar _ hX
      let ρ : State (I × Fin m) := ⟨Y,htY,posOp_real_smul _ (inv_nonneg.mpr hpos.le) hp,
        sum_reDiag htY,by
          change realTrace (((p⁻¹ : ℝ) : ℂ) • X) = 1
          rw [realTrace_real_smul,inv_mul_cancel₀ hpos.ne']⟩
      have hScale : (p : ℂ) • Y = X := by
        dsimp only [Y]
        rw [smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ hpos.ne',Complex.ofReal_one,one_smul]
      have hh := hT.2.2.2 m ρ
      have he := posOp_real_smul p hpos.le hh.2.1
      change IsPosOp ((p : ℂ) • tensorApply T Y) at he
      rw [← tensorApply_channel_smul hT _ htY,hScale] at he
      exact he
  · intro X hX
    have hTr : realTrace (T X) = 1 := (traceClassChannel_map_density hT hX).2.2.2
    rw [lintegral_const]
    change ENNReal.ofReal (realTrace (T X)) * volume (Set.univ : Set (Fin n → Fin 0 → ℝ)) = 1
    rw [hTr,hVolume,ENNReal.ofReal_one,mul_one]

theorem recordless_channel_tensor_power_explicit {N : ℕ} (n : ℕ)
    (A : OscillatorKernel (Fin N) → OscillatorKernel (Fin N)) (hA : IsTraceClassChannel A) :
    IsTensorPowerInstr (fun _ : Fin 0 → ℝ => A) n
      (fun _ => relabelChannel (curryOccupation n N) (curryOccupation n N) (finitePower n (fun _ => A))) := by
  let e := curryOccupation n N
  refine ⟨channel_as_recordless_instrument
    (relabelChannel_isChannel _ _ (finitePower_isChannel n _ (fun _ => hA))) ?_,?_⟩
  · have he : Set.pi (Set.univ : Set (Fin n)) (fun _ => (Set.univ : Set (Fin 0 → ℝ))) =
        (Set.univ : Set (Fin n → Fin 0 → ℝ)) := by ext x; simp
    rw [← he,volume_pi_pi]
    have h0 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      rw [volume_pi,Measure.pi_empty_univ]
    simp only [h0,Finset.prod_const_one]
  · intro M hM
    refine Filter.Eventually.of_forall fun _ => ?_
    change (finitePower n (fun _ => A) ((tensorOps M).submatrix e.symm e.symm)).submatrix e e = _
    have hE : (tensorOps M).submatrix e.symm e.symm =
        (fun a b : Fin n → Occupation (Fin N) => ∏ i, M i (a i) (b i)) := by ext a b; rfl
    rw [hE,(finitePower_product n _ (fun _ => hA) M hM).2]
    rfl

theorem recordless_channel_tensor_power {N : ℕ} (n : ℕ)
    (A : OscillatorKernel (Fin N) → OscillatorKernel (Fin N)) (hA : IsTraceClassChannel A) :
    ∃ Q : (Fin n → Fin 0 → ℝ) →
      OscillatorKernel (Fin n × Fin N) → OscillatorKernel (Fin n × Fin N),
      IsTensorPowerInstr (fun _ : Fin 0 → ℝ => A) n Q :=
  ⟨_,recordless_channel_tensor_power_explicit n A hA⟩

end GaussRepeaterNoGo.BranchVerification

open Matrix MeasureTheory
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel)

namespace GaussRepeaterNoGo.BranchVerification

private def copyOccupation {n N : ℕ} (u : Occupation (Fin n × Fin N)) (i : Fin n) :
    Occupation (Fin N) := fun j => u (i,j)

private theorem tensor_matrix_units {n N : ℕ}
    (u v : Occupation (Fin n × Fin N)) :
    tensorOps (fun i => Matrix.single (copyOccupation u i) (copyOccupation v i) (1 : ℂ)) =
      Matrix.single u v 1 := by
  classical
  ext a b
  have hU : (∀ i, copyOccupation a i = copyOccupation u i) ↔ a = u := by
    refine ⟨fun h => funext (fun ⟨i,j⟩ => congrFun (h i) j),fun h => by rw [h]; intro i; rfl⟩
  have hV : (∀ i, copyOccupation b i = copyOccupation v i) ↔ b = v := by
    refine ⟨fun h => funext (fun ⟨i,j⟩ => congrFun (h i) j),fun h => by rw [h]; intro i; rfl⟩
  change (∏ i, Matrix.single (copyOccupation u i) (copyOccupation v i) (1 : ℂ)
    (copyOccupation a i) (copyOccupation b i)) = _
  by_cases ha : a = u
  · subst a
    by_cases hb : b = v
    · subst b
      simp [Matrix.single_apply]
    · obtain ⟨i,hi⟩ : ∃ i, copyOccupation b i ≠ copyOccupation v i := by
        simpa only [not_forall] using (mt hV.mp hb)
      rw [Finset.prod_eq_zero (Finset.mem_univ i)]
      · simp [Matrix.single_apply,hb,Ne.symm hb]
      · simp [Matrix.single_apply,hi,Ne.symm hi]
  · obtain ⟨i,hi⟩ : ∃ i, copyOccupation a i ≠ copyOccupation u i := by
      simpa only [not_forall] using (mt hU.mp ha)
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp [Matrix.single_apply,ha,Ne.symm ha]
    · simp [Matrix.single_apply,hi,Ne.symm hi]

private theorem multimodeSchmidtWeight_copies {n N : ℕ} (r : ℝ)
    (u : Occupation (Fin n × Fin N)) :
    multimodeSchmidtWeight r u = ∏ i, multimodeSchmidtWeight r (copyOccupation u i) := by
  unfold multimodeSchmidtWeight copyOccupation
  exact Finset.prod_product _ _ _

theorem instrument_block_probe_tensor {n N K : ℕ}
    {R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N)}
    (hR : IsInstrument R)
    {P : (Fin n → Fin K → ℝ) → OscillatorKernel (Fin n × Fin N) → OscillatorKernel (Fin n × Fin N)}
    (hP : IsTensorPowerInstr R n P) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∀ᵐ x, ∀ (p q : Occupation (Fin n × Fin N) × Occupation (Fin n × Fin N)),
      tensorApply (P x) (multimodeSqueezedProbe r hr.le hr').coefficients p q =
      ∏ i, tensorApply (R (x i)) (multimodeSqueezedProbe r hr.le hr').coefficients
        (copyOccupation p.1 i,copyOccupation p.2 i) (copyOccupation q.1 i,copyOccupation q.2 i) := by
  classical
  have hEval (i : Fin n) : Measure.QuasiMeasurePreserving (Function.eval i)
      (volume : Measure (Fin n → Fin K → ℝ)) (volume : Measure (Fin K → ℝ)) := by
    rw [volume_pi]
    exact Measure.quasiMeasurePreserving_eval _ _
  have hAt (u v : Occupation (Fin n × Fin N)) : ∀ᵐ x : Fin n → Fin K → ℝ,
      (∀ i, (show Matrix (Occupation (Fin N)) (Occupation (Fin N)) ℂ from fun a b =>
        tensorApply (R (x i)) (multimodeSqueezedProbe r hr.le hr').coefficients
          (a,copyOccupation u i) (b,copyOccupation v i)) =
        ((multimodeSchmidtWeight r (copyOccupation u i) : ℂ) *
          (multimodeSchmidtWeight r (copyOccupation v i) : ℂ)) •
          R (x i) (Matrix.single (copyOccupation u i) (copyOccupation v i) 1)) :=
    ae_all_iff.mpr fun i =>
      (hEval i).ae (instrument_multimode_choi_slice hR hr hr' (copyOccupation u i) (copyOccupation v i))
  have hUnits (u v : Occupation (Fin n × Fin N)) : ∀ᵐ x : Fin n → Fin K → ℝ,
      P x (Matrix.single u v 1) = tensorOps
        (fun i => R (x i) (Matrix.single (copyOccupation u i) (copyOccupation v i) 1)) := by
    rw [← tensor_matrix_units u v]
    exact hP.2 _ (fun _ => traceClass_single _ _ _)
  have hPoint (u v : Occupation (Fin n × Fin N)) : ∀ᵐ x : Fin n → Fin K → ℝ, ∀ a b,
      tensorApply (P x) (multimodeSqueezedProbe r hr.le hr').coefficients (a,u) (b,v) =
      ∏ i, tensorApply (R (x i)) (multimodeSqueezedProbe r hr.le hr').coefficients
        (copyOccupation a i,copyOccupation u i) (copyOccupation b i,copyOccupation v i) := by
    filter_upwards [instrument_multimode_choi_slice hP.1 hr hr' u v,hAt u v,hUnits u v] with x hJ hx hU
    intro a b
    rw [hU] at hJ
    have hEntry := congrFun (congrFun hJ a) b
    change _ = ((multimodeSchmidtWeight r u : ℂ) * (multimodeSchmidtWeight r v : ℂ)) *
      (∏ i, R (x i) (Matrix.single (copyOccupation u i) (copyOccupation v i) 1)
        (copyOccupation a i) (copyOccupation b i)) at hEntry
    rw [hEntry]
    simp_rw [multimodeSchmidtWeight_copies,Complex.ofReal_prod,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    exact (congrFun (congrFun (hx i) (copyOccupation a i)) (copyOccupation b i)).symm
  filter_upwards [ae_all_iff.mpr (fun u => ae_all_iff.mpr (hPoint u))] with x hx
  rintro ⟨a,u⟩ ⟨b,v⟩
  exact hx u v a b

end GaussRepeaterNoGo.BranchVerification

open scoped ComplexOrder
open Matrix MeasureTheory
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsTraceClass IsTraceClassChannel tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel)

namespace GaussRepeaterNoGo.BranchVerification

def stackChannel {N n : ℕ} (T : Fin n → OscillatorKernel (Fin N) → OscillatorKernel (Fin N)) :
    OscillatorKernel (Fin n × Fin N) → OscillatorKernel (Fin n × Fin N) :=
  relabelChannel (curryOccupation n N) (curryOccupation n N) (finitePower n T)

theorem stackChannel_isChannel {N n : ℕ} {T : Fin n → OscillatorKernel (Fin N) → OscillatorKernel (Fin N)}
    (hT : ∀ i, IsTraceClassChannel (T i)) : IsTraceClassChannel (stackChannel T) :=
  relabelChannel_isChannel _ _ (finitePower_isChannel n _ hT)

private def stackPairEquiv (n N : ℕ) :
    (Occupation (Fin n × Fin N) × Occupation (Fin n × Fin N)) ≃
      (Fin n → Occupation (Fin N) × Occupation (Fin N)) where
  toFun p i := ((curryOccupation n N p.1) i, (curryOccupation n N p.2) i)
  invFun p := ((curryOccupation n N).symm (fun i => (p i).1),
    (curryOccupation n N).symm (fun i => (p i).2))
  left_inv p := by simp
  right_inv p := by funext i; simp

private def stackJoint {n N : ℕ}
    (X : Fin n → Matrix (Occupation (Fin N) × Occupation (Fin N))
      (Occupation (Fin N) × Occupation (Fin N)) ℂ) :
    Matrix (Occupation (Fin n × Fin N) × Occupation (Fin n × Fin N))
      (Occupation (Fin n × Fin N) × Occupation (Fin n × Fin N)) ℂ :=
  fun u v => ∏ i, X i (stackPairEquiv n N u i) (stackPairEquiv n N v i)

private theorem stackJoint_traceClass {n N : ℕ}
    {X : Fin n → Matrix (Occupation (Fin N) × Occupation (Fin N))
      (Occupation (Fin N) × Occupation (Fin N)) ℂ} (hX : ∀ i, IsTraceClass (X i)) :
    IsTraceClass (stackJoint X) := by
  let T : Fin n → (Matrix (Occupation (Fin N) × Occupation (Fin N))
      (Occupation (Fin N) × Occupation (Fin N)) ℂ →
        Matrix (Occupation (Fin N) × Occupation (Fin N)) (Occupation (Fin N) × Occupation (Fin N)) ℂ) := fun _ => id
  have hT : ∀ i, IsTraceClassChannel (T i) := fun _ =>
    ⟨fun _ h => h,fun _ _ _ _ => rfl,fun _ _ _ => rfl,fun _ ρ => ρ.density⟩
  exact traceClass_corner (finitePower_product n T hT X hX).1 _ _
    (stackPairEquiv n N).injective (stackPairEquiv n N).injective

private theorem stackJoint_positive {n N : ℕ}
    {X : Fin n → Matrix (Occupation (Fin N) × Occupation (Fin N))
      (Occupation (Fin N) × Occupation (Fin N)) ℂ} (hX : ∀ i, IsPosOp (X i)) :
    IsPosOp (stackJoint X) := by
  apply posSemidef_finite_quad
  classical
  let M (s : Finset (Fin n)) : Matrix (Occupation (Fin n × Fin N) × Occupation (Fin n × Fin N))
      (Occupation (Fin n × Fin N) × Occupation (Fin n × Fin N)) ℂ :=
    fun u v => ∏ i ∈ s, X i (stackPairEquiv n N u i) (stackPairEquiv n N v i)
  suffices h : ∀ s, (M s).PosSemidef from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    let t : Occupation (Fin n × Fin N) × Occupation (Fin n × Fin N) → Fin 1 := fun _ => 0
    have hp := (Matrix.PosSemidef.one (n := Fin 1) (R := ℂ)).submatrix t
    convert hp using 1
    ext i j
    simp [M,t]
  | @insert i s hi ih =>
    have hp := (finite_quad_posSemidef (hX i)).submatrix (fun p => stackPairEquiv n N p i)
    have he : M (insert i s) = ((X i).submatrix (fun p => stackPairEquiv n N p i)
        (fun p => stackPairEquiv n N p i)).hadamard (M s) := by
      ext u v
      change M (insert i s) u v =
        X i (stackPairEquiv n N u i) (stackPairEquiv n N v i) * M s u v
      exact Finset.prod_insert hi
    rw [he]
    exact hp.hadamard ih

theorem tensorApply_stackJoint {n N : ℕ}
    {T : Fin n → OscillatorKernel (Fin N) → OscillatorKernel (Fin N)}
    (hT : ∀ i, IsTraceClassChannel (T i))
    {X : Fin n → Matrix (Occupation (Fin N) × Occupation (Fin N))
      (Occupation (Fin N) × Occupation (Fin N)) ℂ} (hX : ∀ i, IsTraceClass (X i)) :
    tensorApply (stackChannel T) (stackJoint X) = stackJoint (fun i => tensorApply (T i) (X i)) := by
  ext ⟨a,u⟩ ⟨b,v⟩
  let e := curryOccupation n N
  let Y (i : Fin n) : OscillatorKernel (Fin N) := (X i).submatrix
    (fun z => (z,e u i)) (fun z => (z,e v i))
  have hY (i : Fin n) : IsTraceClass (Y i) :=
    traceClass_corner (hX i) _ _ (fun _ _ h => congrArg Prod.fst h) (fun _ _ h => congrArg Prod.fst h)
  change (finitePower n T (fun a b => ∏ i, X i
    (e (e.symm a) i,e u i) (e (e.symm b) i,e v i))) (e a) (e b) = _
  simp_rw [Equiv.apply_symm_apply]
  change finitePower n T (fun a b => ∏ i, Y i (a i) (b i)) (e a) (e b) = _
  rw [(finitePower_product n T hT Y hY).2]
  rfl

theorem block_probe_operator_factor {n N K : ℕ}
    {R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N)}
    (hR : IsInstrument R)
    {P : (Fin n → Fin K → ℝ) → OscillatorKernel (Fin n × Fin N) → OscillatorKernel (Fin n × Fin N)}
    (hP : IsTensorPowerInstr R n P)
    (A : OscillatorKernel (Fin N) → OscillatorKernel (Fin N)) (hA : IsTraceClassChannel A)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hSingle : ∀ᵐ x, ∃ (p : ℝ)
      (σ : State (Occupation (Fin N) × Occupation (Fin N)))
      (G : OscillatorKernel (Fin N) → OscillatorKernel (Fin N)),
      0 ≤ p ∧ IsTraceClassChannel G ∧
        tensorApply (R x) (multimodeSqueezedProbe r hr.le hr').coefficients =
        (p : ℂ) • tensorApply G (tensorApply A σ.coefficients)) :
    ∀ᵐ x, ∃ (Z : Matrix (Occupation (Fin n × Fin N) × Occupation (Fin n × Fin N))
      (Occupation (Fin n × Fin N) × Occupation (Fin n × Fin N)) ℂ)
      (G : OscillatorKernel (Fin n × Fin N) → OscillatorKernel (Fin n × Fin N)),
      IsTraceClass Z ∧ IsPosOp Z ∧ IsTraceClassChannel G ∧
      tensorApply (P x) (multimodeSqueezedProbe r hr.le hr').coefficients =
        tensorApply (G ∘ stackChannel (fun _ => A)) Z := by
  have hAt : ∀ᵐ x : Fin n → Fin K → ℝ, ∀ i, ∃ (p : ℝ)
      (σ : State (Occupation (Fin N) × Occupation (Fin N)))
      (G : OscillatorKernel (Fin N) → OscillatorKernel (Fin N)),
      0 ≤ p ∧ IsTraceClassChannel G ∧
        tensorApply (R (x i)) (multimodeSqueezedProbe r hr.le hr').coefficients =
        (p : ℂ) • tensorApply G (tensorApply A σ.coefficients) := by
    apply ae_all_iff.mpr
    intro i
    have hEval : Measure.QuasiMeasurePreserving (Function.eval i)
        (volume : Measure (Fin n → Fin K → ℝ)) (volume : Measure (Fin K → ℝ)) := by
      rw [volume_pi]
      exact Measure.quasiMeasurePreserving_eval _ _
    exact hEval.ae hSingle
  filter_upwards [instrument_block_probe_tensor hR hP hr hr',hAt] with x hTensor hx
  choose p σ G hp hG hEq using hx
  let U (i : Fin n) := (p i : ℂ) • (σ i).coefficients
  have hU (i : Fin n) : IsTraceClass (U i) := traceClass_scalar _ (σ i).density.1
  have hUp (i : Fin n) : IsPosOp (U i) := posOp_real_smul _ (hp i) (σ i).density.2.1
  let T (i : Fin n) := G i ∘ A
  have hT (i : Fin n) : IsTraceClassChannel (T i) := traceClassChannel_comp hA (hG i)
  let Z := stackJoint U
  refine ⟨Z,stackChannel G,stackJoint_traceClass hU,stackJoint_positive hUp,stackChannel_isChannel hG,?_⟩
  have hA0 : IsTraceClassChannel (stackChannel (fun _ : Fin n => A)) :=
    stackChannel_isChannel (fun _ => hA)
  have hL (i : Fin n) : IsTraceClass (tensorApply A (U i)) :=
    (traceClassChannel_tensor_countable hA).1 _ (hU i)
  have hComp (V : Matrix (Occupation (Fin n × Fin N) × Occupation (Fin n × Fin N))
      (Occupation (Fin n × Fin N) × Occupation (Fin n × Fin N)) ℂ) :
      tensorApply (stackChannel G ∘ stackChannel (fun _ => A)) V =
        tensorApply (stackChannel G) (tensorApply (stackChannel (fun _ => A)) V) := rfl
  rw [hComp,tensorApply_stackJoint (fun _ => hA) hU,tensorApply_stackJoint hG hL]
  ext b c
  rw [hTensor]
  apply Finset.prod_congr rfl
  intro i _
  have hI := hEq i
  change _ = tensorApply (G i) (tensorApply A (U i)) (stackPairEquiv n N b i) (stackPairEquiv n N c i)
  rw [show U i = (p i : ℂ) • (σ i).coefficients from rfl,
    tensorApply_channel_smul hA _ (σ i).density.1,
    tensorApply_channel_smul (hG i) _ ((traceClassChannel_tensor_countable hA).1 _ (σ i).density.1)]
  exact congrFun (congrFun hI (stackPairEquiv n N b i)) (stackPairEquiv n N c i)

end GaussRepeaterNoGo.BranchVerification

namespace GaussRepeaterNoGo.BranchVerification
/-- A block code admits pointwise pure-loss reconstructions with a diagonal
logical filter. The contexts that depend on the record may be chosen separately
at each record. -/
def BlockLogicalFactorization {N K : ℕ}
    (R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (A : OscillatorKernel (Fin N) → OscillatorKernel (Fin N)) : Prop :=
  ∀ n d, 0 < d →
    ∀ (E : Matrix (Fin d) (Fin d) ℂ → OscillatorKernel (Fin n × Fin N))
      (P : (Fin n → Fin K → ℝ) →
        OscillatorKernel (Fin n × Fin N) → OscillatorKernel (Fin n × Fin N))
      (D : (Fin n → Fin K → ℝ) →
        OscillatorKernel (Fin n × Fin N) → Matrix (Fin d) (Fin d) ℂ),
      IsTraceClassChannel E → IsTensorPowerInstr R n P → (∀ x, IsTraceClassChannel (D x)) →
      ∃ Q : (Fin n → Fin 0 → ℝ) →
          OscillatorKernel (Fin n × Fin N) → OscillatorKernel (Fin n × Fin N),
        IsTensorPowerInstr (fun _ : Fin 0 → ℝ => A) n Q ∧
        (∀ᵐ x, ∃ (w : Fin d → ℝ)
            (F : Matrix (Fin d) (Fin d) ℂ → OscillatorKernel (Fin n × Fin N))
            (G : OscillatorKernel (Fin n × Fin N) → Matrix (Fin d) (Fin d) ℂ),
          IsTraceClassChannel F ∧ IsTraceClassChannel G ∧ (∀ i, 0 ≤ w i) ∧
          (∑ i, (w i)^2) = (∑' b, (P x (E ((((d : ℝ)⁻¹ : ℝ) : ℂ) • 1)) b b).re) * (d : ℝ) ∧
          entFidelity (fun X => D x (P x (E X))) =
            entFidelity (fun X => G (Q 0 (F (fun i j => (w i : ℂ) * (w j : ℂ) * X i j)))))


end GaussRepeaterNoGo.BranchVerification

open Matrix MeasureTheory
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsTraceClass IsTraceClassChannel tensorApply)

namespace GaussRepeaterNoGo.BranchVerification

theorem logical_code_factor_from_prefilter {d : ℕ} {B O : Type}
    [Countable B] [Countable O] [Nonempty B]
    (J : Matrix (Fin d × B) (Fin d × B) ℂ) (hJ : IsTraceClass J) (hp : IsPosOp J)
    (L : Matrix B B ℂ → Matrix B B ℂ) (hL : IsTraceClassChannel L)
    (G : Matrix B B ℂ → Matrix O O ℂ) (hG : IsTraceClassChannel G)
    (D : Matrix O O ℂ → Matrix (Fin d) (Fin d) ℂ) (hD : IsTraceClassChannel D)
    (Λ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ)
    (hΛ : Λ = D ∘ G ∘ L ∘ recoverChoiCorner (fun _ => 1) J) :
    ∃ (w : Fin d → ℝ) (F : Matrix (Fin d) (Fin d) ℂ → Matrix B B ℂ)
      (G' : Matrix B B ℂ → Matrix (Fin d) (Fin d) ℂ),
      IsTraceClassChannel F ∧ IsTraceClassChannel G' ∧ (∀ i, 0 ≤ w i) ∧
        (∑ i, (w i)^2) = realTrace J ∧
        entFidelity Λ = entFidelity (fun X => G' (L (F (fun i j => (w i : ℂ) * (w j : ℂ) * X i j)))) := by
  classical
  obtain ⟨w,U,F,hw,hU,hU',hF,hTr,hEq⟩ := logicalChoi_diagonalize J hJ hp
  let G' := (fun X => Uᴴ * X * U) ∘ D ∘ G
  have hUch : IsTraceClassChannel (fun X => Uᴴ * X * U) := by
    have h := finite_unitary_conjugation_channel Uᴴ (by rwa [Matrix.conjTranspose_conjTranspose])
    simpa only [Matrix.conjTranspose_conjTranspose] using h
  have hG' : IsTraceClassChannel G' := traceClassChannel_comp
    (traceClassChannel_comp hG hD) hUch
  refine ⟨w,F,G',hF,hG',hw,hTr,?_⟩
  let T := D ∘ G ∘ L
  have hT := traceClassChannel_comp (traceClassChannel_comp hL hG) hD
  let e (K : Type) : Fin d × K ≃ K × Fin d := Equiv.prodComm _ _
  let J' : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    (tensorApply T (J.submatrix (e B).symm (e B).symm)).submatrix (e (Fin d)) (e (Fin d))
  have hM := channel_amplification_preserves_positive_trace hT
    (traceClass_corner hJ _ _ (e B).symm.injective (e B).symm.injective)
    (posSemidef_finite_quad ((finite_quad_posSemidef hp).submatrix (e B).symm))
  have hp' : J'.PosSemidef := (finite_quad_posSemidef hM.2.1).submatrix (e (Fin d))
  have hRec : recoverChoiCorner (fun _ => 1) J' = Λ := by
    rw [hΛ]
    funext X
    exact recoverChoiCorner_channel_factor _ J hJ T hT X
  have he := entFidelity_choi_unitary_basis J' hp' (fun _ => 1) U hU
  rw [hRec] at he
  rw [← he]
  congr 1
  funext X
  have hΛ' (Y : Matrix (Fin d) (Fin d) ℂ) : Λ Y = T (recoverChoiCorner (fun _ => 1) J Y) :=
    congrFun hΛ Y
  rw [hΛ',hEq]
  rfl

end GaussRepeaterNoGo.BranchVerification

open scoped ComplexOrder
open Matrix MeasureTheory
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass State IsTraceClassChannel tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel)

namespace GaussRepeaterNoGo.BranchVerification

private theorem finite_map_sum {I J K : Type}
    {T : Matrix I I ℂ → Matrix J J ℂ} (hT : IsTraceClassChannel T)
    (s : Finset K) (M : K → Matrix I I ℂ) (hM : ∀ j ∈ s, IsTraceClass (M j)) :
    T (∑ j ∈ s, M j) = ∑ j ∈ s, T (M j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hT.2.2.1 0 0 traceClass_zero
  | @insert b s hb ih =>
    have ht := fun i hi => hM i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hb,Finset.sum_insert hb,hT.2.1 _ _ (hM _ (Finset.mem_insert_self _ _))
      (traceClass_sum _ _ ht),ih ht]

private theorem encodedBell_slices {d : ℕ} {B : Type}
    (E : Matrix (Fin d) (Fin d) ℂ → Matrix B B ℂ) (hE : IsTraceClassChannel E)
    (i j : Fin d) :
    (fun b c => tensorApply E (bellMatrix d) (b,i) (c,j) : Matrix B B ℂ) =
      (((d : ℝ)⁻¹ : ℝ) : ℂ) • E (Matrix.single i j 1) := by
  change E (fun b c => bellMatrix d (b,i) (c,j)) = _
  rw [bellMatrix_slice,hE.2.2.1 _ _ (finite_matrix_traceClass _)]

private theorem encodedBell_trace {d : ℕ} {Ω B O : Type} [MeasureSpace Ω] [Countable O]
    (E : Matrix (Fin d) (Fin d) ℂ → Matrix B B ℂ) (hE : IsTraceClassChannel E)
    {P : Ω → Matrix B B ℂ → Matrix O O ℂ} (hP : IsInstrument P) (hd : 0 < d) :
    ∀ᵐ x, realTrace (tensorApply (P x) (tensorApply E (bellMatrix d))) = realTrace (P x (E (logicalMixed d))) := by
  let X := tensorApply E (bellMatrix d)
  let M (i : Fin d) := (((d : ℝ)⁻¹ : ℝ) : ℂ) • Matrix.single i i (1 : ℂ)
  have hMixed : logicalMixed d = ∑ i, M i := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [logicalMixed,M,Matrix.sum_apply,Matrix.one_apply,Matrix.single_apply,Finset.sum_ite_eq']
    · have he (a : Fin d) : ¬ (a = i ∧ a = j) := fun ha => h (ha.1.symm.trans ha.2)
      simp [logicalMixed,M,Matrix.sum_apply,Matrix.one_apply,Matrix.single_apply,h,he]
  let q := (d : ℝ)⁻¹
  have hA (i : Fin d) : (fun b c => X (b,i) (c,i) : Matrix B B ℂ) = E (M i) := by
    rw [hE.2.2.1 _ _ (finite_matrix_traceClass _)]
    exact encodedBell_slices E hE i i
  have htr : ∀ᵐ x, IsTraceClass (tensorApply (P x) X) :=
    (instrument_finite_amplification hP).traceClass X
      ((hE.2.2.2 d ⟨bellMatrix d,bellMatrix_density d hd⟩).1)
  have hS : ∀ᵐ x, ∀ i, IsTraceClass (P x (E (M i))) :=
    ae_all_iff.mpr fun i => hP.traceClass _ (hE.1 _ (finite_matrix_traceClass _))
  filter_upwards [instrument_ae_sum_of_traceClass hP Finset.univ (E ∘ M)
    (fun i _ => hE.1 _ (finite_matrix_traceClass _)),htr,hS] with x hx htr hS
  change P x (∑ i, E (M i)) = ∑ i, P x (E (M i)) at hx
  rw [hMixed,finite_map_sum hE _ _ (fun _ _ => finite_matrix_traceClass _),hx]
  let f := Equiv.prodComm (Fin d) O
  let a (p : Fin d × O) := (tensorApply (P x) X (p.2,p.1) (p.2,p.1)).re
  have hD : Summable a := f.summable_iff.mpr (sum_reDiag htr)
  have htr' : realTrace (tensorApply (P x) X) = ∑ i : Fin d, ∑' o : O, (P x (E (M i)) o o).re := by
    calc
      _ = ∑' p : Fin d × O, a p := (f.tsum_eq _).symm
      _ = ∑' i : Fin d, ∑' o : O, a (i,o) := hD.tsum_prod
      _ = ∑ i : Fin d, ∑' o : O, a (i,o) := tsum_fintype _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        apply tsum_congr
        intro o
        change (P x (fun b c => X (b,i) (c,i)) o o).re = _
        rw [hA i]
  rw [show tensorApply E (bellMatrix d) = X from rfl,htr']
  change (∑ i : Fin d, ∑' o : O, (P x (E (M i)) o o).re) = ∑' o : O, ((∑ i, P x (E (M i))) o o).re
  simp only [Matrix.sum_apply,Complex.re_sum]
  exact (Summable.tsum_finsetSum (fun i _ => sum_reDiag (hS i))).symm

theorem block_logical_factorization_of_factored_probe {N K : ℕ}
    (R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (hR : IsInstrument R) (A : OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (hA : IsTraceClassChannel A) {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hSingle : ∀ᵐ x, ∃ (p : ℝ) (σ : State (Occupation (Fin N) × Occupation (Fin N)))
      (G : OscillatorKernel (Fin N) → OscillatorKernel (Fin N)),
      0 ≤ p ∧ IsTraceClassChannel G ∧
        tensorApply (R x) (multimodeSqueezedProbe r hr.le hr').coefficients =
          (p : ℂ) • tensorApply G (tensorApply A σ.coefficients)) :
    BlockLogicalFactorization R A := by
  classical
  intro n d hd E P D hE hP hD
  let B := Occupation (Fin n × Fin N)
  let L := stackChannel (fun _ : Fin n => A)
  have hL : IsTraceClassChannel L := stackChannel_isChannel (fun _ => hA)
  let Q (_ : Fin n → Fin 0 → ℝ) := L
  refine ⟨Q,recordless_channel_tensor_power_explicit n A hA,?_⟩
  let X := tensorApply E (bellMatrix d)
  have hX := hE.2.2.2 d ⟨bellMatrix d,bellMatrix_density d hd⟩
  obtain ⟨s,hs,hLim,hBand⟩ := logical_choi_cutoff_limits hP.1 hX
  let w : B → ℝ := multimodeSchmidtWeight r
  have hw : ∀ i, 0 < w i := multimodeSchmidtWeight_pos hr hr'
  have hLift := exact_logical_choi_from_weighted_preimage (B := B) hP.1 w hw X hX.1 hX.2.1 s hs hLim hBand
  have hProbe := block_probe_operator_factor hR hP A hA hr hr' hSingle
  have hBlock : ∀ᵐ x, ∀ i j : B, (fun u v => tensorApply (P x)
      (multimodeSqueezedProbe r hr.le hr').coefficients (u,i) (v,j) : Matrix B B ℂ) =
        ((w i : ℂ) * (w j : ℂ)) • P x (Matrix.single i j 1) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => instrument_multimode_choi_slice hP.1 hr hr' i j
  have hMaps : ∀ᵐ x, ∀ i j : Fin d,
      (fun b c => tensorApply (P x) X (b,i) (c,j) : Matrix B B ℂ) =
        (((d : ℝ)⁻¹ : ℝ) : ℂ) • P x (E (Matrix.single i j 1)) := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    filter_upwards [hP.1.map_smul (((d : ℝ)⁻¹ : ℝ) : ℂ) (E (Matrix.single i j 1))
      (hE.1 _ (finite_matrix_traceClass _))] with x h
    change P x (fun b c => X (b,i) (c,j)) = _
    rw [encodedBell_slices E hE,h]
  filter_upwards [hLift,hProbe,hBlock,hMaps,encodedBell_trace E hE hP.1 hd] with x hLift hProbe hBlock hMaps hTrace
  obtain ⟨Z,G,hZ,hZp,hG,hProbeEq⟩ := hProbe
  let T := G ∘ L
  have hT : IsTraceClassChannel T := traceClassChannel_comp hL hG
  obtain ⟨Y,hY,hYp,hEq⟩ := hLift Z T hZ hZp hT (fun i j => by rw [← hProbeEq]; exact hBlock i j)
  let e : Fin d × B ≃ B × Fin d := Equiv.prodComm _ _
  let Y' := Y.submatrix e e
  let J := (d : ℂ) • Y'
  have hY' : IsTraceClass Y' := traceClass_corner hY e e e.injective e.injective
  have hJ : IsTraceClass J := traceClass_scalar _ hY'
  have hJp : IsPosOp J := posOp_real_smul (d : ℝ) (Nat.cast_nonneg _)
    (posSemidef_finite_quad ((finite_quad_posSemidef hYp).submatrix e))
  have hMass : realTrace J = realTrace (P x (E (logicalMixed d))) * (d : ℝ) := by
    have hc := channel_amplification_preserves_positive_trace hT hY hYp
    have hR : realTrace Y' = realTrace Y := e.tsum_eq (fun p : B × Fin d => (Y p p).re)
    change realTrace (((d : ℝ) : ℂ) • Y') = _
    rw [realTrace_real_smul,hR,← hc.2.2,hEq,hTrace,mul_comm]
  have hUnfold (i j : Fin d) :
      T (fun b c => J (i,b) (j,c)) = P x (E (Matrix.single i j 1)) := by
    let U : Matrix B B ℂ := fun b c => Y (b,i) (c,j)
    have hU : IsTraceClass U := traceClass_corner hY _ _
      (fun _ _ h => congrArg Prod.fst h) (fun _ _ h => congrArg Prod.fst h)
    change T ((d : ℂ) • U) = _
    rw [hT.2.2.1 _ _ hU]
    have h : T U = _ := congrArg (fun M : Matrix (B × Fin d) (B × Fin d) ℂ =>
      (fun b c => M (b,i) (c,j) : Matrix B B ℂ)) hEq
    rw [h,hMaps,smul_smul,show (d : ℂ) = ((d : ℝ) : ℂ) by norm_num,← Complex.ofReal_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'),Complex.ofReal_one,one_smul]
  let Λ (V : Matrix (Fin d) (Fin d) ℂ) :=
    ∑ i, ∑ j, V i j • D x (P x (E (Matrix.single i j 1)))
  have hΛ : Λ = D x ∘ G ∘ L ∘ recoverChoiCorner (fun _ => 1) J := by
    funext V
    have h' := recoverChoiCorner_channel_factor (fun _ => 1) J hJ (D x ∘ T)
      (traceClassChannel_comp hT (hD x)) V
    change Λ V = (D x ∘ T) (recoverChoiCorner (fun _ => 1) J V)
    rw [← h']
    ext i j
    simp only [recoverChoiCorner,Complex.ofReal_one,mul_one,inv_one,one_mul,Λ,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,Function.comp_apply]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    rw [← hUnfold k l]
    rfl
  have hVal : entFidelity Λ = entFidelity (fun X => D x (P x (E X))) := by
    unfold entFidelity
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    suffices h : Λ (Matrix.single i j 1) = D x (P x (E (Matrix.single i j 1))) by rw [h]
    simp only [Λ,Matrix.single_apply,ite_smul,one_smul,zero_smul]
    have hh (k : Fin d) : (∑ l, if i = k ∧ j = l then D x (P x (E (Matrix.single k l 1))) else 0) =
        if i = k then D x (P x (E (Matrix.single k j 1))) else 0 := by
      by_cases hk : i = k <;> simp [hk]
    simp_rw [hh]
    simp
  obtain ⟨z,F,G',hF,hG',hz,htr,hFid⟩ :=
    logical_code_factor_from_prefilter J hJ hJp L hL G hG (D x) (hD x) Λ hΛ
  exact ⟨z,F,G',hF,hG',hz,htr.trans hMass,hVal.symm.trans hFid⟩

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ComplexOrder
open GaussEITomo (Omega IsSymplectic IsValidCov)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Support50.P14
  (OscillatorCovariance oscillatorCharacteristic)

namespace GaussRepeaterNoGo.BranchVerification

private theorem omegaGrouped_sq (n : ℕ) : groupOmega n * groupOmega n = -1 := by
  unfold groupOmega
  rw [Matrix.fromBlocks_multiply]
  ext a b
  cases a <;> cases b <;> simp [Matrix.one_apply]

theorem grouped_symplectic_inverse {n : ℕ} (S : Matrix (GroupPhase n) (GroupPhase n) ℝ)
    (hS : S * groupOmega n * S.transpose = groupOmega n) :
    ∃ R, S*R = 1 ∧ R*S = 1 ∧ S.transpose * groupOmega n * S = groupOmega n ∧
      R * groupOmega n * R.transpose = groupOmega n := by
  let Ω := groupOmega n
  let R := -(Ω * S.transpose * Ω)
  have hΩ : Ω * Ω = -1 := omegaGrouped_sq n
  have hSR : S*R = 1 := by
    calc
      _ = -(S * Ω * S.transpose * Ω) := by unfold R; noncomm_ring
      _ = _ := by rw [hS,hΩ,neg_neg]
  have hRS : R*S = 1 := mul_eq_one_comm.mp hSR
  have hSt : S.transpose * Ω * S = Ω := by
    have he := congrArg (fun M : Matrix (GroupPhase n) (GroupPhase n) ℝ => Ω * M) hRS
    change Ω * (-(Ω * S.transpose * Ω) * S) = Ω * 1 at he
    calc
      _ = -(Ω * Ω) * (S.transpose * Ω * S) := by rw [hΩ,neg_neg,one_mul]
      _ = Ω * (-(Ω * S.transpose * Ω) * S) := by noncomm_ring
      _ = _ := by simpa only [mul_one] using he
  refine ⟨R,hSR,hRS,hSt,?_⟩
  calc
    _ = R * (S * Ω * S.transpose) * R.transpose := by rw [hS]
    _ = (R*S) * Ω * (R*S).transpose := by rw [Matrix.transpose_mul]; noncomm_ring
    _ = _ := by simp [hRS,Ω]

theorem grouped_symplectic_pure {n : ℕ} (S : Matrix (GroupPhase n) (GroupPhase n) ℝ)
    (hS : S * groupOmega n * S.transpose = groupOmega n) :
    ((1/2 : ℝ) • (S * S.transpose)).PosDef ∧
      ((1/2 : ℝ) • (S * S.transpose)) * groupOmega n * ((1/2 : ℝ) • (S * S.transpose)) =
        (1/4 : ℝ) • groupOmega n := by
  obtain ⟨R,hSR,_,hSt,_⟩ := grouped_symplectic_inverse S hS
  have hRi : R.transpose * S.transpose = 1 := by rw [← Matrix.transpose_mul,hSR,Matrix.transpose_one]
  have hi : Function.Injective S.transpose.mulVec := by
    intro x y h
    have he := congrArg (fun z => R.transpose *ᵥ z) h
    rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hRi,Matrix.one_mulVec,Matrix.one_mulVec] at he
  have hd : ((1/2 : ℝ) • (1 : Matrix (GroupPhase n) (GroupPhase n) ℝ)).PosDef := by
    rw [Matrix.smul_one_eq_diagonal]
    exact Matrix.PosDef.diagonal fun _ => by norm_num
  refine ⟨?_,?_⟩
  · simpa only [conjTranspose_eq_transpose_of_trivial,Matrix.transpose_transpose,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_one] using hd.conjTranspose_mul_mul_same hi
  · have hp : S * S.transpose * groupOmega n * (S * S.transpose) = groupOmega n := by
      calc
        _ = S * (S.transpose * groupOmega n * S) * S.transpose := by noncomm_ring
        _ = _ := hSt.symm ▸ hS
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [hp]
    norm_num

def groupedCoordinates {I : Type} {n : ℕ} (e : Fin n ≃ I) : GroupPhase n ≃ I × Fin 2 where
  toFun := Sum.elim (fun i => (e i,0)) (fun i => (e i,1))
  invFun a := if a.2 = 0 then Sum.inl (e.symm a.1) else Sum.inr (e.symm a.1)
  left_inv a := by cases a <;> simp
  right_inv := by
    rintro ⟨i,k⟩
    fin_cases k <;> simp

theorem omega_grouped_coordinates {I : Type} [DecidableEq I] {n : ℕ} (e : Fin n ≃ I) :
    (Omega I).submatrix (groupedCoordinates e) (groupedCoordinates e) = groupOmega n := by
  ext a b
  cases a <;> cases b <;>
    simp [Omega,groupOmega,groupedCoordinates,Matrix.one_apply] <;> split <;> simp_all

end GaussRepeaterNoGo.BranchVerification

open Matrix
open scoped ComplexOrder
open GaussEITomo (Omega IsSymplectic IsValidCov)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Support50.P14
  (OscillatorCovariance oscillatorCharacteristic)

namespace GaussRepeaterNoGo.BranchVerification

private theorem real_posSemidef_of_complexified {J : Type} [Fintype J]
    (V : Matrix J J ℝ) (hV : (cplx V).PosSemidef) : V.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_,?_⟩
  · apply Matrix.IsHermitian.ext
    intro i j
    have h := hV.isHermitian.apply i j
    exact_mod_cast (by simpa [cplx,Complex.star_def] using h :
      (V j i : ℂ) = (V i j : ℂ))
  · intro x
    have h := hV.dotProduct_mulVec_nonneg (fun i => (x i : ℂ))
    have hEq : star (fun i => (x i : ℂ)) ⬝ᵥ (cplx V *ᵥ fun i => (x i : ℂ)) =
        ((star x ⬝ᵥ (V *ᵥ x) : ℝ) : ℂ) := by
      simp [dotProduct,Matrix.mulVec,cplx,Pi.star_apply]
    rw [hEq] at h
    exact (RCLike.ofReal_nonneg (K := ℂ)).mp h

theorem gaussian_profile_realization {I : Type} [Fintype I] [DecidableEq I]
    (G : ∀ {n : ℕ}, State (Occupation (Fin n)) → (GroupPhase n → ℝ) →
      Matrix (GroupPhase n) (GroupPhase n) ℝ → Prop)
    (hPure : ∀ {n : ℕ} (U : Matrix (GroupPhase n) (GroupPhase n) ℝ), U.PosDef →
      U * groupOmega n * U = (1/4 : ℝ) • groupOmega n → ∃ τ, G τ 0 U)
    (hAdd : ∀ {n : ℕ} (τ : State (Occupation (Fin n))) (U : Matrix (GroupPhase n) (GroupPhase n) ℝ),
      G τ 0 U → ∀ (m : GroupPhase n → ℝ) (W : Matrix (GroupPhase n) (GroupPhase n) ℝ),
        (W-U).PosSemidef → ∃ σ, G σ m W)
    (hProfile : ∀ {n : ℕ} (σ : State (Occupation (Fin n))) (d : GroupPhase n → ℝ)
      (W : Matrix (GroupPhase n) (GroupPhase n) ℝ), G σ d W →
      ∀ z, oscillatorCharacteristic σ.coefficients z = gaussianWeylProfile
        (fun i j => 2 * W ((groupedCoordinates (Equiv.refl _)).symm i)
          ((groupedCoordinates (Equiv.refl _)).symm j))
        (d ∘ (groupedCoordinates (Equiv.refl _)).symm) z)
    (V : OscillatorCovariance I) (m : I × Fin 2 → ℝ)
    (S : OscillatorCovariance I) (hS : IsSymplectic S)
    (hD : (cplx V - cplx (S * S.transpose)).PosSemidef) :
    ∃ σ : State (Occupation I), ∀ z,
      oscillatorCharacteristic σ.coefficients z = gaussianWeylProfile V m z := by
  classical
  let n := Fintype.card I
  let e : Fin n ≃ I := (Fintype.equivFin I).symm
  let f := groupedCoordinates e
  let Q := S.submatrix f f
  let U := (1/2 : ℝ) • (Q * Q.transpose)
  let W := (1/2 : ℝ) • (V.submatrix f f)
  have hQ : Q * groupOmega n * Q.transpose = groupOmega n := by
    unfold Q
    rw [← omega_grouped_coordinates e,Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv (e₂ := f),
      Matrix.submatrix_mul_equiv (e₂ := f),hS]
  obtain ⟨hU,hUp⟩ := grouped_symplectic_pure Q hQ
  obtain ⟨τ,hτ⟩ := hPure U hU hUp
  have hV : (V - S * S.transpose).PosSemidef := by
    apply real_posSemidef_of_complexified
    convert hD using 1
    ext i j
    simp [cplx]
  have hW : (W-U).PosSemidef := by
    have hh := (hV.submatrix f).smul (by norm_num : 0 ≤ (1/2 : ℝ))
    convert hh using 1
    change (1/2 : ℝ) • V.submatrix f f - (1/2 : ℝ) • (Q * Q.transpose) =
      (1/2 : ℝ) • ((V - S * S.transpose).submatrix f f)
    rw [← smul_sub,Matrix.submatrix_sub]
    unfold Q
    rw [Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv (e₂ := f)]
    rfl
  obtain ⟨σ,hσ⟩ := hAdd τ U hτ (m ∘ f) W hW
  let g := occupationEquiv e.symm
  refine ⟨⟨σ.coefficients.submatrix g g,reindex_density σ.density g⟩,?_⟩
  intro z
  dsimp only
  rw [characteristic_reindex_modes e.symm,hProfile _ _ _ hσ]
  let b := Equiv.prodCongr e (Equiv.refl (Fin 2))
  have hf (a : Fin n × Fin 2) : f ((groupedCoordinates (Equiv.refl (Fin n))).symm a) = b a := by
    rcases a with ⟨i,k⟩
    fin_cases k <;> simp [f,b,groupedCoordinates]
  have h2 (x : ℝ) : 2 * ((1/2 : ℝ) * x) = x := by ring
  simp only [Function.comp_apply,W,Matrix.smul_apply,Matrix.submatrix_apply,smul_eq_mul,hf,h2]
  have hd : (m ∘ f) ∘ (groupedCoordinates (Equiv.refl (Fin n))).symm = m ∘ b := by
    funext i
    exact congrArg m (hf i)
  rw [hd]
  have hz : (fun a : Fin n × Fin 2 => z (e.symm.symm a.1,a.2)) = z ∘ b := by
    funext i
    rcases i with ⟨i,k⟩
    rfl
  rw [hz]
  unfold gaussianWeylProfile
  have hm : ((m ∘ b) ⬝ᵥ (z ∘ b)) = m ⬝ᵥ z := b.sum_comp (fun i => m i * z i)
  have hv : (z ∘ b) ⬝ᵥ ((fun i j => V (b i) (b j) : Matrix _ _ ℝ) *ᵥ (z ∘ b)) =
      z ⬝ᵥ (V *ᵥ z) := by
    simp only [dotProduct,Matrix.mulVec,Function.comp_apply]
    calc
      _ = ∑ i : Fin n × Fin 2, z (b i) * ∑ j : I × Fin 2, V (b i) j * z j :=
        Finset.sum_congr rfl fun i _ =>
          congrArg (fun a : ℝ => z (b i) * a) (b.sum_comp fun j => V (b i) j * z j)
      _ = _ := b.sum_comp (fun i : I × Fin 2 => z i * ∑ j : I × Fin 2, V i j * z j)
  rw [hm,hv]

end GaussRepeaterNoGo.BranchVerification


open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorCovariance)
open GaussEITomo (IsValidCov IsSymplectic)
open scoped Matrix ComplexConjugate ComplexOrder
open Matrix
open QAlgorithms.Papers.Independent.Support50.P14 (InterleavedQuadrature OscillatorCovariance)
open GaussEITomo (IsValidCov Omega)

namespace GaussRepeaterNoGo.BranchVerification

private theorem final_repeater_cplx_mul {m n o : Type} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n o ℝ) :
    cplx (A * B) = cplx A * cplx B :=
  Matrix.map_mul (f := Complex.ofRealHom)

private theorem final_repeater_cplx_apply {m n : Type} (X : Matrix m n ℝ) (i : m) (j : n) :
    cplx X i j = (X i j : ℂ) := rfl

end GaussRepeaterNoGo.BranchVerification

open scoped Matrix MatrixOrder ComplexOrder
open Matrix
open QAlgorithms.Papers.Independent.Support50.P14 (InterleavedQuadrature OscillatorCovariance)
open GaussEITomo (IsValidCov IsSymplectic Omega)

namespace GaussRepeaterNoGo.BranchVerification

private theorem final_repeater_dsum_mul {K : Type} [Semiring K] {A B : Type} [Fintype A] [Fintype B]
    (P Q : Matrix (A × Fin 2) (A × Fin 2) K) (R S : Matrix (B × Fin 2) (B × Fin 2) K) :
    dsum P R * dsum Q S = dsum (P*Q) (R*S) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, dsum]

private theorem final_repeater_dsum_transpose {K : Type} [Zero K] {A B : Type}
    (P : Matrix (A × Fin 2) (A × Fin 2) K) (Q : Matrix (B × Fin 2) (B × Fin 2) K) :
    (dsum P Q).transpose = dsum P.transpose Q.transpose := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i <;> rcases j <;> rfl

private theorem final_repeater_dsum_one {K : Type} [Zero K] [One K] {A B : Type}
    [DecidableEq A] [DecidableEq B] :
    dsum (1 : Matrix (A × Fin 2) (A × Fin 2) K) (1 : Matrix (B × Fin 2) (B × Fin 2) K) = 1 := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i <;> rcases j <;> simp [dsum, Matrix.one_apply, Prod.ext_iff]

private theorem final_repeater_omega_dsum {A B : Type} [DecidableEq A] [DecidableEq B] :
    Omega (A ⊕ B) = dsum (Omega A) (Omega B) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i <;> rcases j <;> simp [Omega, dsum]

private theorem final_repeater_omega_skew {B : Type} [DecidableEq B] :
    (Omega B).transpose = -Omega B := by
  ext ⟨i,k⟩ ⟨j,l⟩
  have hidx : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  rcases hidx k with rfl | rfl <;> rcases hidx l with rfl | rfl <;>
    by_cases h : i = j <;> simp [Omega, h, eq_comm]

private theorem final_repeater_omega_sq {B : Type} [Fintype B] [DecidableEq B] :
    Omega B * Omega B = -1 := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [Matrix.mul_apply]
  have hidx : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  rcases hidx k with rfl | rfl <;> rcases hidx l with rfl | rfl <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, Omega, Matrix.one_apply, Prod.ext_iff,
      ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq] <;> split_ifs <;> simp_all

private theorem final_repeater_posValid {I : Type} [Fintype I] [DecidableEq I]
    (V : OscillatorCovariance I) (hV : (cplx V - Complex.I • cplx (Omega I)).PosSemidef) :
    IsValidCov V := by
  have hHerm := hV.isHermitian
  have hVt : V.transpose = V := by
    ext i j
    have h := congrArg (fun M : Matrix (I × Fin 2) (I × Fin 2) ℂ => (M i j).re) hHerm
    simpa [Matrix.conjTranspose_apply, Complex.star_def, final_repeater_cplx_apply, Complex.mul_re] using h
  refine ⟨hVt, ?_⟩
  have h := hV.transpose
  have he : (cplx V - Complex.I • cplx (Omega I)).transpose =
      cplx V + Complex.I • cplx (Omega I) := by
    ext i j
    have h1 := congrArg (fun T : OscillatorCovariance I => T i j) hVt
    have h2 := congrArg (fun T : OscillatorCovariance I => T i j) (final_repeater_omega_skew (B := I))
    change V j i = V i j at h1
    change Omega I j i = -Omega I i j at h2
    simp [final_repeater_cplx_apply, h1, h2]
  rw [he] at h
  exact h

private theorem final_repeater_cplx_neg {m n : Type} (V : Matrix m n ℝ) :
    cplx (-V) = -cplx V := by
  ext i j
  simp [final_repeater_cplx_apply]

private theorem final_repeater_cplx_transpose {m n : Type} (V : Matrix m n ℝ) :
    cplx V.transpose = (cplx V)ᴴ := by
  ext i j
  simp [final_repeater_cplx_apply, Matrix.conjTranspose_apply, Complex.star_def]

private theorem final_repeater_cplx_one {m : Type} [DecidableEq m] :
    cplx (1 : Matrix m m ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [final_repeater_cplx_apply, Matrix.one_apply, h]

private theorem final_repeater_cplx_dsum {A B : Type}
    (P : Matrix (A × Fin 2) (A × Fin 2) ℝ) (Q : Matrix (B × Fin 2) (B × Fin 2) ℝ) :
    cplx (dsum P Q) = dsum (cplx P) (cplx Q) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i <;> rcases j <;> simp [dsum, final_repeater_cplx_apply]

private theorem final_repeater_cplx_scale {m n : Type} (c : ℝ) (V : Matrix m n ℝ) :
    cplx (c • V) = (c : ℂ) • cplx V := by
  ext i j
  simp [final_repeater_cplx_apply]

private theorem final_repeater_cplx_sub {m n : Type} (P Q : Matrix m n ℝ) :
    cplx (P-Q) = cplx P - cplx Q := by
  ext i j
  simp [final_repeater_cplx_apply]

private theorem final_repeater_dsum_pos {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (Q : Matrix (B × Fin 2) (B × Fin 2) ℂ) (hQ : Q.PosSemidef) :
    (dsum (0 : Matrix (A × Fin 2) (A × Fin 2) ℂ) Q).PosSemidef := by
  let J : Matrix ((A ⊕ B) × Fin 2) (B × Fin 2) ℂ := fun i j =>
    match i.1 with
    | .inl _ => 0
    | .inr b => (1 : Matrix (B × Fin 2) (B × Fin 2) ℂ) (b,i.2) j
  have hin (i : (A ⊕ B) × Fin 2) (j : B × Fin 2) :
      (J * Q) i j = match i.1 with | .inl _ => 0 | .inr b => Q (b,i.2) j := by
    obtain ⟨i,k⟩ := i
    rw [Matrix.mul_apply]
    rcases i <;> simp [J, Matrix.one_apply, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
  have h := hQ.mul_mul_conjTranspose_same J
  convert h using 1
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [Matrix.mul_apply]
  simp only [hin, Matrix.conjTranspose_apply]
  rcases i <;> rcases j <;>
    simp [J, dsum, Matrix.one_apply, mul_ite, apply_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

end GaussRepeaterNoGo.BranchVerification

namespace GaussRepeaterNoGo.BranchVerification

open QAlgorithms.Papers.Independent.Frontier30.P08 in
private theorem repeater_pure_witness {B : Type} [Fintype B] [DecidableEq B]
    (Δ : OscillatorCovariance B) (hΔ : IsValidCov Δ) :
    ∃ S : Matrix (B × Fin 2) (B × Fin 2) ℝ,
      IsSymplectic S ∧ (cplx Δ - cplx (S * S.transpose)).PosSemidef := by
  classical
  cases isEmpty_or_nonempty B
  · refine ⟨1, ?_, ?_⟩
    · unfold IsSymplectic
      simp
    · rw [show cplx Δ - cplx ((1 : OscillatorCovariance B) * (1 : OscillatorCovariance B).transpose) =
        0 from Subsingleton.elim _ _]
      exact Matrix.PosSemidef.zero
  · let n := Fintype.card B
    have hn : 0 < n := Fintype.card_pos
    let eB := Fintype.equivFin B
    let e := Equiv.prodCongr eB (Equiv.refl (Fin 2))
    let Δ₀ : Matrix (QuadratureIndex n) (QuadratureIndex n) ℝ := Δ.submatrix e.symm e.symm
    have hω : (Omega B).submatrix e.symm e.symm = interleavedSymplecticForm n := by
      ext ⟨i,k⟩ ⟨j,l⟩
      have hidx : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      rcases hidx k with rfl | rfl <;> rcases hidx l with rfl | rfl <;>
        simp [Omega, interleavedSymplecticForm, e, Matrix.submatrix_apply]
    have hΔ₀ : quantumCovariance Δ₀ := by
      have hh := hΔ.2.submatrix e.symm
      unfold quantumCovariance
      rw [← hω]
      exact hh
    have hΔ₀t : Δ₀.transpose = Δ₀ := by
      unfold Δ₀
      rw [Matrix.transpose_submatrix, hΔ.1]
    obtain ⟨_, ν, S₀, hν, hS₀, hD⟩ := (physicality_williamson n hn Δ₀ hΔ₀t).mp hΔ₀
    let S := S₀.submatrix e e
    have hω' : (interleavedSymplecticForm n).submatrix e e = Omega B := by
      rw [← hω]
      ext i j
      simp
    have heq : Δ₀.submatrix e e = Δ := by ext i j; simp [Δ₀]
    refine ⟨S, ?_, ?_⟩
    · unfold IsSymplectic S
      rw [← hω', Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv (e₂ := e),
        Matrix.submatrix_mul_equiv (e₂ := e), hS₀]
    · have hd : (diagonal fun i : QuadratureIndex n => ((ν i.1 - 1 : ℝ) : ℂ)).PosSemidef :=
        Matrix.PosSemidef.diagonal (fun i => (RCLike.ofReal_nonneg (K := ℂ)).mpr (sub_nonneg.mpr (hν i.1)))
      have hmat : diagonal (fun i : QuadratureIndex n => ((ν i.1 - 1 : ℝ) : ℂ)) =
          cplx (williamsonDiagonal ν) - 1 := by
        ext i j
        by_cases hh : i = j <;> simp [hh, williamsonDiagonal, final_repeater_cplx_apply, Matrix.one_apply]
      have hh0 :
          cplx S₀ * diagonal (fun i : QuadratureIndex n => ((ν i.1 - 1 : ℝ) : ℂ)) * (cplx S₀)ᴴ =
          cplx Δ₀ - cplx (S₀ * S₀.transpose) := by
        rw [hmat, ← final_repeater_cplx_one, ← final_repeater_cplx_sub (williamsonDiagonal ν) 1,
          ← final_repeater_cplx_transpose, ← final_repeater_cplx_mul S₀,
          ← final_repeater_cplx_mul, Matrix.mul_sub, Matrix.sub_mul, mul_one, ← hD,
          final_repeater_cplx_sub]
      have hp := (hd.mul_mul_conjTranspose_same (cplx S₀)).submatrix e
      rw [hh0] at hp
      convert hp using 1
      change cplx Δ - cplx (S * S.transpose) =
        cplx (Δ₀.submatrix e e) - cplx ((S₀ * S₀.transpose).submatrix e e)
      rw [heq, ← Matrix.submatrix_mul_equiv (e₂ := e), ← Matrix.transpose_submatrix]

end GaussRepeaterNoGo.BranchVerification


namespace GaussRepeaterNoGo

theorem _root_.solution (N s : ℕ) (γ : Fin (s + 2) → ℝ) (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1)
    (K : ℕ) (R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (hR : IsGaussianRepeaterChain N s γ K R)
    (A : OscillatorKernel (Fin N) → OscillatorKernel (Fin N)) (hA : IsPureLoss N (∏ k, γ k) A) :
  ∀ n d, 0 < d →
    ∀ (E : Matrix (Fin d) (Fin d) ℂ → OscillatorKernel (Fin n × Fin N))
      (P : (Fin n → Fin K → ℝ) →
        OscillatorKernel (Fin n × Fin N) → OscillatorKernel (Fin n × Fin N))
      (D : (Fin n → Fin K → ℝ) →
        OscillatorKernel (Fin n × Fin N) → Matrix (Fin d) (Fin d) ℂ),
      IsTraceClassChannel E → IsTensorPowerInstr R n P → (∀ x, IsTraceClassChannel (D x)) →
      ∃ Q : (Fin n → Fin 0 → ℝ) →
          OscillatorKernel (Fin n × Fin N) → OscillatorKernel (Fin n × Fin N),
        IsTensorPowerInstr (fun _ : Fin 0 → ℝ => A) n Q ∧
        (∀ᵐ x, ∃ (w : Fin d → ℝ)
            (F : Matrix (Fin d) (Fin d) ℂ → OscillatorKernel (Fin n × Fin N))
            (G : OscillatorKernel (Fin n × Fin N) → Matrix (Fin d) (Fin d) ℂ),
          IsTraceClassChannel F ∧ IsTraceClassChannel G ∧ (∀ i, 0 ≤ w i) ∧
          (∑ i, (w i)^2) = (∑' b, (P x (E ((((d : ℝ)⁻¹ : ℝ) : ℂ) • 1)) b b).re) * (d : ℝ) ∧
          entFidelity (fun X => D x (P x (E X))) =
            entFidelity (fun X => G (Q 0 (F (fun i j => (w i : ℂ) * (w j : ℂ) * X i j))))) := by
  classical
  have hW (I : Type) [Fintype I] : Nonempty (BranchVerification.WeylKernelAction I) := by
    refine BranchVerification.nonempty_weyl_kernel_action ?_ ?_ ?_
    · intro z u v
      exact (BosonicLearn.displacementMatrix_unitary z u v).1
    · intro u v
      exact (BosonicLearn.displacementMatrix_unitary 0 u v).2.1
    · intro a b u v
      exact (BosonicLearn.displacementMatrix_prod_mul a b u v).2
  have hC {I : Type} [Fintype I] (τ : State (Occupation I)) :
      Continuous (oscillatorCharacteristic τ.coefficients) := by
    apply BranchVerification.characteristic_continuity_relabel τ
    intro n θ
    have h := BosonicLearn.husimi_fourier θ
    exact BranchVerification.stateCharacteristicContinuous
      (BosonicLearn.husimiQ θ.coefficients) h.2.2.2.1 h.2.2.2.2
  have hZero := fun u v => (BosonicLearn.displacementMatrix_unitary 0 u v).2.1
  have hStar := fun z u v => (BosonicLearn.displacementMatrix_unitary z u v).1
  have hMul {n : ℕ} (a b : Fin n → ℂ) (u v : Occupation (Fin n)) :
      HasSum (fun w => BranchVerification.productDisplacement a u w *
        BranchVerification.productDisplacement b w v)
        (∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2) *
          QAlgorithms.Papers.Independent.Dependency50.P39.displacementMatrix
            (a j + b j) (u j) (v j)) := (BosonicLearn.displacementMatrix_prod_mul a b u v).2
  have hVar {I : Type} [Fintype I]
      {X : Matrix (Occupation I × Occupation (Fin N)) (Occupation I × Occupation (Fin N)) ℂ}
      (hX : BranchVerification.JointGaussianData X) (a : BranchVerification.JointQuadrature I (Fin N)) :
      0 < hX.covariance a a :=
    BranchVerification.joint_gaussian_variance_positive hStar hZero hMul hX a
  have hValid {I : Type} [Fintype I] [DecidableEq I]
      {X : Matrix (Occupation I × Occupation (Fin N)) (Occupation I × Occupation (Fin N)) ℂ}
      (hX : BranchVerification.JointGaussianData X) : GaussEITomo.IsValidCov hX.covariance :=
    ⟨hX.symmetric,BranchVerification.joint_gaussian_physical hStar hZero hMul hX⟩
  have hTwo : BranchVerification.StandardPairProbeLaw := by
    obtain ⟨τ,hτ,_,hχ⟩ := faithful_two_mode_squeezed_probe (1/2) (by norm_num) (by norm_num)
    have he : (BranchVerification.squeezedProbeState (1/2) (by norm_num) (by norm_num)).coefficients =
        τ.coefficients := by
      ext u v
      rw [hτ]
      change BranchVerification.squeezedProbeCoeff (1/2) u *
        star (BranchVerification.squeezedProbeCoeff (1/2) v) = _
      by_cases hu : u 0 = u 1 <;> by_cases hv : v 0 = v 1 <;>
        simp only [BranchVerification.squeezedProbeCoeff, hu, hv, and_self, if_true, if_false,
          and_false, false_and, mul_zero, zero_mul, star_zero, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      rw [pow_add]
      have hs : (Real.sqrt (1-(1/2 : ℝ)^2))^2 = 1-(1/2 : ℝ)^2 := Real.sq_sqrt (by norm_num)
      norm_cast
      simp only [← hu, ← hv]
      calc
        _ = (Real.sqrt (1-(1/2 : ℝ)^2))^2 * ((1/2 : ℝ)^(u 0) * (1/2 : ℝ)^(v 0)) := by ring
        _ = _ := by rw [hs]
    unfold BranchVerification.StandardPairProbeLaw
    rw [he]
    exact hχ
  let WN := (hW (Fin N)).some
  let WNN := (hW (Fin N ⊕ Fin N)).some
  let ρ := BranchVerification.multimodeSqueezedProbe (I := Fin N) (1/2) (by norm_num) (by norm_num)
  let V := BranchVerification.standardSqueezedCovariance (Fin N)
  have hV := BranchVerification.standardSqueezedCovariance_symmetric (Fin N)
  have hProfile := BranchVerification.standard_squeezed_probe_gaussian WNN (hW (Fin 2)).some hTwo
  have hInstr : IsInstrument R := by
    obtain ⟨L,M,K₁,K₂,hK,e,Inj,P₁,Tr,P₂,Out,he,hInj,hP₁,hTr,hP₂,hOut,hInstr,hDef⟩ := hR
    exact hInstr
  apply BranchVerification.block_logical_factorization_of_factored_probe R hInstr A hA.1
    (r := 1/2) (by norm_num) (by norm_num)
  rcases (Finset.prod_nonneg fun i _ => (hγ i).1).eq_or_lt with hz | hp
  · have hState (Z : OscillatorCovariance (Fin N)) (hZ : GaussEITomo.IsValidCov Z)
        (μ : Fin N × Fin 2 → ℝ) :
        ∃ τ : State (Occupation (Fin N)), ∀ z,
          oscillatorCharacteristic τ.coefficients z = BranchVerification.gaussianWeylProfile Z μ z := by
      obtain ⟨L,hL,hD⟩ := BranchVerification.repeater_pure_witness Z hZ
      have hProfile {n : ℕ} (σ : State (Occupation (Fin n))) (m : BranchVerification.GroupPhase n → ℝ)
          (S : Matrix (BranchVerification.GroupPhase n) (BranchVerification.GroupPhase n) ℝ)
          (hσ : BosonicLearn.IsGaussianState σ m S) (z : Fin n × Fin 2 → ℝ) :
          oscillatorCharacteristic σ.coefficients z = BranchVerification.gaussianWeylProfile
            (fun i j => 2 * S ((BranchVerification.groupedCoordinates (Equiv.refl _)).symm i)
              ((BranchVerification.groupedCoordinates (Equiv.refl _)).symm j))
            (m ∘ (BranchVerification.groupedCoordinates (Equiv.refl _)).symm) z := by
        let e (a : Fin n × Fin 2) : BranchVerification.GroupPhase n :=
          if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1
        let W : OscillatorCovariance (Fin n) := fun i j => 2 * S (e i) (e j)
        let d := m ∘ e
        have h := hσ.2 z
        change oscillatorCharacteristic σ.coefficients z =
          BranchVerification.gaussianWeylProfile W d z
        rw [h]
        unfold BranchVerification.gaussianWeylProfile
        congr 1
        have hv : QAlgorithms.Papers.Independent.Support50.P14.varianceForm W z = z ⬝ᵥ (W *ᵥ z) := by
          simp only [QAlgorithms.Papers.Independent.Support50.P14.varianceForm,
            dotProduct,Matrix.mulVec,Finset.mul_sum,mul_assoc]
        have hm : QAlgorithms.Papers.Independent.Support50.P14.meanForm d z = d ⬝ᵥ z := by
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        change ((-QAlgorithms.Papers.Independent.Support50.P14.varianceForm W z / 4 : ℝ) : ℂ) +
          Complex.I * ((QAlgorithms.Papers.Independent.Support50.P14.meanForm d z : ℝ) : ℂ) = _
        rw [hv,hm]
        push_cast
        ring
      exact BranchVerification.gaussian_profile_realization
        (fun {_} => BosonicLearn.IsGaussianState)
        (fun S hS hs => by
          obtain ⟨σ,hσ,_⟩ := BosonicResources.pure_covariance_realization S hS hs
          exact ⟨σ,hσ⟩)
        (fun σ S hs m W hW => BosonicLearn.gaussianState_exists_of_le σ 0 S hs m W hW) @hProfile Z μ L hL hD
    have ha := repeater_conditioned_probe_zero_cross_covariance γ hz.symm R hR ρ V hV 0 hProfile
    filter_upwards [ha] with x hx
    obtain ⟨p,τ,W,m,hp,hW,hKer,hCross,hτ⟩ := hx
    let X : BranchVerification.JointGaussianData (tensorApply (R x) ρ.coefficients) :=
      ⟨p,hp,τ,W,m,hW,hKer,hτ⟩
    have hValid : GaussEITomo.IsValidCov X.covariance :=
      ⟨X.symmetric,BranchVerification.joint_gaussian_physical hStar hZero hMul X⟩
    have hCut : BranchVerification.OwnershipBlockDiagonal
        ((Sum.elim (fun _ : Fin N => false) (fun _ : Fin N => true)) ∘ Prod.fst)
        (BranchVerification.receiverFirstSeed X.covariance) := by
      rintro ⟨i,a⟩ ⟨j,b⟩ hij
      rcases i with i | i <;> rcases j with j | j
      · exact (hij rfl).elim
      · exact (hCross j i b a).2
      · exact (hCross i j a b).1
      · exact (hij rfl).elim
    obtain ⟨σ,G,hG,hEq⟩ := BranchVerification.gaussian_product_branch_factor WN WNN
      (fun τ σ h => BosonicLearn.state_ext_characteristic τ σ h) hState X hValid hCut A hA.1
    exact ⟨p,σ,G,hp.le,hG,hEq⟩
  · filter_upwards [repeater_conditioned_probe_operator_factor γ hγ hp A hA R hR ρ V hV 0 hProfile] with x hx
    obtain ⟨p,σ,G,hp,hG,hEq⟩ := hx
    exact ⟨p,σ,G,hp.le,hG,hEq⟩

end GaussRepeaterNoGo
