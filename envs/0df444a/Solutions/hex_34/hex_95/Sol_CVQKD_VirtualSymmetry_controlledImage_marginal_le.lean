-- Prove2me | solution 1 for CVQKD.VirtualSymmetry.controlledImage_marginal_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:16:13.359078+00:00
-- url     : https://prove2.me/submissions/cdb3e3b9-8f18-4904-a7f3-24e853c0ca40

import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_5c.hex_c9.Def_CVQKD_VirtualSymmetry_ControlledTransport
import Definitions.hex_fc.hex_ea.Def_CVQKD_VirtualSymmetry_ControlledTransportMarginal
import Definitions.hex_fc.hex_56.Def_CVQKD_VirtualSymmetry_GaussianReference
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_d2.hex_76.Thm_CVQKD_TraceClass_HermitianTC_densityIntegral_comp
import Theorems.hex_4d.hex_51.Thm_CVQKD_TraceClass_HermitianTC_densityIntegral_finset_sum
import Theorems.hex_4d.hex_25.Thm_CVQKD_VirtualSymmetry_densityIntegral_recordAction_first
import Theorems.hex_f8.hex_eb.Thm_CVQKD_VirtualSymmetry_sum_controlledBranch

noncomputable section

section
/-! The genuine continuous X marginal after controlled flag transport.
The proof changes both honest records on each flag, transports the operator
order through positive finite-input maps, and uses isotropy of the Gaussian
reference. Individual reference blocks are never normalized. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure TopologicalSpace
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Invariant ContinuousLinearMap
variable {I J E : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

omit [DecidableEq I] [SeparableSpace E] in
private theorem controlledBranchField_positive (n : ℕ) (U : J → ModeUnitary n)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (hΦ : ∀ T, Positive T → Positive (Φ T))
    {f : Outcome n × Outcome n → FiniteReference (I := I)}
    (hp : ∀ᵐ z ∂volume.prod volume, Positive (f z)) (j : J) :
    ∀ᵐ z ∂volume.prod volume, Positive (controlledBranchField n U Φ f j z) :=
  ((recordAction_measurePreserving n (U j)).quasiMeasurePreserving.ae hp).mono
    (fun _ h => controlledBranch_positive Φ hΦ j h)

/-- Exact branch marginal: changing X leaves only the transformed Y record
inside the complete finite-source integral. -/
private theorem controlledBranchField_marginal (n : ℕ) (U : J → ModeUnitary n)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (hΦ : ∀ T, Positive T → Positive (Φ T))
    (f : Outcome n × Outcome n → FiniteReference (I := I)) (j : J) (y : Outcome n)
    (hi : Integrable (fun x => f (x, outcomeAction n (U j) y)) volume)
    (hp : ∀ᵐ x ∂volume, Positive (f (x, outcomeAction n (U j) y))) :
    densityIntegral (fun x => controlledBranchField n U Φ f j (x,y)) volume =
      controlledBranch Φ j (∫ x, f (x, outcomeAction n (U j) y) ∂volume) := by
  change densityIntegral (fun x => (fun z => controlledBranch Φ j (f z))
    (recordAction n (U j) (x,y))) volume = _
  exact (densityIntegral_recordAction_first (E := E) n (U j)
    (fun z => controlledBranch Φ j (f z)) y).trans
      (densityIntegral_comp (controlledBranch Φ j) hi
        (hp.mono fun _ h => controlledBranch_positive Φ hΦ j h))
end CVQKD.VirtualSymmetry
end

/-! The genuine continuous X marginal after controlled flag transport.
The proof changes both honest records on each flag, transports the operator
order through positive finite-input maps, and uses isotropy of the Gaussian
reference. Individual reference blocks are never normalized. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure TopologicalSpace
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Invariant ContinuousLinearMap
variable {I J E : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
set_option maxHeartbeats 800000

theorem solution (n : ℕ) (U : J → ModeUnitary n)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (hΦ : ∀ T, Positive T → Positive (Φ T))
    (hc : ∀ T, FlagDiagonal (toTC (Φ T)))
    {w : Outcome n × Outcome n → FiniteReference (I := I)}
    (hw : Integrable w (volume.prod volume)) (hp : ∀ᵐ z ∂volume.prod volume, Positive (w z))
    (r : Outcome n → FiniteReference (I := I))
    (hr : ∀ j y, r (outcomeAction n (U j) y) = r y) (d : ℝ)
    (hd : ∀ᵐ y ∂volume, operator (∫ x, w (x,y) ∂volume) ≤ d • operator (r y)) :
    ∀ᵐ y ∂volume, operator (densityIntegral (fun x => controlledImage n U Φ w (x,y)) volume) ≤
      d • operator (discardedMap Φ (r y)) := by
  have hpbase : ∀ᵐ y ∂volume, ∀ᵐ x ∂volume, Positive (w (x,y)) :=
    Measure.ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae hp)
  have hbase : ∀ᵐ y ∂volume,
      Integrable (fun x => w (x,y)) volume ∧
      (∀ᵐ x ∂volume, Positive (w (x,y))) ∧
      operator (∫ x, w (x,y) ∂volume) ≤ d • operator (r y) := by
    filter_upwards [hw.prod_left_ae, hpbase, hd] with y hy hpy hdy
    exact ⟨hy, hpy, hdy⟩
  have hrot := ae_all_iff.mpr (fun j : J =>
    (outcomeAction_measurePreserving n (U j)).quasiMeasurePreserving.ae hbase)
  have hbi : ∀ j : J, ∀ᵐ y ∂volume,
      Integrable (fun x => controlledBranchField n U Φ w j (x,y)) volume :=
    fun j => (controlledBranchField_integrable n U Φ hw j).prod_left_ae
  have hbp : ∀ j : J, ∀ᵐ y ∂volume,
      ∀ᵐ x ∂volume, Positive (controlledBranchField n U Φ w j (x,y)) := fun j =>
    Measure.ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae
      (controlledBranchField_positive n U Φ hΦ hp j))
  filter_upwards [hrot, ae_all_iff.mpr hbi, ae_all_iff.mpr hbp] with y hy hiy hpy
  have hsum : densityIntegral (fun x => controlledImage n U Φ w (x,y)) volume =
      ∑ j, densityIntegral (fun x => controlledBranchField n U Φ w j (x,y)) volume := by
    simp_rw [controlledImage_eq_sum]
    exact densityIntegral_finset_sum Finset.univ
      (fun j x => controlledBranchField n U Φ w j (x,y)) (fun j _ => hiy j) (fun j _ => hpy j)
  rw [hsum, _root_.map_sum]
  calc
    _ ≤ ∑ j, d • operator (controlledBranch Φ j (r y)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [controlledBranchField_marginal n U Φ hΦ w j y (hy j).1 (hy j).2.1]
      have ho : operator (∫ x, w (x, outcomeAction n (U j) y) ∂volume) ≤
          operator (d • r (outcomeAction n (U j) y)) := by
        simpa only [map_smul] using (hy j).2.2
      have hmap := positiveMap_operator_mono (controlledBranch Φ j).toLinearMap
        (fun _ h => controlledBranch_positive Φ hΦ j h) ho
      simpa only [coe_coe, map_smul, hr j y] using hmap
    _ = _ := by
      rw [← Finset.smul_sum, ← _root_.map_sum, sum_controlledBranch Φ hc]
