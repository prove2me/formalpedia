-- Prove2me | solution 1 for GlobalTheory.SgInf.AmpJ.adj_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:36:59.715258+00:00
-- url     : https://prove2.me/submissions/7d8df35a-6dd8-43a5-8f07-f3cfcc8a716c

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_74.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeEqAmpJAndBesselEqDoubleIntegral
import Theorems.hex_60.hex_47.Thm_GlobalTheory_SgInf_AmpJ_unit_of_mem
import Theorems.hex_66.hex_df.Thm_GlobalTheory_SgInf_AmpJ_uw_inv
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.AmpJ
variable {k r : ℕ}
namespace GlobalTheory.SgInf.AmpJ
theorem _root_.solution {Wq : Type*} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [CompleteSpace Wq]
    {z : Fin (2 * r + k + 1) → ℂ} {π : Mat k r → (Wq →L[ℂ] Wq)} (hπ : IsURepOn (UWset k r z) π)
    {h : Mat k r} (hh : h ∈ UWset k r z) : ContinuousLinearMap.adjoint (π h) = π h⁻¹ := by
  have hd := unit_of_mem hh.1
  have h1 : (π h).comp (π h⁻¹) = 1 := by
    rw [← hπ.1.2 h hh h⁻¹ (uw_inv hh), Matrix.mul_nonsing_inv _ hd, hπ.1.1]
  have h2 : (ContinuousLinearMap.adjoint (π h)).comp (π h) = 1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (π h)).1 (hπ.2.1 h hh)
  calc ContinuousLinearMap.adjoint (π h) = (ContinuousLinearMap.adjoint (π h)).comp ((π h).comp (π h⁻¹)) := by
        rw [h1]; rfl
    _ = π h⁻¹ := by rw [← ContinuousLinearMap.comp_assoc, h2]; rfl
end GlobalTheory.SgInf.AmpJ
