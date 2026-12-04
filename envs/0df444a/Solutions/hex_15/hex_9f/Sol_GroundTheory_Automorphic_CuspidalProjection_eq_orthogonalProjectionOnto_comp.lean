-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalProjection.eq_orthogonalProjectionOnto_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:57:22.463636+00:00
-- url     : https://prove2.me/submissions/58b927a7-5118-4cf7-9d68-86c95fc5e6bc

import Mathlib
import Definitions.hex_a6.hex_8e.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Global
import Definitions.hex_2c.hex_0c.Def_GroundTheory_AutomorphicForms_TraceClass
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_c5.hex_0a.Def_GroundTheory_AutomorphicForms_CuspidalProjection_OrthogonalProjectionOntoCompSubtypeL
import Theorems.hex_bc.hex_9d.Thm_GroundTheory_Automorphic_CuspidalProjection_orthogonalProjectionOnto_comp_subtypeL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise InnerProductSpace ComplexConjugate NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalProjection
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (V : Submodule ℂ H) [CompleteSpace V]
namespace GroundTheory.Automorphic.CuspidalProjection
theorem _root_.solution (T : V →L[ℂ] V) :
    T = V.orthogonalProjectionOnto ∘L (V.subtypeL ∘L T) := by
  rw [← ContinuousLinearMap.comp_assoc, orthogonalProjectionOnto_comp_subtypeL,
    ContinuousLinearMap.id_comp]
end GroundTheory.Automorphic.CuspidalProjection
