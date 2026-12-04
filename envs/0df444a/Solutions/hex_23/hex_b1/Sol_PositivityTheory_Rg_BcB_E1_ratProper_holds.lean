-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.E1.ratProper_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:33:06.739109+00:00
-- url     : https://prove2.me/submissions/9c707adf-c2ab-416e-ab35-4b854fdf4423

import Definitions.hex_10.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ThetaBasic
import Definitions.hex_6f.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_SquareIntegrableCovers_SetLIntegralLeOfCover
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_c9.hex_e0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_AdmissibleLeHolds
import Theorems.hex_71.hex_54.Thm_PositivityTheory_Rg_BcB_E1_discrete_range
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_55.hex_7f.Thm_GlobalTheory_AutomorphicL2Unitary_finite_mem_compact
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.CuspRep.CuspidalL2GL PositivityTheory.Rg.BcB.D1
open GroundTheory.Automorphic.Reduction
open scoped ENNReal Pointwise
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E1
namespace PositivityTheory.Rg.BcB.E1
theorem _root_.solution : RatProper := by
  intro E _ _ _ n
  have hi : Function.Injective (ratGL E n) := fun a b h => Units.ext <| Matrix.ext fun i j =>
    AdeleRing.algebraMap_injective (𝓞 E) E (congrArg (fun g : GA E n => g.val i j) h)
  have := discrete_range E n
  refine ⟨hi, (MonoidHom.ofInjective hi).injective.countable, fun C hC => ?_⟩
  exact (GlobalTheory.AutomorphicL2Unitary.finite_mem_compact (Γ := (ratGL E n).range) hC).preimage
    (f := MonoidHom.ofInjective hi) (MonoidHom.ofInjective hi).injective.injOn
end PositivityTheory.Rg.BcB.E1
