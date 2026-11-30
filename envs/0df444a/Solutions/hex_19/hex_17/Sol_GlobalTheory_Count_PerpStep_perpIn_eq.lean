-- Prove2me | solution 1 for GlobalTheory.Count.PerpStep.perpIn_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T10:11:33.207429+00:00
-- url     : https://prove2.me/submissions/2a6ae507-e31d-4150-ad75-d8d23d279af7

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Theorems.hex_b8.hex_42.Thm_GlobalTheory_Count_PerpStep_mem_perp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.PerpStep
variable (I : AutInst) (x : I.GA)
namespace GlobalTheory.Count.PerpStep
theorem _root_.solution (S : Submodule (𝓞 I.E) (Fin I.n → I.E)) :
    perpIn I x S = perp I.J (lamX I x) S := by
  unfold perpIn
  rw [← Submodule.span_eq (perp I.J (lamX I x) S)]
  congr 1
  ext y
  exact (mem_perp _ _ _ y).symm
end GlobalTheory.Count.PerpStep
