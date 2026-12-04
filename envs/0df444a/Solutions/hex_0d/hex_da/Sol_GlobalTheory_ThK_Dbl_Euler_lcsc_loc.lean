-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Euler.lcsc_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:26:09.917453+00:00
-- url     : https://prove2.me/submissions/ae384298-b080-4c54-833d-2e934386a0af

import Definitions.hex_15.hex_74.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HodgeTateFromSandwich
import Definitions.hex_62.hex_38.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FdEqZero
import Definitions.hex_7c.hex_c5.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerA
import Definitions.hex_e3.hex_0f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerB
import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
import Theorems.hex_71.hex_a5.Thm_GlobalTheory_ThK_Dbl_Euler_lcsc_UA
import Theorems.hex_69.hex_fd.Thm_GlobalTheory_ThK_Dbl_Euler_isClosed_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Euler
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
variable {Y : Spc F E n} {v : Pl F}
namespace GlobalTheory.ThK.Dbl.Euler
theorem _root_.solution (v : Pl F) : LocallyCompactSpace (locGrp σ Y v) ∧ SecondCountableTopology (locGrp σ Y v) := by
  obtain ⟨a1, a2, a3⟩ := lcsc_UA σ Y.J
  exact ⟨isClosed_loc.isClosedEmbedding_subtypeVal.locallyCompactSpace, IsEmbedding.subtypeVal.secondCountableTopology⟩
end GlobalTheory.ThK.Dbl.Euler
