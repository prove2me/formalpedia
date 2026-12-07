-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.Euler.prj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:11:38.524329+00:00
-- url     : https://prove2.me/submissions/93dca982-092a-4db7-bcf2-9b44941d8012

import Definitions.hex_15.hex_74.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HodgeTateFromSandwich
import Definitions.hex_62.hex_38.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FdEqZero
import Definitions.hex_7c.hex_c5.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerA
import Definitions.hex_e3.hex_0f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerB
import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
import Theorems.hex_3e.hex_38.Thm_GlobalTheory_ThK_Dbl_Euler_cut_cut
import Theorems.hex_cd.hex_ff.Thm_GlobalTheory_ThK_Dbl_Euler_mem_loc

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
theorem _root_.solution (g : UA σ Y.J) : prj v g ∈ locGrp σ Y v := mem_loc.2 (Subtype.ext (Units.ext (cut_cut (idem_sq v) _)))
end GlobalTheory.ThK.Dbl.Euler
