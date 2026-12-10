-- Prove2me | solution 1 for GlobalTheory.BigOn.SplitRows.base_links_of_split_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T09:48:52.531667+00:00
-- url     : https://prove2.me/submissions/2ea57e7e-a247-4122-87f0-2e14d14a4342

import Definitions.hex_1d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitRowsUniformLinksRank
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_4e.hex_17.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_Realised
import Definitions.hex_a2.hex_28.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SplitLiftsBijectiveBase
import Theorems.hex_62.hex_46.Thm_GlobalTheory_BigOn_SplitRows_split_lifts_bijective_of_split_data
import Theorems.hex_46.hex_4d.Thm_GlobalTheory_BigOn_SplitRows_rat_theta_of_split_data
import Theorems.hex_ba.hex_ad.Thm_GlobalTheory_BigOn_SplitRows_level_proviso_of_split_data
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies
open GlobalTheory GlobalTheory.BigOn GlobalTheory.BigOn.SplitRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ}
namespace GlobalTheory.BigOn.SplitRows
theorem _root_.solution (p : PtAt ex Csz) (h : p.PointConditions') : BaseLinks (R2 p) (F2 p) :=
  ⟨_root_.GlobalTheory.BigOn.SplitRows.split_lifts_bijective_of_split_data p h, _root_.GlobalTheory.BigOn.SplitRows.rat_theta_of_split_data p h, _root_.GlobalTheory.BigOn.SplitRows.level_proviso_of_split_data p h⟩
end GlobalTheory.BigOn.SplitRows
