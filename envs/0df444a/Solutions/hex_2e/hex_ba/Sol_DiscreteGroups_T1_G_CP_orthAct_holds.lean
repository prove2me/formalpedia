-- Prove2me | solution 1 for DiscreteGroups.T1.G.CP.orthAct_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:43:13.039022+00:00
-- url     : https://prove2.me/submissions/2141fd48-34df-4e68-870a-d6c0727df506

import Definitions.hex_63.hex_49.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CuspPairB
import Definitions.hex_71.hex_82.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosT
import Definitions.hex_39.hex_fd.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_IntegrableOfBd
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_b7.hex_a2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_CuspRapidDecayGL_CuspRapidDecaySiegelGL
import Definitions.hex_97.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_LieInvariants_InvariantOfLieOneLEqZero
import Definitions.hex_f0.hex_f7.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CuspPairD
import Theorems.hex_49.hex_22.Thm_DiscreteGroups_T1_G_CP_pairBd_holds
import Theorems.hex_fb.hex_10.Thm_DiscreteGroups_T1_G_orthAct_of
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_bf.hex_bf.Thm_PositivityTheory_Rg_HF_GL_automorphicFormsFiniteGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField Matrix MeasureTheory Set
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open scoped ENNReal Pointwise
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G DiscreteGroups.T1.G.CP
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace DiscreteGroups.T1.G.CP
theorem _root_.solution : OrthAct := orthAct_of PositivityTheory.Rg.HF.GL.automorphicFormsFiniteGL pairBd_holds
end DiscreteGroups.T1.G.CP
