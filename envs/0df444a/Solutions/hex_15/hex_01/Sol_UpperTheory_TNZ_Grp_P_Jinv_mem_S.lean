-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.P_Jinv.mem_S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T10:26:24.438304+00:00
-- url     : https://prove2.me/submissions/0c59d884-f6af-46a7-b988-9cae911ae269

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_5e.hex_3d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PJinv
import Theorems.hex_de.hex_d6.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_fe
import Theorems.hex_cf.hex_52.Thm_Formalism_L2_SG_Pf_LocVolPrim_fe
import Theorems.hex_b3.hex_68.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_RI_Hyp_fe
import Theorems.hex_d9.hex_df.Thm_PI_LevelKSplit_W_SemiG_Dat_fe
import Theorems.hex_44.hex_0c.Thm_PI_ScPiBuildW_Loc_LocFrame_fe
import Theorems.hex_42.hex_48.Thm_PI_VolSemiDirect_W_PG_Dat_fe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)
open UpperTheory.TNZ.Grp.P_Jinv
namespace UpperTheory.TNZ.Grp.P_Jinv
theorem _root_.solution (hU : CcUm G) (A : Matrix (Fin n) (Fin n) 𝒪[k]) :
    A ∈ S G hU ↔ ∀ i j, A i j ∈ IsLocalRing.maximalIdeal 𝒪[k] ^ fe G i j := Iff.rfl
end UpperTheory.TNZ.Grp.P_Jinv
