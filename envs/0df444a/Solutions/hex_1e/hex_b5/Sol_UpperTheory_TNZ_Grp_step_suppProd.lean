-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.step_suppProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T23:06:09.679582+00:00
-- url     : https://prove2.me/submissions/e0dae0ad-dbec-430e-950c-2d81442e8288

import Definitions.hex_57.hex_d1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpTop
import Definitions.hex_0b.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpLat
import Definitions.hex_8a.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpUniq
import Definitions.hex_a5.hex_29.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpCount
import Definitions.hex_c8.hex_e3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpLift
import Definitions.hex_cd.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpTwBasic
import Definitions.hex_08.hex_49.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpRes
import Definitions.hex_cb.hex_08.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpPiEta
import Definitions.hex_28.hex_01.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpOrd
import Definitions.hex_8e.hex_2c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpPiSub
import Definitions.hex_fc.hex_72.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpSupp
import Definitions.hex_f8.hex_9b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CuspidalSupport2
import Definitions.hex_30.hex_a6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ProductIrreducible2
import Definitions.hex_60.hex_b7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TensorVector
import Definitions.hex_6d.hex_f9.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_SupportProduct
import Theorems.hex_43.hex_9d.Thm_UpperTheory_TNZ_Grp_step_spCount
import Theorems.hex_77.hex_b6.Thm_UpperTheory_TNZ_Grp_step_spLift
import Theorems.hex_27.hex_09.Thm_UpperTheory_TNZ_Grp_step_spOrd
import Theorems.hex_8d.hex_fe.Thm_UpperTheory_TNZ_Grp_step_spPiEta
import Theorems.hex_83.hex_11.Thm_UpperTheory_TNZ_Grp_step_spPiSub
import Theorems.hex_92.hex_2c.Thm_UpperTheory_TNZ_Grp_step_spRes
import Theorems.hex_05.hex_a6.Thm_UpperTheory_TNZ_Grp_step_spSupp
import Theorems.hex_5c.hex_2b.Thm_UpperTheory_TNZ_Grp_step_spTop
import Theorems.hex_64.hex_50.Thm_UpperTheory_TNZ_Grp_step_spTwBasic
import Theorems.hex_3d.hex_0c.Thm_UpperTheory_TNZ_Grp_step_spUniq
import Theorems.hex_51.hex_78.Thm_UpperTheory_TNZ_step_cuspSupp
import Theorems.hex_05.hex_a4.Thm_UpperTheory_TNZ_step_prodIrr
import Theorems.hex_e8.hex_34.Thm_UpperTheory_TNZ_step_spLat
import Theorems.hex_52.hex_5b.Thm_UpperTheory_TNZ_step_tensorVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
namespace UpperTheory.TNZ.Grp
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {n : ℕ} (G : Grp k n) : G.SupportOfProductProp :=
  step_spTop G UpperTheory.TNZ.step_spLat (step_spUniq G) (step_spCount G) (step_spLift G) (step_spTwBasic G) (step_spRes G)
    (step_spPiEta G) step_spOrd (step_spPiSub G) (step_spSupp G) UpperTheory.TNZ.step_cuspSupp UpperTheory.TNZ.step_prodIrr
    UpperTheory.TNZ.step_tensorVec
end UpperTheory.TNZ.Grp
