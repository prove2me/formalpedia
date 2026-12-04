-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.locHNProps_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:46:48.093252+00:00
-- url     : https://prove2.me/submissions/86f8f2cb-1929-4a9f-a36f-f45aa4413f6c

import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_55.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLStepsLocHNProps
import Theorems.hex_7e.hex_81.Thm_Formalism_L2_SG_Pf_WFL_HNL_isClosed_inN
import Theorems.hex_db.hex_bb.Thm_Formalism_L2_SG_Pf_WFL_HNL_inN_one
import Theorems.hex_8d.hex_d4.Thm_Formalism_L2_SG_Pf_WFL_HNL_inN_mul
import Theorems.hex_8b.hex_32.Thm_Formalism_L2_SG_Pf_WFL_HNL_inN_inv
import Theorems.hex_0a.hex_8e.Thm_Formalism_L2_SG_Pf_WFL_HNL_inN_conj
import Theorems.hex_cd.hex_5d.Thm_Formalism_L2_SG_Pf_WFL_HNL_uMat_mul_inv
import Theorems.hex_b8.hex_31.Thm_Formalism_L2_SG_Pf_WFL_HNL_uMat_inv_mul
import Theorems.hex_07.hex_0e.Thm_Formalism_L2_SG_Pf_WFL_HNL_continuous_uMat
import Theorems.hex_d0.hex_dc.Thm_Formalism_L2_SG_Pf_WFL_frameFix_isCompact
import Theorems.hex_4c.hex_7a.Thm_Formalism_L2_SG_Pf_Tau_uMat_mul
import Theorems.hex_0d.hex_e4.Thm_Formalism_L2_SG_Pf_Tau_uMat_one
import Theorems.hex_92.hex_2c.Thm_Formalism_L2_SG_Pf_WFL_uMat_mul
import Theorems.hex_ee.hex_d9.Thm_Formalism_L2_SG_Pf_WFL_uMat_one
import Theorems.hex_75.hex_2a.Thm_Formalism_L2_SG_WuDecayPf_continuous_uMat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.SG.HidaSetting Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL
open Formalism.L2.SG.Pf.WFL.HNL
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.WFL
theorem _root_.solution : LocHNProps := by
  intro k r ε e f wf z0 z c hF hc hz
  refine ⟨(isClosed_inN ε e z).preimage continuous_uMat, frameFix_isCompact hF hz, ⟨?_, ?_, ?_⟩, ?_⟩
  · show InN ε e z (uMat 1)
    rw [Formalism.L2.SG.Pf.Tau.uMat_one]; exact inN_one ε e z
  · intro a ha b hb
    show InN ε e z (uMat (a * b))
    rw [Formalism.L2.SG.Pf.Tau.uMat_mul]; exact inN_mul ha hb
  · intro a ha
    exact inN_inv (uMat_mul_inv a) (uMat_inv_mul a) ha
  · rintro h ⟨he, -, hzz⟩ m hm
    rw [Formalism.L2.SG.Pf.Tau.uMat_mul, Formalism.L2.SG.Pf.Tau.uMat_mul]
    exact inN_conj h.2 (uMat_mul_inv h) (uMat_inv_mul h) he hzz hm
end Formalism.L2.SG.Pf.WFL
