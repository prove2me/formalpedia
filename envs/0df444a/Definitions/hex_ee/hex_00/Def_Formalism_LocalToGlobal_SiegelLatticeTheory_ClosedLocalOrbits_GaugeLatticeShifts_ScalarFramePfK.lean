-- Prove2me | Definitions.hex_ee.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfK
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfK
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:34:11.940558+00:00
-- url     : https://prove2.me/theorems/ee009306-83cd-5032-9ae6-66ff056fc5f7
-- title:
--   Scalar Frame Pf K
-- statement:
--   Definitions and structural lemmas for Scalar Frame Pf K, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfK.lean

import Mathlib
import Definitions.hex_ae.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfJ
import Theorems.hex_9a.hex_6b.Thm_PI_PairCorankPos_W_hT_swap
import Theorems.hex_81.hex_88.Thm_PI_ScalarPairDr_W_fvec_castSucc
import Theorems.hex_08.hex_44.Thm_PI_ScalarPairDr_W_fvec_last
import Theorems.hex_9d.hex_a7.Thm_PI_ScalarPairDr_W_hT_smul_left
import Theorems.hex_35.hex_e5.Thm_PI_ScalarPairDr_W_hT_swap
import Theorems.hex_be.hex_06.Thm_PI_ScalarPairDr_W_mem_orth
import Theorems.hex_b1.hex_f4.Thm_PI_ScalarPairDr_W_mem_orth_Xplus
import Theorems.hex_0e.hex_6c.Thm_PI_ScalarPairDr_W_orth_orth
import Theorems.hex_23.hex_86.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_fvec_castSucc
import Theorems.hex_a3.hex_a5.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_fvec_last
import Theorems.hex_6a.hex_62.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_mem_orth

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
namespace Formalism.L2.SG.Pf.ScalarFramePf
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
open PI.ScalarPairDr.W (mem_orth hT_swap orth_orth fvec_castSucc fvec_last mem_orth_Xplus hT_smul_left)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section ScalOm
variable {D : D7} (Λ : Submodule (𝓞 D.host.E) (VS D).V) {T T' : D.host.E}
end ScalOm
end Formalism.L2.SG.Pf.ScalarFramePf


