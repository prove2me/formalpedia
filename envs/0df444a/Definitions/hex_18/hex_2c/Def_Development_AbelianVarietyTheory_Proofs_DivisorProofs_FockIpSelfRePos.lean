-- Prove2me | Definitions.hex_18.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockIpSelfRePos
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockIpSelfRePos
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:56:31.359663+00:00
-- url     : https://prove2.me/theorems/182c6d30-7e2b-5d37-9d89-d3fc1082547e
-- title:
--   Fock Ip Self Re Pos
-- statement:
--   Definitions and structural lemmas for Fock Ip Self Re Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockIpSelfRePos.lean

import Mathlib
import Definitions.hex_2d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModModT
import Definitions.hex_db.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenKLeFockStab
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum GlobalTheory.NormRatio
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.NormRatio
end GlobalTheory.NormRatio


