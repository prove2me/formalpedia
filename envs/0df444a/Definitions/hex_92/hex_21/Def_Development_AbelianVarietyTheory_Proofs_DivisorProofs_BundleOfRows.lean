-- Prove2me | Definitions.hex_92.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleOfRows
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleOfRows
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T21:13:22.405919+00:00
-- url     : https://prove2.me/theorems/922103e4-fbc8-5f2d-970f-0eee2c0e6b7d
-- title:
--   Bundle Of Rows
-- statement:
--   Definitions and structural lemmas for Bundle Of Rows, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BundleOfRows.lean

import Definitions.hex_b7.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistedPlaceChoiceLiesOverPair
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
open Formalism.BasicNotions Formalism.MainNotions NumberField Formalism.L2.Indef Formalism.L2.Indef.Tree GlobalTheory.BigTop GlobalTheory.BigTop.Fun
noncomputable section
namespace GlobalTheory.BigTop.Fun
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.BigTop.Fun
end


