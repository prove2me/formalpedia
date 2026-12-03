-- Prove2me | Definitions.hex_a2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFactorStrictHenselisation
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFactorStrictHenselisation
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T23:45:08.02708+00:00
-- url     : https://prove2.me/theorems/a20b90fb-adad-5dee-95d6-50eb1802755e
-- title:
--   Exists Factor Strict Henselisation
-- statement:
--   Definitions and structural lemmas for Exists Factor Strict Henselisation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFactorStrictHenselisation.lean

import Mathlib
import Definitions.hex_18.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmpBijectiveIff
import Definitions.hex_1f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStrictHenselisation
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictHenselisationOfDirectedUnion
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomOfIsStrictHenselisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing GlobalTheory.FormalInv.Fib GlobalTheory.NCyc
namespace GlobalTheory.StrictHensFactor
end GlobalTheory.StrictHensFactor


