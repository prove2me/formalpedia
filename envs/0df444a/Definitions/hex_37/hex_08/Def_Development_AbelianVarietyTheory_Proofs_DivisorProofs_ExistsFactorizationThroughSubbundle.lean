-- Prove2me | Definitions.hex_37.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorizationThroughSubbundle
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorizationThroughSubbundle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:46:48.773482+00:00
-- url     : https://prove2.me/theorems/37082155-4d88-5f93-874f-06c3305eb61d
-- title:
--   Exists Factorization Through Subbundle
-- statement:
--   Definitions and structural lemmas for Exists Factorization Through Subbundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFactorizationThroughSubbundle.lean

import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.Vert GlobalTheory.TriFrame GlobalTheory.FlagCell
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
namespace GlobalTheory.SubLift
end GlobalTheory.SubLift


