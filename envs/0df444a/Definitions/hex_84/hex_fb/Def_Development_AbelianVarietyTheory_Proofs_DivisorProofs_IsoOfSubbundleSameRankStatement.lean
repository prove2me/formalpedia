-- Prove2me | Definitions.hex_84.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsoOfSubbundleSameRankStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsoOfSubbundleSameRankStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:28:33.915506+00:00
-- url     : https://prove2.me/theorems/84fb3ad7-14a6-5d20-ba25-715bf108d155
-- title:
--   Iso Of Subbundle Same Rank Statement
-- statement:
--   Definitions and structural lemmas for Iso Of Subbundle Same Rank Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsoOfSubbundleSameRankStatement.lean

import Mathlib
import Definitions.hex_32.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsoOfSubbundleSameRank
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


