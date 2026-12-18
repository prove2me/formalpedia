-- Prove2me | Definitions.hex_53.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelChainCharPStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelChainCharPStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T00:22:23.145281+00:00
-- url     : https://prove2.me/theorems/537dcbf7-9ff9-516b-913c-2b306a99bd20
-- title:
--   Local Model Chain Char PStatement
-- statement:
--   Definitions and structural lemmas for Local Model Chain Char PStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalModelChainCharPStatement.lean

import Mathlib
import Definitions.hex_e7.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelChainCharP
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain)
open GlobalTheory.ChainPts.PullHT (pullA)
open scoped TensorProduct
open GlobalTheory.ChainPts


