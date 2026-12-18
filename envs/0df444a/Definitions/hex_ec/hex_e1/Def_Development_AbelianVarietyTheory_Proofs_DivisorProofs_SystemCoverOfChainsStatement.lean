-- Prove2me | Definitions.hex_ec.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SystemCoverOfChainsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SystemCoverOfChainsStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T11:13:20.510567+00:00
-- url     : https://prove2.me/theorems/ece18fae-3ebb-50f9-9daf-3a9f041b9793
-- title:
--   System Cover Of Chains Statement
-- statement:
--   Definitions and structural lemmas for System Cover Of Chains Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SystemCoverOfChainsStatement.lean

import Mathlib
import Definitions.hex_c9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SystemCoverOfChains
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


