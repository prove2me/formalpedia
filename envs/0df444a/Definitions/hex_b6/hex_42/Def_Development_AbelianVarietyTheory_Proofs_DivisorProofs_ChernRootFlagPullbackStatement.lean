-- Prove2me | Definitions.hex_b6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernRootFlagPullbackStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernRootFlagPullbackStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-17T22:42:11.769378+00:00
-- url     : https://prove2.me/theorems/b6420660-496a-5d30-a2cd-bc0e2a1d88c3
-- title:
--   Chern Root Flag Pullback Statement
-- statement:
--   Definitions and structural lemmas for Chern Root Flag Pullback Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernRootFlagPullbackStatement.lean

import Mathlib
import Definitions.hex_ab.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernRootFlagPullback
import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
import Definitions.hex_df.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelTrivializingBlowup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains


