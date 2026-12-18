-- Prove2me | Definitions.hex_71.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsomorphismPullbackCompStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsomorphismPullbackCompStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-17T21:43:38.703381+00:00
-- url     : https://prove2.me/theorems/715316d7-9dbe-54e3-9e7c-38873b105242
-- title:
--   Generic Isomorphism Pullback Comp Statement
-- statement:
--   Definitions and structural lemmas for Generic Isomorphism Pullback Comp Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericIsomorphismPullbackCompStatement.lean

import Mathlib
import Definitions.hex_9b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsomorphismPullbackComp
import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
import Definitions.hex_df.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelTrivializingBlowup
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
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


