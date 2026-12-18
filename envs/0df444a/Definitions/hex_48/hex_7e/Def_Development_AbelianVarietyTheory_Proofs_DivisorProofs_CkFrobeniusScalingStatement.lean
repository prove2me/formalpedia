-- Prove2me | Definitions.hex_48.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkFrobeniusScalingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkFrobeniusScalingStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T03:24:21.085409+00:00
-- url     : https://prove2.me/theorems/487e9d53-e989-5047-98fd-7b69b89c74a1
-- title:
--   Ck Frobenius Scaling Statement
-- statement:
--   Definitions and structural lemmas for Ck Frobenius Scaling Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CkFrobeniusScalingStatement.lean

import Mathlib
import Definitions.hex_e0.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkFrobeniusScaling
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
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


