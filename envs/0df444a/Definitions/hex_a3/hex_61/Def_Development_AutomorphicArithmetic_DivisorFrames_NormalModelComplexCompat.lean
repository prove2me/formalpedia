-- Prove2me | Definitions.hex_a3.hex_61.Def_Development_AutomorphicArithmetic_DivisorFrames_NormalModelComplexCompat
-- name    : Development_AutomorphicArithmetic_DivisorFrames_NormalModelComplexCompat
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T06:49:43.144311+00:00
-- url     : https://prove2.me/theorems/a361d16a-2090-5a0e-933c-67c1cb528a0d
-- title:
--   Normal Model Complex Compat
-- statement:
--   Definitions and structural lemmas for Normal Model Complex Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/NormalModelComplexCompat.lean

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Definitions.hex_55.hex_71.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringDominatingSubring
import Definitions.hex_73.hex_54.Def_Development_AutomorphicArithmetic_DivisorFrames_ValuationNormSumExtensions
import Definitions.hex_52.hex_1a.Def_Development_AutomorphicArithmetic_DivisorFrames_PlaceDegreeResidueFormula
import Definitions.hex_3c.hex_f5.Def_Development_AutomorphicArithmetic_DivisorFrames_ValuationSubringUniqueOfPrime
import Definitions.hex_21.hex_2e.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsApproximationValuations
import Definitions.hex_1e.hex_41.Def_Development_AutomorphicArithmetic_DivisorFrames_EmbeddingCountExtensions
import Definitions.hex_18.hex_6c.Def_Development_AutomorphicArithmetic_DivisorFrames_CountableFunctionFieldFiniteType
import Definitions.hex_cf.hex_77.Def_Development_AutomorphicArithmetic_DivisorFrames_OrderEqValuationCodimOne
import Definitions.hex_65.hex_83.Def_Development_AutomorphicArithmetic_DivisorFrames_OrderCodimOneFiniteMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp GlobalTheory.ValCount
open scoped Classical


