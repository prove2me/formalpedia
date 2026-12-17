-- Prove2me | Definitions.hex_80.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGrassmannianPairBundle
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGrassmannianPairBundle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:32:23.507734+00:00
-- url     : https://prove2.me/theorems/8084a762-48f2-55f2-b0d6-88587cf4746b
-- title:
--   Exists Grassmannian Pair Bundle
-- statement:
--   Definitions and structural lemmas for Exists Grassmannian Pair Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGrassmannianPairBundle.lean

import Mathlib
import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_31.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairBundle
import Definitions.hex_78.hex_32.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ExistsCokerIsoTr
import Definitions.hex_96.hex_a5.Def_Development_AutomorphicArithmetic_DivisorFrames_VectorBundleSubbundleUniversal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.VB


