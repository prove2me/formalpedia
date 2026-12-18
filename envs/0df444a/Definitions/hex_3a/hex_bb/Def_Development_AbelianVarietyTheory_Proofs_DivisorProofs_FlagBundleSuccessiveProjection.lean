-- Prove2me | Definitions.hex_3a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSuccessiveProjection
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSuccessiveProjection
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:28:32.584646+00:00
-- url     : https://prove2.me/theorems/3abb247d-2cca-5758-83a4-bbc9401325fd
-- title:
--   Flag Bundle Successive Projection
-- statement:
--   Definitions and structural lemmas for Flag Bundle Successive Projection, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleSuccessiveProjection.lean

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_46.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagBundleStatement
import Definitions.hex_a1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleProjectiveOverBaseStatement
import Definitions.hex_31.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairBundle
import Definitions.hex_80.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGrassmannianPairBundle
import Definitions.hex_c8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairBundleFlagCompat
import Definitions.hex_3a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSuccessiveGrassmannian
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


