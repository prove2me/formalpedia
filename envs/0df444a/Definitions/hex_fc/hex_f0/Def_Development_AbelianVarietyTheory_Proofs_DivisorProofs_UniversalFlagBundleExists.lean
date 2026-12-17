-- Prove2me | Definitions.hex_fc.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalFlagBundleExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalFlagBundleExists
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T17:53:45.691213+00:00
-- url     : https://prove2.me/theorems/fcf0a570-af9c-572a-a1f2-4834c092f07a
-- title:
--   Universal Flag Bundle Exists
-- statement:
--   Definitions and structural lemmas for Universal Flag Bundle Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversalFlagBundleExists.lean

import Mathlib
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_55.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFlag
import Definitions.hex_c8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleProductOfEach
import Definitions.hex_5f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFlagBundleIsArithVar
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
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlagFree
open Limits
end GlobalTheory.FlagFree
end


