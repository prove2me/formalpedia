-- Prove2me | Definitions.hex_a5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSmoothRelativeDimension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSmoothRelativeDimension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:00:16.310972+00:00
-- url     : https://prove2.me/theorems/a5e9e0c2-cb29-549f-abd8-2eb15fbb4a8a
-- title:
--   Flag Bundle Smooth Relative Dimension
-- statement:
--   Definitions and structural lemmas for Flag Bundle Smooth Relative Dimension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleSmoothRelativeDimension.lean

import Mathlib
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_42.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleBaseChangeStatement
import Definitions.hex_08.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleFamilyUniqueIsoStatement
import Definitions.hex_dd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleTransportIsoStatement
import Definitions.hex_df.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleLocallyFreeStatement
import Definitions.hex_d3.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeFlagBundleSmoothRelativeDimStatement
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
namespace GlobalTheory.FlagSmooth
end GlobalTheory.FlagSmooth


