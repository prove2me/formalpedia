-- Prove2me | Definitions.hex_bd.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagBundle
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagBundle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:05:42.154093+00:00
-- url     : https://prove2.me/theorems/bdfe8dff-3584-526b-95ef-fa8c7602a568
-- title:
--   Exists Flag Bundle
-- statement:
--   Definitions and structural lemmas for Exists Flag Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlagBundle.lean

import Mathlib
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_55.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFlag
import Definitions.hex_f7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleTransportAlongIsoStatement
import Definitions.hex_9b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleBaseChangeAltBis
import Definitions.hex_1e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackFreeModuleIsoStatement
import Definitions.hex_37.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleLocalTrivialStatement
import Definitions.hex_fd.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalFlagBundleExistsStatement
import Definitions.hex_61.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleGluesFromCoverStatement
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
namespace GlobalTheory.FlagExist
end GlobalTheory.FlagExist


