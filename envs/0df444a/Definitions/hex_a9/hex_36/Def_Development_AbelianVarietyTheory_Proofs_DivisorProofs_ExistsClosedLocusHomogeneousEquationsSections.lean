-- Prove2me | Definitions.hex_a9.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedLocusHomogeneousEquationsSections
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedLocusHomogeneousEquationsSections
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T18:59:20.190206+00:00
-- url     : https://prove2.me/theorems/a936dde0-0536-5997-9dbf-192128d27616
-- title:
--   Exists Closed Locus Homogeneous Equations Sections
-- statement:
--   Definitions and structural lemmas for Exists Closed Locus Homogeneous Equations Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClosedLocusHomogeneousEquationsSections.lean

import Mathlib
import Definitions.hex_a3.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecOfSpec
import Definitions.hex_8a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorsThroughZeroLocus
import Definitions.hex_36.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousFormVanishingCombinationChartIndepStatement
import Definitions.hex_73.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GermFormPulledBackCombinationsExpandMonomialsStatement
import Definitions.hex_34.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionLocalExpansion
import Definitions.hex_19.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GermConstantsEqAlongAffineSpaceSquareStatement
import Definitions.hex_25.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordinatePolynomialsFormMemKernelDifferentialStatement
import Definitions.hex_71.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfDifferentialKernelZeroGermsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
namespace GlobalTheory.FormsLocus
end GlobalTheory.FormsLocus


