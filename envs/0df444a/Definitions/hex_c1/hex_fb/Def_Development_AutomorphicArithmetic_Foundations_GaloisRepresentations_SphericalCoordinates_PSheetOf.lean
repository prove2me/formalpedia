-- Prove2me | Definitions.hex_c1.hex_fb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PSheetOf
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PSheetOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T05:38:24.820555+00:00
-- url     : https://prove2.me/theorems/c1fbb8b0-2ae5-5d29-9f2c-506a7b298adc
-- title:
--   PSheet Of
-- statement:
--   Definitions and structural lemmas for PSheet Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PSheetOf.lean

import Definitions.hex_48.hex_75.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_LevelChange
import Definitions.hex_74.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationAtTransportIsometryStatement
import Definitions.hex_91.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformisationExpUniqueFullLevelMarkingStatement
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompLinearEquivIntertwiningStatement
import Definitions.hex_40.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformisationOfMarkedPeriodsFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU
open scoped Matrix
namespace UpperTheory.Gal.W2
variable {O : Type} [Ring O] {bar : O → O} {g : ℕ} {ρ : O →+* Matrix (Fin g) (Fin g) ℂ}
end UpperTheory.Gal.W2


