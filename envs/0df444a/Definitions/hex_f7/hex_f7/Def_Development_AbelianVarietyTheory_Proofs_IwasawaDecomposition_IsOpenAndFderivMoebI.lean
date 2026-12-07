-- Prove2me | Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAndFderivMoebI
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAndFderivMoebI
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T22:31:01.185356+00:00
-- url     : https://prove2.me/theorems/f7f73310-2bd8-5b64-b6c2-223958c00aad
-- title:
--   Is Open And Fderiv Moeb I
-- statement:
--   Definitions and structural lemmas for Is Open And Fderiv Moeb I, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsOpenAndFderivMoebI.lean

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_0f.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustStatementPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ENNReal
namespace GlobalTheory.HodgeDomain.ActionDeriv
variable {ι : Type} [Fintype ι] {p q : ℕ}
end GlobalTheory.HodgeDomain.ActionDeriv


