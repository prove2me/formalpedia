-- Prove2me | Definitions.hex_ee.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodTransformationUnitary
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodTransformationUnitary
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T17:07:14.211482+00:00
-- url     : https://prove2.me/theorems/eef629c0-f48f-51c1-a435-76fe6c786bd9
-- title:
--   Period Transformation Unitary
-- statement:
--   Definitions and structural lemmas for Period Transformation Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodTransformationUnitary.lean

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up
noncomputable section
namespace GlobalTheory.PeriodBlock
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E] {H : Host E} {Dd : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)}
end GlobalTheory.PeriodBlock


