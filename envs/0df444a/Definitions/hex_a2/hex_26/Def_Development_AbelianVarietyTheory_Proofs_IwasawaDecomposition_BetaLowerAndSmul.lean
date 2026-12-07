-- Prove2me | Definitions.hex_a2.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BetaLowerAndSmul
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BetaLowerAndSmul
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T22:31:04.034107+00:00
-- url     : https://prove2.me/theorems/a226653c-8e8c-56e0-8212-fb91b50d6ee6
-- title:
--   Beta Lower And Smul
-- statement:
--   Definitions and structural lemmas for Beta Lower And Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BetaLowerAndSmul.lean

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
namespace GlobalTheory.PoincareLower
open Topology Filter
section General
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
end General
variable {ι : Type} [Fintype ι] {p q : ℕ}
variable {Γ : Subgroup (ι → GL (Fin p ⊕ Fin q) ℂ)} (B : BdData ι p q Γ)
end GlobalTheory.PoincareLower


