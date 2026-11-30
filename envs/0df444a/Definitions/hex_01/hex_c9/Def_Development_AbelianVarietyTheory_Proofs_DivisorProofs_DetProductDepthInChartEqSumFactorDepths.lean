-- Prove2me | Definitions.hex_01.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetProductDepthInChartEqSumFactorDepths
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetProductDepthInChartEqSumFactorDepths
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:29:17.69909+00:00
-- url     : https://prove2.me/theorems/01c985de-f986-5ba4-9dee-707e320386b7
-- title:
--   Det Product Depth In Chart Eq Sum Factor Depths
-- statement:
--   Definitions and structural lemmas for Det Product Depth In Chart Eq Sum Factor Depths, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetProductDepthInChartEqSumFactorDepths.lean

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_f9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupOperatorDepthMulDisjointColumnsStatement
import Definitions.hex_a3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentialOperatorDepthRestrictColumnsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
namespace GlobalTheory.FactorDepthProd
section General
open MvPowerSeries ReciprocityTheory.PGsh GlobalTheory.FGDepth
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {κ : Type} [Fintype κ] {d : κ → ℕ}
  (G : ∀ b, LogFGL v (d b)) {ι : κ → Type} [∀ b, Fintype (ι b)] (u : ∀ b, ι b → Fin (d b) → C)
end General
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CharDepth GlobalTheory.FactorDepth
end GlobalTheory.FactorDepthProd


