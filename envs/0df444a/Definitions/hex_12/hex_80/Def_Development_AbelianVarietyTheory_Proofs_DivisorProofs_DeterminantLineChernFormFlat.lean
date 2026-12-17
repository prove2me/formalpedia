-- Prove2me | Definitions.hex_12.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantLineChernFormFlat
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantLineChernFormFlat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:59:14.345698+00:00
-- url     : https://prove2.me/theorems/1280d65c-da4c-5e79-8d81-1cff063dc7d3
-- title:
--   Determinant Line Chern Form Flat
-- statement:
--   Definitions and structural lemmas for Determinant Line Chern Form Flat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantLineChernFormFlat.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_b0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlurisubharmonicOffBoundaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open scoped ENNReal Classical
namespace GlobalTheory.DetLineFlat
section Gen
open Filter Topology
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
end Gen
end GlobalTheory.DetLineFlat


