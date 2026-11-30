-- Prove2me | Definitions.hex_dc.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PMUcLeviChart
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PMUcLeviChart
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:37:16.179857+00:00
-- url     : https://prove2.me/theorems/dc424932-f91d-5209-881f-39b2346cded5
-- title:
--   PMUc Levi Chart
-- statement:
--   Definitions and structural lemmas for PMUc Levi Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PMUcLeviChart.lean

import Mathlib
import Definitions.hex_d8.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNbarLeviChartReg
import Definitions.hex_b0.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PRefChartDisc
import Definitions.hex_8a.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PMUcSmooth
import Definitions.hex_0a.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StMUcLeviChart
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree Filter Topology
open ReciprocityTheory.AnForm (levi levi_comp levi_add_smul levi_re_analytic levi_congr)
open ReciprocityTheory.AnForm.M (IsCompatChart)
namespace MUcLeviChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
end MUcLeviChart
end GroundTheory.Heights₂.Heights.NineStatements


