-- Prove2me | Definitions.hex_81.hex_be.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LimsupAddTendsto
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_LimsupAddTendsto
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T12:45:23.642056+00:00
-- url     : https://prove2.me/theorems/81be0196-253c-48a6-8443-902ca9078877
-- title:
--   Limsup Add Tendsto
-- statement:
--   Definitions and structural lemmas for Limsup Add Tendsto, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/LimsupAddTendsto.lean

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_cc.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
import Definitions.hex_f6.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlurisubharmonicLocalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric Set
open ReciprocityTheory.AnForm.A (IsPsh coordDiv limsupExt molli shrink polyMax)
namespace LevelTowerAlt.Bdd
def PH {n : ℕ} (f : (Fin n → ℂ) → ℝ) (v : Fin n → ℂ) : Prop :=
  ∃ G : (Fin n → ℂ) → ℂ, AnalyticAt ℂ G v ∧ ∀ᶠ u in 𝓝 v, f u = (G u).re
end LevelTowerAlt.Bdd


