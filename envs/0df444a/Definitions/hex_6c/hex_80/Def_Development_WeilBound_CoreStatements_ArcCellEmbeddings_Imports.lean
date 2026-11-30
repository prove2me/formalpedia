-- Prove2me | Definitions.hex_6c.hex_80.Def_Development_WeilBound_CoreStatements_ArcCellEmbeddings_Imports
-- name    : Development_WeilBound_CoreStatements_ArcCellEmbeddings_Imports
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:15:33.772877+00:00
-- url     : https://prove2.me/theorems/6c8083fa-d942-51e5-a179-ae1c3ce6ff47
-- title:
--   Imports
-- statement:
--   Definitions and structural lemmas for Imports, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ArcCellEmbeddings/Imports.lean

import Mathlib
import Definitions.hex_2b.hex_2c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ZeroMemLieBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Matrix Metric Set GlobalTheory.SUVol GlobalTheory.CompanionTheory.Ar.abelian₂
open scoped ENNReal NNReal Pointwise
noncomputable section
namespace UnitaryFrameBall.Tr
variable {ι : Type} {r : ℕ}
def trB [Fintype ι] (H : ι → Matrix (Fin r) (Fin r) ℂ) : LinearMap.BilinForm ℝ (suLie H) :=
  LinearMap.mk₂ ℝ (fun X Y => trForm X.1 Y.1)
    (fun X X' Y => by simp [trForm, Matrix.add_mul, Finset.sum_add_distrib])
    (fun c X Y => by simp [trForm, Finset.mul_sum])
    (fun X Y Y' => by simp [trForm, Matrix.mul_add, Finset.sum_add_distrib])
    (fun c X Y => by simp [trForm, Finset.mul_sum])
end UnitaryFrameBall.Tr


