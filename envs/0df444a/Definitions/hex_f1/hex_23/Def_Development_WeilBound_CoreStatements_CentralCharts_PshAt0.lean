-- Prove2me | Definitions.hex_f1.hex_23.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0
-- name    : Development_WeilBound_CoreStatements_CentralCharts_PshAt0
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:48:54.458443+00:00
-- url     : https://prove2.me/theorems/f12370a9-d204-5a8b-a3d5-3bbb952236bc
-- title:
--   Psh At0
-- statement:
--   Definitions and structural lemmas for Psh At0, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/PshAt0.lean

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace AnalyticReference.An
open ReciprocityTheory.AnForm
def logR {n : ℕ} (a : ℕ) (t : Fin n → ℂ) : ℝ :=
  Real.exp 1 + ∑ i : Fin n, if (i : ℕ) < a then Real.log (1 / ‖t i‖ ^ 2) else 0
def Tame {n : ℕ} (a : ℕ) (f : (Fin n → ℂ) → ℝ) : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 ≤ C ∧ ∀ t : Fin n → ℂ, ‖t‖ < ε → (∀ i : Fin n, (i : ℕ) < a → t i ≠ 0) →
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f t ∧ |f t| ≤ C * Real.log (logR a t) ∧
      ‖fderiv ℝ f t‖ ≤ C * logR a t ^ C * Real.exp (logR a t / 2)
def PshAt0 {n : ℕ} (f : (Fin n → ℂ) → ℝ) : Prop :=
  ContDiffAt ℝ 2 f 0 ∧ ∀ w : Fin n → ℂ, 0 ≤ levi f 0 w
end AnalyticReference.An


