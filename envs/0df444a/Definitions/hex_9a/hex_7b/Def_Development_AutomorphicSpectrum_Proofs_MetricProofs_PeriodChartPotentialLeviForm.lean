-- Prove2me | Definitions.hex_9a.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodChartPotentialLeviForm
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodChartPotentialLeviForm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:07:49.212123+00:00
-- url     : https://prove2.me/theorems/9a7bda5c-f925-4669-9735-5aa3e382eb1f
-- title:
--   Period Chart Potential Levi Form
-- statement:
--   Definitions and structural lemmas for Period Chart Potential Levi Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PeriodChartPotentialLeviForm.lean

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_96.hex_e1.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDens
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_07.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsOpenFlagDomainNondegenerateMinorsStatement
import Definitions.hex_f8.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetComparableGramBoundStatement
import Definitions.hex_7a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramLogUnitaryTriangularInvarianceStatement
import Definitions.hex_56.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalBruhatCellAnalyticCoordinatesStatement
import Definitions.hex_bd.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialLeviFormCellStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB
namespace PerDiag
variable {e N : ℕ}
def PlurRe (z0 : Fin e → ℂ) (f : (Fin e → ℂ) → ℝ) : Prop :=
  ∃ H : (Fin e → ℂ) → ℂ, AnalyticAt ℂ H z0 ∧ f =ᶠ[𝓝 z0] fun w => (H w).re
def diagLog (b : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) : ℝ :=
  ∑ a : Fin N, if (a : ℕ) < k then Real.log ‖b a a‖ else 0
def stepCorr (N j : ℕ) (i : Fin N) (b : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  if (i : ℕ) + 1 ≤ j then diagLog b (N - j + ((i : ℕ) + 1)) - diagLog b (N - j)
  else diagLog b N - diagLog b (N - j) + diagLog b ((i : ℕ) + 1 - j)
def rel (N j : ℕ) (a : Fin N) : ℕ := if (a : ℕ) < N - j then j + a else a - (N - j)
theorem rel_lt {j : ℕ} (hj : j ≤ N) (a : Fin N) : rel N j a < N := by
  have := a.2
  unfold rel
  split_ifs <;> omega
def relF {j : ℕ} (hj : j ≤ N) (a : Fin N) : Fin N := ⟨rel N j a, rel_lt hj a⟩
theorem relF_injective {j : ℕ} (hj : j ≤ N) : Function.Injective (relF (N := N) hj) := by
  intro a b h
  have h' : rel N j a = rel N j b := congrArg Fin.val h
  have ha := a.2
  have hb := b.2
  unfold rel at h'
  ext
  split_ifs at h' <;> omega
def pairMap (σ : Fin N → Fin N) (hσ : Function.Injective σ) (p : Pairs N) : Pairs N :=
  ⟨(min (σ p.1.1) (σ p.1.2), max (σ p.1.1) (σ p.1.2)), min_lt_max.2 (hσ.ne p.2.ne)⟩
theorem pairMap_injective (σ : Fin N → Fin N) (hσ : Function.Injective σ) :
    Function.Injective (pairMap σ hσ) := by
  rintro ⟨⟨p₁, p₂⟩, hp⟩ ⟨⟨q₁, q₂⟩, hq⟩ h
  have h1 : min (σ p₁) (σ p₂) = min (σ q₁) (σ q₂) := congrArg (fun t : Pairs N => t.1.1) h
  have h2 : max (σ p₁) (σ p₂) = max (σ q₁) (σ q₂) := congrArg (fun t : Pairs N => t.1.2) h
  have hp' : p₁ < p₂ := hp
  have hq' : q₁ < q₂ := hq
  rcases le_total (σ p₁) (σ p₂) with a | a <;> rcases le_total (σ q₁) (σ q₂) with c | c
  · rw [min_eq_left a, min_eq_left c] at h1
    rw [max_eq_right a, max_eq_right c] at h2
    obtain rfl := hσ h1
    obtain rfl := hσ h2
    rfl
  · rw [min_eq_left a, min_eq_right c] at h1
    rw [max_eq_right a, max_eq_left c] at h2
    obtain rfl := hσ h1
    obtain rfl := hσ h2
    exact absurd hp' (not_lt.2 hq'.le)
  · rw [min_eq_right a, min_eq_left c] at h1
    rw [max_eq_left a, max_eq_right c] at h2
    obtain rfl := hσ h1
    obtain rfl := hσ h2
    exact absurd hp' (not_lt.2 hq'.le)
  · rw [min_eq_right a, min_eq_right c] at h1
    rw [max_eq_left a, max_eq_left c] at h2
    obtain rfl := hσ h1
    obtain rfl := hσ h2
    rfl
def pairEquiv {j : ℕ} (hj : j ≤ N) : Pairs N ≃ Pairs N :=
  Equiv.ofBijective (pairMap (relF hj) (relF_injective hj))
    (pairMap_injective _ _).bijective_of_finite
end PerDiag
end GlobalTheory.CompanionTheory.Ar.PB


