-- Prove2me | Definitions.hex_0a.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothContinuous
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothContinuous
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:31:06.858301+00:00
-- url     : https://prove2.me/theorems/0a1dcf33-2629-531d-b176-2b83bcebd151
-- title:
--   Smooth Continuous
-- statement:
--   Definitions and structural lemmas for Smooth Continuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SmoothContinuous.lean

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Definitions.hex_80.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConjugationInvariantSingularPotentialStatement
import Definitions.hex_36.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularWeightMonotoneRegularizationStatement
import Definitions.hex_a8.hex_da.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicDegreeOneBiholomorphismStatement
import Definitions.hex_12.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BiholomorphicLiftSystemStatement
import Definitions.hex_2b.hex_26.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LiftSystemComplexConjugationStatement
import Definitions.hex_88.hex_79.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConjugationAntiholomorphicChartsStatement
import Definitions.hex_77.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LiftSystemRealStructureStatement
import Definitions.hex_8b.hex_a1.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCutA
import Theorems.hex_8e.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_conjAvg_smooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.Cj
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
def clampT (T t : ℝ) : ℝ := if 0 < t ∧ t ≤ T then t else T
theorem clampT_pos {T : ℝ} (hT : 0 < T) (t : ℝ) : 0 < clampT T t := by
  unfold clampT; split_ifs with h
  · exact h.1
  · exact hT
theorem clampT_le {T : ℝ} (t : ℝ) : clampT T t ≤ T := by
  unfold clampT; split_ifs with h
  · exact h.2
  · exact le_rfl
def avgSys {e : ℕ} {σ : Type} (S : AnSys e σ) (c : S.X → S.X) (C T : ℝ)
    (hreg : ∀ a, IsRegFamily S.A S.Θ S.L S.s (S.th a) (S.ph a)
      (fun t y => (S.phT a t y + S.phT a t (c y)) / 2) C T)
    (hc2 : ∀ a, IsRegFamilyC2 S.A S.s (S.ph a) (fun t y => (S.phT a t y + S.phT a t (c y)) / 2)) :
    AnSys e σ :=
  { S with
    phT := fun a t y => (S.phT a t y + S.phT a t (c y)) / 2
    C := C
    t₀ := T
    reg := hreg
    c2 := hc2 }
def avgLine {D : ℕ} {σ : Type} {S : AnSys D (Option σ)} {P : Ideal (MRing ι)} (Re : Realis S P) (T : ℝ) :
    Option σ → ℝ → HermLine ι
  | none, t => Re.line none t
  | some p, t => conjAvg (Re.line (some p) (clampT T t))
def avgRe {D : ℕ} {σ : Type} {S : AnSys D (Option σ)} {P : Ideal (MRing ι)} (Re : Realis S P)
    (c : S.X → S.X) (C T : ℝ)
    (hreg : ∀ a, IsRegFamily S.A S.Θ S.L S.s (S.th a) (S.ph a)
      (fun t y => (S.phT a t y + S.phT a t (c y)) / 2) C T)
    (hc2 : ∀ a, IsRegFamilyC2 S.A S.s (S.ph a) (fun t y => (S.phT a t y + S.phT a t (c y)) / 2))
    (hT0 : 0 < T) (hT : T ≤ S.t₀)
    (hline : ∀ a t, 0 < t → t ≤ T → ∀ x,
      Real.log ((avgLine Re T a t).h (Re.R.lift x x)) = Real.log ((Re.ref a).h (Re.R.lift x x)) +
        (S.phT a t (Re.π x) + S.phT a t (c (Re.π x))) / 2) :
    Realis (avgSys S c C T hreg hc2) P :=
  { Re with
    line := avgLine Re T
    line_deg := fun a t => by
      cases a with
      | none => exact Re.line_deg none t
      | some p => exact Re.line_deg (some p) _
    line_smooth := fun a t h0 h1 => by
      cases a with
      | none => exact Re.line_smooth none t h0 (le_trans h1 hT)
      | some p => exact conjAvg_smooth (Re.line_smooth (some p) _ (clampT_pos hT0 t) ((clampT_le t).trans hT))
    line_eq := hline }
variable {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ} {Ψ : Type} {N j : ℕ}
end GlobalTheory.CompanionTheory.Ar.PB.Cj
namespace GlobalTheory.CompanionTheory.Ar.PB
end GlobalTheory.CompanionTheory.Ar.PB


