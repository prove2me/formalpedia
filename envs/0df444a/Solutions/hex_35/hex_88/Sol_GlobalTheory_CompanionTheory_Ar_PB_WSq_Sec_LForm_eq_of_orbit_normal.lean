-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.LForm.eq_of_orbit_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:23:04.393383+00:00
-- url     : https://prove2.me/submissions/ab108189-fb75-4961-9604-b3f8fe69bca3

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_3b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ElementaryTwistMinorOtherStepsStatement
import Definitions.hex_88.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedAtlasCompatibilityStatement
import Definitions.hex_0a.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HoloOnDivCongr
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_63.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EqOfOrbitNormal
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.LForm
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.LForm
theorem _root_.solution {κ : Type} {ρ : κ → Type} {z z' : (Σ k, ρ k) → ℂ} (h : SameOrbit z z')
    (c₀ : ∀ k, ρ k) (h₁ : ∀ k, z ⟨k, c₀ k⟩ = 1) (h₂ : ∀ k, z' ⟨k, c₀ k⟩ = 1) : z = z' := by
  obtain ⟨c, hc, rfl⟩ := h
  have hc1 : ∀ k, c k = 1 := fun k => by
    have := h₁ k
    simp only [h₂ k, mul_one] at this
    exact this
  funext q
  simp only [hc1, one_mul]
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.LForm
