-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Proj.local_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:57:52.478131+00:00
-- url     : https://prove2.me/submissions/5375152b-938d-41af-8c87-b6cddc7b89ce

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_af.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphic
import Theorems.hex_40.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_orbit_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Proj
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P : Ideal (MRing ι)} {D e : ℕ} (R : AnLogRes P ⊤ D) {Y : Type*} [TopologicalSpace Y]
  (B : FinHolAtlas e Y) {V : Y → Set Y} {μ : Y → Y → (Σ k, ι k) → ℂ} {h : Y → R.X}
include R
namespace GlobalTheory.CompanionTheory.Ar.PB.Proj
theorem _root_.solution (hVm : ∀ y, y ∈ V y)
    (hc : ∀ y y', ∀ u ∈ V y ∩ V y', SameOrbit (μ y u) (μ y' u))
    (hh : ∀ y, SameOrbit (R.lift (h y) (h y)) (μ y y)) {x : R.X} {y y' : Y}
    (h1 : h y' ∈ R.U x) (h2 : y' ∈ V y) : SameOrbit (R.lift x (h y')) (μ y y') :=
  orbit_trans (R.compat x (h y') (h y') ⟨h1, R.mem_U _⟩)
    (orbit_trans (hh y') (hc y' y y' ⟨hVm y', h2⟩))
end GlobalTheory.CompanionTheory.Ar.PB.Proj
