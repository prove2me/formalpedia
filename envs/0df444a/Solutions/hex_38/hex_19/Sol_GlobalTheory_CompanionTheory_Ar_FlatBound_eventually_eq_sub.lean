-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlatBound.eventually_eq_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:05:56.336448+00:00
-- url     : https://prove2.me/submissions/af9fc6ab-1333-4cd2-b50b-12c62956333e

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_f7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionBoundaryClosedAndCodense
import Definitions.hex_56.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PotentialBoundedPshBoth
import Theorems.hex_86.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_FlatBound_eventually_eq_of_isMax
import Theorems.hex_fc.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_FlatBound_levi_sub_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlatBound
variable {e : ℕ} {σ : Type} (S : PB.AnSys e σ) (a : σ)
namespace GlobalTheory.CompanionTheory.Ar.FlatBound
theorem _root_.solution (h : ∀ t, IsPsh S.A ((S.potT a t).rsmul (-1)) ∧ IsPsh S.A (S.potT a t))
    {t t' : ℝ} (ht : 0 < t) (ht₀ : t ≤ S.t₀) (ht' : 0 < t') (ht₀' : t' ≤ S.t₀)
    (x : S.X) (V : Set S.X) (hV : IsOpen V) (hx : x ∈ V)
    (hmax : ∀ y ∈ V, S.phT a t y - S.phT a t' y ≤ S.phT a t x - S.phT a t' x) :
    ∀ᶠ y in 𝓝 x, S.phT a t y - S.phT a t' y = S.phT a t x - S.phT a t' x := by
  obtain ⟨j, hj⟩ := S.A.cover x
  have hO : IsOpen ((S.A.chart j).target ∩ (S.A.chart j).symm ⁻¹' V) :=
    (S.A.chart j).isOpen_inter_preimage_symm hV
  have hxO : S.A.chart j x ∈ (S.A.chart j).target ∩ (S.A.chart j).symm ⁻¹' V :=
    ⟨(S.A.chart j).map_source hj, by
      simpa [Set.mem_preimage, (S.A.chart j).left_inv hj] using hx⟩
  have hsm : ContDiffOn ℝ ∞ ((fun x => S.phT a t x - S.phT a t' x) ∘ (S.A.chart j).symm)
      ((S.A.chart j).target ∩ (S.A.chart j).symm ⁻¹' V) := by
    have h1 := ((S.reg a).2.2 t ht ht₀).1 j
    have h2 := ((S.reg a).2.2 t' ht' ht₀').1 j
    exact (h1.sub h2).mono fun z hz => ⟨hz.1, trivial⟩
  have hev := eventually_eq_of_isMax hO hsm
    (fun z hz w => levi_sub_eq_zero S a h ht ht₀ ht' ht₀' j hz.1 w) hxO
    (fun z hz => by
      simpa [Function.comp_apply, (S.A.chart j).left_inv hj] using hmax _ hz.2)
  have hev2 := ((S.A.chart j).continuousAt hj).eventually hev
  filter_upwards [hev2, (S.A.chart j).open_source.mem_nhds hj] with y hy hys
  simpa [Function.comp_apply, (S.A.chart j).left_inv hj, (S.A.chart j).left_inv hys] using hy
end GlobalTheory.CompanionTheory.Ar.FlatBound
