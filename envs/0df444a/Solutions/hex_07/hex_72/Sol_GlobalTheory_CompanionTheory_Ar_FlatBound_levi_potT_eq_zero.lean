-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlatBound.levi_potT_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:39:37.696447+00:00
-- url     : https://prove2.me/submissions/d6740987-3fd8-404d-837e-1aa5da2a35b8

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_f7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionBoundaryClosedAndCodense
import Definitions.hex_56.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PotentialBoundedPshBoth
import Theorems.hex_5f.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_FlatBound_contDiffAt_phT
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul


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
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ S.t₀) (j : Fin S.A.n) {y : Fin e → ℂ}
    (hy : y ∈ (S.A.chart j).target) (w : Fin e → ℂ) :
    ContDiffAt ℝ 2 ((S.potT a t).φ ((S.A.chart j).symm y) ∘ (S.A.chart j).symm) y ∧
      levi ((S.potT a t).φ ((S.A.chart j).symm y) ∘ (S.A.chart j).symm) y w = 0 := by
  set p : S.X := (S.A.chart j).symm y with hp
  have hU : p ∈ (S.th a).U p := (S.th a).mem_U p
  have hth : ContDiffAt ℝ 2 ((S.th a).φ p ∘ (S.A.chart j).symm) y := by
    have hs := (S.sing a).1.1 p j
    have hmem : (S.A.chart j).target ∩ (S.A.chart j).symm ⁻¹' (S.th a).U p ∈ 𝓝 y :=
      ((S.A.chart j).isOpen_inter_preimage_symm ((S.th a).isOpen_U p)).mem_nhds ⟨hy, hU⟩
    exact (hs.contDiffAt hmem).of_le (by first | exact WithTop.coe_le_coe.mpr le_top | simp)
  have hG : ContDiffAt ℝ 2 ((S.potT a t).φ p ∘ (S.A.chart j).symm) y :=
    hth.add (contDiffAt_phT S a ht ht' j hy)
  refine ⟨hG, ?_⟩
  have hmemU : y ∈ (S.A.chart j).target ∩ (S.A.chart j).symm ⁻¹' (S.potT a t).U p :=
    ⟨hy, hU, trivial⟩
  have h1 := (h t).2 p j y hmemU w
  have h2 := (h t).1 p j y hmemU w
  have heq : ((S.potT a t).rsmul (-1)).φ p ∘ (S.A.chart j).symm =
      fun z => (fun _ => (0 : ℝ)) z + (-1) * ((S.potT a t).φ p ∘ (S.A.chart j).symm) z := by
    funext z
    simp [LocPot.rsmul]
  rw [heq, levi_add_smul (-1) contDiffAt_const hG w] at h2
  have h0 : levi (fun _ : Fin e → ℂ => (0 : ℝ)) y w = 0 := by simp [levi]
  rw [h0] at h2
  linarith
end GlobalTheory.CompanionTheory.Ar.FlatBound
