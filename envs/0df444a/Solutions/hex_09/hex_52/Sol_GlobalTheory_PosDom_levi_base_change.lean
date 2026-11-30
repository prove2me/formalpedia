-- Prove2me | solution 1 for GlobalTheory.PosDom.levi_base_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:24:27.007171+00:00
-- url     : https://prove2.me/submissions/3db8a480-1d9a-4b5a-9628-f1579e3f9dc5

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_ce.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialMinusSmallMultiplePsh
import Theorems.hex_34.hex_3f.Thm_GlobalTheory_PosDom_two_le_top
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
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
open GlobalTheory GlobalTheory.PosDom
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.PosDom
theorem _root_.solution (A : FinHolAtlas e X) (Q : LocPot X) (hQ : IsPotential A Q) (x p : X)
    (j : Fin A.n) (z : Fin e → ℂ) (hz : z ∈ (A.chart j).target)
    (hx : (A.chart j).symm z ∈ Q.U x) (hp : (A.chart j).symm z ∈ Q.U p) (u : Fin e → ℂ) :
    levi (Q.φ x ∘ (A.chart j).symm) z u = levi (Q.φ p ∘ (A.chart j).symm) z u := by
  set c := A.chart j with hc
  set q := c.symm z with hq
  obtain ⟨W, hWo, hqW, G, hG, hGeq⟩ := hQ.2 x p q ⟨hx, hp⟩
  have hGa : AnalyticAt ℂ (G ∘ c.symm) z := hG j z ⟨hz, hqW⟩
  have hRe : ContDiffAt ℝ 2 (fun w => ((G ∘ c.symm) w).re) z := by
    have := (Complex.reCLM.contDiff (n := 2)).contDiffAt.comp z
      (hGa.restrictScalars (𝕜 := ℝ)).contDiffAt
    simpa [Function.comp_def] using this
  have hQp : ContDiffAt ℝ 2 (Q.φ p ∘ c.symm) z :=
    ((hQ.1 p j).of_le two_le_top).contDiffAt
      ((c.continuousOn_symm.isOpen_inter_preimage c.open_target (Q.isOpen_U p)).mem_nhds ⟨hz, hp⟩)
  have hbase : Q.φ x ∘ c.symm =ᶠ[𝓝 z]
      fun w => (Q.φ p ∘ c.symm) w + 1 * ((G ∘ c.symm) w).re := by
    have hopen : IsOpen (W ∩ Q.U x ∩ Q.U p) := (hWo.inter (Q.isOpen_U x)).inter (Q.isOpen_U p)
    have : ∀ᶠ w in 𝓝 z, c.symm w ∈ W ∩ Q.U x ∩ Q.U p :=
      (c.continuousAt_symm hz).preimage_mem_nhds (hopen.mem_nhds ⟨⟨hqW, hx⟩, hp⟩)
    filter_upwards [this] with w hw
    have := hGeq (c.symm w) hw
    simp only [Function.comp_apply, one_mul]
    linarith
  rw [levi_congr hbase, levi_add_smul 1 hQp hRe, levi_re_analytic hGa]
  ring
end GlobalTheory.PosDom
