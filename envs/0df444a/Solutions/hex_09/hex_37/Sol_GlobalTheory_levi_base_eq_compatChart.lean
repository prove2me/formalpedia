-- Prove2me | solution 1 for GlobalTheory.levi_base_eq_compatChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:18:22.473813+00:00
-- url     : https://prove2.me/submissions/a3c3eba0-62ea-46f2-bec7-9ae9683712e1

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_3f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormAtContinuous
import Theorems.hex_8f.hex_0e.Thm_GlobalTheory_isPotential_contDiffAt_compatChart_base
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
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X]
    (A : FinHolAtlas e X) (P : LocPot X) (hP : IsPotential A P)
    (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (hψ : IsCompatChart A ψ) (x0 : X)
    (z : Fin e → ℂ) (hz : z ∈ ψ.target) (hzx : ψ.symm z ∈ P.U x0) (w : Fin e → ℂ) :
    levi (P.φ (ψ.symm z) ∘ ψ.symm) z w = levi (P.φ x0 ∘ ψ.symm) z w := by
  set y := ψ.symm z with hy
  obtain ⟨W, hWo, hyW, G, hG, hGeq⟩ := hP.2 y x0 y ⟨P.mem_U y, hzx⟩
  obtain ⟨j, hj⟩ := A.cover y
  have hcj : AnalyticAt ℂ (A.chart j ∘ ψ.symm) z := (hψ j).2 z ⟨hz, hj⟩
  have hGj : AnalyticAt ℂ (G ∘ (A.chart j).symm) ((A.chart j ∘ ψ.symm) z) := by
    apply hG j
    refine ⟨(A.chart j).map_source hj, ?_⟩
    simp only [Function.comp_apply, Set.mem_preimage, ← hy, (A.chart j).left_inv hj]
    exact hyW
  have hsrc : ∀ᶠ z' in 𝓝 z, ψ.symm z' ∈ (A.chart j).source :=
    (ψ.continuousAt_symm hz).eventually ((A.chart j).open_source.mem_nhds hj)
  have hGa : AnalyticAt ℂ (G ∘ ψ.symm) z := by
    refine (hGj.comp hcj).congr ?_
    filter_upwards [hsrc] with z' hz'
    simp only [Function.comp_apply, (A.chart j).left_inv hz']
  have hΩ : ContDiffAt ℝ 2 (P.φ x0 ∘ ψ.symm) z :=
    (isPotential_contDiffAt_compatChart_base A P hP ψ hψ x0 z hz hzx).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hRe : ContDiffAt ℝ 2 (fun z' => ((G ∘ ψ.symm) z').re) z := by
    have := (Complex.reCLM.contDiff (n := 2)).contDiffAt.comp z
      (hGa.restrictScalars (𝕜 := ℝ)).contDiffAt
    simpa [Function.comp_def] using this
  have hbase : P.φ y ∘ ψ.symm =ᶠ[𝓝 z]
      fun z' => (P.φ x0 ∘ ψ.symm) z' + 1 * ((G ∘ ψ.symm) z').re := by
    have hopen : IsOpen (W ∩ P.U y ∩ P.U x0) := (hWo.inter (P.isOpen_U y)).inter (P.isOpen_U x0)
    have : ∀ᶠ z' in 𝓝 z, ψ.symm z' ∈ W ∩ P.U y ∩ P.U x0 :=
      (ψ.continuousAt_symm hz).preimage_mem_nhds
        (hopen.mem_nhds ⟨⟨hyW, P.mem_U y⟩, hzx⟩)
    filter_upwards [this] with z' hz'
    have := hGeq (ψ.symm z') hz'
    simp only [Function.comp_apply, one_mul]
    linarith
  rw [levi_congr hbase, levi_add_smul 1 hΩ hRe, levi_re_analytic hGa]
  ring
end GlobalTheory
