-- Prove2me | solution 1 for GlobalTheory.formAt_pos_of_isPosPot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:13:44.346185+00:00
-- url     : https://prove2.me/submissions/25654741-9eb4-4b88-9214-e9967841bdbe

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_e5.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialFormPos
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
open Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (P : LocPot X) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (hP : IsPotential A P)
    (hpos : IsPosPot A P) (hψ : IsCompatChart A ψ) (z : Fin e → ℂ) (hz : z ∈ ψ.target)
    (w : Fin e → ℂ) (hw : w ≠ 0) : 0 < formAt ψ P z w := by
  set x := ψ.symm z with hxdef
  obtain ⟨j, hj⟩ := A.cover x
  set c := A.chart j with hc
  set τ : (Fin e → ℂ) → (Fin e → ℂ) := c ∘ ψ.symm with hτdef
  have hxψ : x ∈ ψ.source := ψ.map_target hz
  have hτa : AnalyticAt ℂ τ z := (hψ j).2 z ⟨hz, hj⟩

  have hnear : ∀ᶠ y in 𝓝 z, y ∈ ψ.target ∧ ψ.symm y ∈ c.source := by
    have h1 : ψ.target ∈ 𝓝 z := ψ.open_target.mem_nhds hz
    have h2 : ψ.symm ⁻¹' c.source ∈ 𝓝 z :=
      (ψ.continuousAt_symm hz).preimage_mem_nhds (c.open_source.mem_nhds hj)
    filter_upwards [h1, h2] with y hy1 hy2
    exact ⟨hy1, hy2⟩
  have hgerm : (P.φ x ∘ ψ.symm) =ᶠ[𝓝 z] ((P.φ x ∘ c.symm) ∘ τ) := by
    filter_upwards [hnear] with y hy
    simp [hτdef, c.left_inv hy.2]
  have hτz : τ z = c x := rfl
  have hτt : τ z ∈ c.target := c.map_source hj
  have hsymm : c.symm (τ z) = x := c.left_inv hj
  have hS : IsOpen (c.target ∩ c.symm ⁻¹' P.U x) := c.isOpen_inter_preimage_symm (P.isOpen_U x)
  have hmemS : τ z ∈ c.target ∩ c.symm ⁻¹' P.U x := ⟨hτt, by simp [hsymm, P.mem_U x]⟩
  have hsm : ContDiffAt ℝ 2 (P.φ x ∘ c.symm) (τ z) :=
    (((hP.1 x j).contDiffAt (hS.mem_nhds hmemS))).of_le (WithTop.coe_le_coe.2 le_top)
  have hlevi : levi (P.φ x ∘ ψ.symm) z w = levi (P.φ x ∘ c.symm) (τ z) (fderiv ℂ τ z w) := by
    rw [levi_congr hgerm w]
    exact levi_comp w hτa hsm

  set σ : (Fin e → ℂ) → (Fin e → ℂ) := ψ ∘ c.symm with hσdef
  have hσa : AnalyticAt ℂ σ (τ z) := (hψ j).1 (τ z) ⟨hτt, show c.symm (τ z) ∈ ψ.source by rw [hsymm]; exact hxψ⟩
  have hid : (σ ∘ τ) =ᶠ[𝓝 z] id := by
    filter_upwards [hnear] with y hy
    simp [hσdef, hτdef, c.left_inv hy.2, ψ.right_inv hy.1]
  have hD : (fderiv ℂ σ (τ z)).comp (fderiv ℂ τ z) = ContinuousLinearMap.id ℂ _ := by
    rw [← fderiv_comp z hσa.differentiableAt hτa.differentiableAt, hid.fderiv_eq, fderiv_id]
  have hne : fderiv ℂ τ z w ≠ 0 := by
    intro h0
    apply hw
    have := congrArg (fun L => L w) hD
    simpa [h0] using this.symm
  have hlp : 0 < levi (P.φ x ∘ c.symm) (τ z) (fderiv ℂ τ z w) :=
    hpos x j (τ z) hmemS _ hne
  unfold formAt
  rw [← hxdef, hlevi]
  have := Real.pi_pos
  positivity
end GlobalTheory
