-- Prove2me | solution 1 for GlobalTheory.PoincareTrunc.exists_exact_truncation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:22:29.908553+00:00
-- url     : https://prove2.me/submissions/9bf39e97-b520-44be-9296-36409f4d7891

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_5b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSet
import Definitions.hex_88.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialBoundarySmoothStatement
import Definitions.hex_4f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialPshStatement
import Definitions.hex_71.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySublevelClosureComplementStatement
import Definitions.hex_6e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPshExhaustionWeights
import Theorems.hex_26.hex_8a.Thm_GlobalTheory_QuasiPshTruncation_levi_add_const
import Theorems.hex_eb.hex_c2.Thm_GlobalTheory_QuasiPshTruncation_levi_nonneg_add_comp
import Theorems.hex_c8.hex_0d.Thm_GlobalTheory_QuasiPshTruncation_regMax_slice
import Theorems.hex_c8.hex_c6.Thm_GlobalTheory_RegularisedMaxTwo_exists_regMaxTwo
import Theorems.hex_d7.hex_77.Thm_P2M_GlobalTheory_QuasiPshTruncation_two_le_inf__f404735dec91
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory GlobalTheory.PoincareTrunc
open Filter Topology
open scoped ContDiff
namespace GlobalTheory.PoincareTrunc
theorem _root_.solution : ∀ (e : ℕ) (X : Type) [TopologicalSpace X]
    (A : FinHolAtlas e X) (Om : LocPot X) (Z : Set X) (u : X → ℝ) (M : ℝ), 2 ≤ M → IsClosed Z →
    IsPotential A Om → IsPsh A Om → A.SmoothOn Zᶜ u → (∀ x ∈ Zᶜ, u x ≤ 0) →
    (∀ x j, ∀ y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' (Om.U x ∩ Zᶜ), ∀ w : Fin e → ℂ,
      0 ≤ levi ((fun z => Om.φ x z + u z) ∘ (A.chart j).symm) y w) →
    (∀ a : ℝ, closure {x | x ∈ Zᶜ ∧ -a ≤ u x} ⊆ Zᶜ) →
    ∃ v : X → ℝ, A.Smooth v ∧ IsPsh A (Om + LocPot.ofFun v) ∧
      (∀ x ∈ Zᶜ, u x ≤ v x ∧ v x ≤ 0) ∧ ∀ x ∈ Zᶜ, -M + 2 ≤ u x → v x = u x := by
  intro e X _ A Om Z u M hM hZ hpot hpsh hsm hneg hlevi hcl
  obtain ⟨m, hmC, hmconv, hmmono, hmb, hm1, hm2, hmtr⟩ :=
    GlobalTheory.RegularisedMaxTwo.exists_regMaxTwo (1 / 4) (by norm_num)
  set c : ℝ := -M + 1 with hc
  set G : ℝ → ℝ := fun t => m (t, c) - 0 with hG
  obtain ⟨hGC, hG1, hG1', hG2⟩ := GlobalTheory.QuasiPshTruncation.regMax_slice hmC hmconv hmmono hmtr c 0
  have hGC2 : ContDiff ℝ 2 G := hGC.of_le GlobalTheory.QuasiPshTruncation.two_le_inf'
  have hGlow : ∀ t, t + 1 / 2 ≤ c → G t = c := by
    intro t ht
    simp only [hG]
    rw [hm2 t c (by linarith)]
    ring
  classical
  let v : X → ℝ := fun x => if x ∈ Z then c else G (u x)
  set K := closure {x | x ∈ Zᶜ ∧ -M ≤ u x} with hKdef
  have hK : K ⊆ Zᶜ := hcl M
  have hKc : IsOpen Kᶜ := isClosed_closure.isOpen_compl
  have hvK : ∀ x ∈ Kᶜ, v x = c := by
    intro x hx
    by_cases hxZ : x ∈ Z
    · simp [v, hxZ]
    · have hux : u x < -M := by
        by_contra h
        push_neg at h
        exact hx (subset_closure ⟨hxZ, h⟩)
      simp only [v, hxZ, if_false]
      exact hGlow _ (by linarith)
  have hvZ : ∀ x ∈ Zᶜ, v x = G (u x) := by
    intro x hx
    have hx' : x ∉ Z := hx
    simp [v, hx']
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · intro j y hy
    apply ContDiffAt.contDiffWithinAt
    have hyt : y ∈ (A.chart j).target := hy.1
    by_cases hp : (A.chart j).symm y ∈ Z
    · have hO := (A.chart j).isOpen_inter_preimage_symm hKc
      have hyO : y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' Kᶜ :=
        ⟨hyt, fun h => hK h hp⟩
      have hev : (v ∘ (A.chart j).symm) =ᶠ[𝓝 y] fun _ => c := by
        filter_upwards [hO.mem_nhds hyO] with y' hy' using hvK _ hy'.2
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hO := (A.chart j).isOpen_inter_preimage_symm hZ.isOpen_compl
      have hyO : y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' Zᶜ := ⟨hyt, hp⟩
      have hu : ContDiffAt ℝ ∞ (u ∘ (A.chart j).symm) y := (hsm j).contDiffAt (hO.mem_nhds hyO)
      have hev : (v ∘ (A.chart j).symm) =ᶠ[𝓝 y] G ∘ (u ∘ (A.chart j).symm) := by
        filter_upwards [hO.mem_nhds hyO] with y' hy' using hvZ _ hy'.2
      exact (hGC.contDiffAt.comp y hu).congr_of_eventuallyEq hev
  · intro x j y hy w
    have hyt : y ∈ (A.chart j).target := hy.1
    have hyU : (A.chart j).symm y ∈ Om.U x := hy.2.1
    have hOφ := (A.chart j).isOpen_inter_preimage_symm (Om.isOpen_U x)
    have hφ : ContDiffAt ℝ 2 (Om.φ x ∘ (A.chart j).symm) y :=
      ((hpot.1 x j).contDiffAt (hOφ.mem_nhds ⟨hyt, hyU⟩)).of_le
        GlobalTheory.QuasiPshTruncation.two_le_inf'
    have hφ0 : 0 ≤ levi (Om.φ x ∘ (A.chart j).symm) y w := hpsh x j y ⟨hyt, hyU⟩ w
    show 0 ≤ levi ((fun z => Om.φ x z + v z) ∘ (A.chart j).symm) y w
    by_cases hp : (A.chart j).symm y ∈ Z
    · have hO := (A.chart j).isOpen_inter_preimage_symm hKc
      have hyO : y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' Kᶜ :=
        ⟨hyt, fun h => hK h hp⟩
      have hev : ((fun z => Om.φ x z + v z) ∘ (A.chart j).symm) =ᶠ[𝓝 y]
          fun z => (Om.φ x ∘ (A.chart j).symm) z + c := by
        filter_upwards [hO.mem_nhds hyO] with y' hy'
        simp only [Function.comp_apply, hvK _ hy'.2]
      rw [levi_congr hev, GlobalTheory.QuasiPshTruncation.levi_add_const]
      exact hφ0
    · have hO := (A.chart j).isOpen_inter_preimage_symm hZ.isOpen_compl
      have hyO : y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' Zᶜ := ⟨hyt, hp⟩
      have hu : ContDiffAt ℝ 2 (u ∘ (A.chart j).symm) y :=
        ((hsm j).contDiffAt (hO.mem_nhds hyO)).of_le GlobalTheory.QuasiPshTruncation.two_le_inf'
      have hev : ((fun z => Om.φ x z + v z) ∘ (A.chart j).symm) =ᶠ[𝓝 y]
          fun z => (Om.φ x ∘ (A.chart j).symm) z + G ((u ∘ (A.chart j).symm) z) := by
        filter_upwards [hO.mem_nhds hyO] with y' hy'
        simp only [Function.comp_apply, hvZ _ hy'.2]
      rw [levi_congr hev]
      exact GlobalTheory.QuasiPshTruncation.levi_nonneg_add_comp hφ hu hGC2 (hG1 _) (hG1' _) (hG2 _) hφ0
        (hlevi x j y ⟨hyt, hyU, hp⟩ w)
  · intro x hx
    rw [hvZ x hx]
    simp only [hG, sub_zero]
    have hb := hmb (u x) c
    have hu := hneg x hx
    refine ⟨le_trans (le_max_left _ _) hb.1, ?_⟩
    by_cases h : c + 2 * (1 / 4) ≤ u x
    · rw [hm1 (u x) c h]; exact hu
    · push_neg at h
      have : max (u x) c ≤ c + 1 / 2 := max_le (by linarith) (by linarith)
      linarith [hb.2]
  · intro x hx hux
    rw [hvZ x hx]
    simp only [hG, sub_zero]
    rw [hm1 (u x) c (by linarith)]
end GlobalTheory.PoincareTrunc
