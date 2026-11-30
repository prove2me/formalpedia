-- Prove2me | solution 1 for ReciprocityTheory.AnForm.A.PlurisubharmonicExtension.bad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:08:37.502274+00:00
-- url     : https://prove2.me/submissions/91a154df-cc80-47d3-b10c-24f8cfe6c14c

import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Theorems.hex_b7.hex_fe.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_vext_of_not
import Theorems.hex_1e.hex_4e.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_vext_of_mem
import Theorems.hex_66.hex_f5.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_cont_circ
import Theorems.hex_3b.hex_a2.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_trunc_cobdd
import Theorems.hex_b5.hex_58.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_vext_ge
import Theorems.hex_78.hex_63.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_vext_usc
import Theorems.hex_12.hex_16.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_vext_bdd
import Theorems.hex_5a.hex_4c.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_good
import Theorems.hex_31.hex_6e.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_avg_lim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric Real Filter Topology MeasureTheory
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A ReciprocityTheory.AnForm.A.PlurisubharmonicExtension
open ReciprocityTheory.AnForm.A
variable {D : ℕ} {U : Set (Fin D → ℂ)} {S : Finset (Fin D)} {u : (Fin D → ℂ) → ℝ} {C κ : ℝ}
variable (hU : IsOpen U) (hU1 : U ⊆ ball 0 1) (hc : ContinuousOn u (U \ coordDiv S))
    (hpsh : IsPsh (U \ coordDiv S) u)
    (hg : ∀ z ∈ U \ coordDiv S, u z ≤ C * log (exp 1 + ∑ i ∈ S, log ‖z i‖⁻¹))
include hU hU1 hc hpsh hg
namespace ReciprocityTheory.AnForm.A.PlurisubharmonicExtension
theorem _root_.solution {z w : Fin D → ℂ} (hzU : z ∈ U) (hzA : z ∈ coordDiv S)
    (hD : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → z + ζ • w ∈ U) :
    vext U S u κ z ≤ circleAverage (fun ζ => vext U S u κ (z + ζ • w)) 0 1 := by
  set Dk := (fun ζ : ℂ => z + ζ • w) '' closedBall 0 1 with hDkdef
  have hDk : IsCompact Dk := (isCompact_closedBall _ _).image (by fun_prop)
  have hDkU : Dk ⊆ U := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hD ζ (mem_closedBall_zero_iff.1 hζ)
  obtain ⟨δ, hδ, hth⟩ := hDk.exists_thickening_subset_open hU hDkU
  set K2 := (fun p : (Fin D → ℂ) × ℂ => p.1 + p.2 • w) '' (closedBall z (δ / 2) ×ˢ closedBall 0 1)
    with hK2def
  have hK2 : IsCompact K2 :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image (by fun_prop)
  have hmem : ∀ x ∈ closedBall z (δ / 2), ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → x + ζ • w ∈ K2 := fun x hx ζ hζ =>
    ⟨(x, ζ), ⟨hx, mem_closedBall_zero_iff.2 hζ⟩, rfl⟩
  have hK2U : K2 ⊆ U := by
    rintro _ ⟨⟨x, ζ⟩, ⟨hx, hζ⟩, rfl⟩
    apply hth
    rw [mem_thickening_iff]
    refine ⟨z + ζ • w, ⟨ζ, hζ, rfl⟩, ?_⟩
    have e : dist (x + ζ • w) (z + ζ • w) = dist x z := dist_add_right _ _ _
    show dist (x + ζ • w) (z + ζ • w) < δ
    rw [e]
    have := mem_closedBall.1 hx
    linarith
  obtain ⟨M, hM⟩ := vext_bdd (κ := κ) hU hU1 hc hpsh hg hK2 hK2U
  apply le_of_forall_pos_le_add
  intro ε hε
  have hPK : ∀ᶠ x in 𝓝 z, ∀ θ, x + circleMap 0 1 θ • w ∈ K2 := by
    filter_upwards [closedBall_mem_nhds z (half_pos hδ)] with x hx θ
    exact hmem x hx _ (by rw [norm_circleMap_zero]; simp)
  have hP0K : ∀ θ, z + circleMap 0 1 θ • w ∈ K2 := fun θ =>
    hmem z (mem_closedBall_self (half_pos hδ).le) _ (by rw [norm_circleMap_zero]; simp)
  have hlim := avg_lim (vext_usc (κ := κ) hU hU1 hc hpsh hg) hK2U
    (fun y hy => vext_ge hU hU1 hc hpsh hg (hK2U hy)) hM
    (fun x θ => x + circleMap 0 1 θ • w) (fun θ => z + circleMap 0 1 θ • w)
    (Eventually.of_forall fun x => cont_circ x w 1) (cont_circ z w 1) hPK hP0K
    (fun θ => (continuous_add_const _).tendsto z) (ε := 2 * π * ε) (by positivity)
  rw [vext_of_mem hzA]
  refine limsup_le_of_le (trunc_cobdd hU hU1 hc hpsh hg hzU) ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hlim,
    eventually_nhdsWithin_of_eventually_nhds (closedBall_mem_nhds z (half_pos hδ)),
    self_mem_nhdsWithin] with x h1 hx hxV
  have hg0 := good hU hU1 hc hpsh hg (κ := κ) hxV.2 (w := w)
    (fun ζ hζ => hK2U (hmem x hx ζ hζ))
  rw [vext_of_not hxV.2] at hg0
  have key : ∫ θ in (0 : ℝ)..2 * π, vext U S u κ (x + circleMap 0 1 θ • w) ≤
      (∫ θ in (0 : ℝ)..2 * π, vext U S u κ (z + circleMap 0 1 θ • w)) + 2 * π * ε := h1
  rw [circleAverage_def, smul_eq_mul] at hg0
  rw [circleAverage_def, smul_eq_mul]
  have hpi : 0 < (2 * π)⁻¹ := by positivity
  calc trunc u κ x = max (u x) (-κ) := rfl
    _ ≤ _ := hg0
    _ ≤ (2 * π)⁻¹ * ((∫ θ in (0 : ℝ)..2 * π, vext U S u κ (z + circleMap 0 1 θ • w)) +
          2 * π * ε) := mul_le_mul_of_nonneg_left key hpi.le
    _ = _ := by
        rw [mul_add]
        congr 1
        field_simp
end ReciprocityTheory.AnForm.A.PlurisubharmonicExtension
