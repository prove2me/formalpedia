-- Prove2me | solution 1 for GroundTheory.Global.hasDirichletDensity_chebotarevSet_isConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:31:03.657301+00:00
-- url     : https://prove2.me/submissions/3d8ddac3-42c6-4216-9417-8a4c904947b4

import Mathlib
import Definitions.hex_2d.hex_ed.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevCount
import Definitions.hex_ff.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevAbelian
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_78.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_Chebotarev
import Theorems.hex_66.hex_a4.Thm_GroundTheory_Global_primeIdealZetaSum_eq_mul_of_card_fiber
import Theorems.hex_65.hex_7b.Thm_GroundTheory_Global_hasDirichletDensity_deuringSet
import Theorems.hex_e6.hex_7e.Thm_GroundTheory_Global_absNorm_eq_of_inertiaDeg_eq_one
import Theorems.hex_9a.hex_27.Thm_GroundTheory_Global_card_fiber_deuringSet_mul_orderOf
import Theorems.hex_1c.hex_7f.Thm_GroundTheory_Global_tendsto_primeIdealZetaSum_univ_atTop
import Theorems.hex_ac.hex_d5.Thm_GroundTheory_Global_tendsto_primeIdealZetaSum_univ_div_univ
import Theorems.hex_40.hex_3d.Thm_GroundTheory_Global_under_mem_chebotarevSet
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IntermediateField AdeleBaseChange Filter Topology Set
noncomputable section
universe u
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
namespace GroundTheory.Global
theorem _root_.solution (σ : Gal(L/K)) :
    (chebotarevSet {τ : Gal(L/K) | IsConj σ τ}).HasDirichletDensity
      (1 / Nat.card (Subgroup.centralizer {σ})) := by
  set E := fixedField (Subgroup.zpowers σ)
  set T := chebotarevSet {τ : Gal(L/K) | IsConj σ τ}
  set A := deuringSet σ
  set n := Nat.card (Subgroup.centralizer {σ}) / orderOf σ with hndef
  have hm : 0 < orderOf σ := orderOf_pos σ
  have hle : Subgroup.zpowers σ ≤ Subgroup.centralizer {σ} :=
    Subgroup.zpowers_le.2 (Subgroup.mem_centralizer_singleton_iff.2 rfl)
  have hZ : n * orderOf σ = Nat.card (Subgroup.centralizer {σ}) := by
    refine Nat.div_mul_cancel ?_
    rw [← Nat.card_zpowers]
    exact Subgroup.card_dvd_of_le hle
  have hn : n ≠ 0 := by
    intro h
    rw [h, zero_mul] at hZ
    exact Nat.card_pos.ne' hZ.symm
  have hcard : ∀ v ∈ T, Nat.card {u // u ∈ A ∧ HeightOneSpectrum.under (𝓞 K) u = v} = n :=
    fun v hv ↦ Nat.eq_of_mul_eq_mul_right hm ((card_fiber_deuringSet_mul_orderOf σ hv).trans hZ.symm)
  have hsum : ∀ s : ℝ, 1 < s → A.primeIdealZetaSum s = n * T.primeIdealZetaSum s := fun s hs ↦
    primeIdealZetaSum_eq_mul_of_card_fiber (HeightOneSpectrum.under (𝓞 K))
      (fun u hu ↦ under_mem_chebotarevSet σ hu)
      (fun u hu ↦ absNorm_eq_of_inertiaDeg_eq_one u hu.1) hn hcard hs
  have hA := hasDirichletDensity_deuringSet σ
  have hEK := tendsto_primeIdealZetaSum_univ_div_univ E K
  have hEpos := (tendsto_primeIdealZetaSum_univ_atTop E).eventually_gt_atTop 0
  have hKpos := (tendsto_primeIdealZetaSum_univ_atTop K).eventually_gt_atTop 0
  unfold Set.HasDirichletDensity at hA ⊢
  have hlim := (hA.const_mul (n : ℝ)⁻¹).mul hEK
  have hval : (n : ℝ)⁻¹ * (1 / orderOf σ) * 1 = 1 / Nat.card (Subgroup.centralizer {σ}) := by
    rw [← hZ]
    push_cast
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have : (orderOf σ : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hEpos, hKpos] with s hs hE hK
  rw [hsum s hs]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp
end GroundTheory.Global
