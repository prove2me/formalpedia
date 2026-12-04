-- Prove2me | solution 1 for PI.HwFix.UnitaryGroupMassFormula.hwFixedEx_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:39:11.708268+00:00
-- url     : https://prove2.me/submissions/44597b04-0a2c-4235-839c-08d2233410cd

import Definitions.hex_b2.hex_2c.Def_Formalism_PeriodIntegrals_HwFixedLine
import Definitions.hex_96.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_MonomialMemGe
import Definitions.hex_57.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_HwFixedExMain
import Theorems.hex_53.hex_f2.Thm_PI_HwFix_UnitaryGroupMassFormula_trAct_tor
import Theorems.hex_4e.hex_35.Thm_PI_HwFix_UnitaryGroupMassFormula_detTwK_ne
import Theorems.hex_6f.hex_3d.Thm_PI_HwFix_UnitaryGroupMassFormula_detTwK_uni
import Theorems.hex_d5.hex_45.Thm_PI_HwFix_UnitaryGroupMassFormula_uni_X
import Theorems.hex_5c.hex_c9.Thm_PI_HwFix_UnitaryGroupMassFormula_vv_bound
import Theorems.hex_43.hex_0a.Thm_PI_HwFix_UnitaryGroupMassFormula_coeffs_mem
import Theorems.hex_48.hex_14.Thm_PI_HwFix_UnitaryGroupMassFormula_mem_Ge
import Theorems.hex_20.hex_34.Thm_PI_HwFix_UnitaryGroupMassFormula_sc_eq_sum
import Theorems.hex_29.hex_75.Thm_PI_HwFix_UnitaryGroupMassFormula_uni_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial Matrix
open PI PI.HwFix PI.HwFix.UnitaryGroupMassFormula
namespace PI.HwFix.UnitaryGroupMassFormula
theorem _root_.solution : HwFixedEx := by
  classical
  intro ι _ n lam S hS hstab
  obtain ⟨D, hD⟩ := vv_bound lam
  let w := wt ι n
  let S' : Submodule ℂ (Pol ℂ ι n) := S.map (VV ℂ lam).subtype
  have hS'VV : ∀ F ∈ S', F ∈ VV ℂ lam := by
    intro F hF
    obtain ⟨x, _, rfl⟩ := Submodule.mem_map.mp hF
    exact x.2
  have hS'act : ∀ g F, F ∈ S' → actP lam g F ∈ S' := by
    intro g F hF
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hF
    exact Submodule.mem_map.mpr ⟨rhoK lam g x, hstab g x hx, rfl⟩
  have hS'tor : ∀ s : ℂˣ, ∀ F ∈ S', sc w (s : ℂ) F ∈ S' := by
    intro s F hF
    have h := S'.smul_mem (detTwK lam (fun _ : ι => tor n s))⁻¹ (hS'act (fun _ => tor n s) F hF)
    rw [actP, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ (detTwK_ne lam _), one_smul,
      AlgHom.toLinearMap_apply, trAct_tor] at h
    exact h
  have hS'P : ∀ F ∈ S', ∀ k, weightedHomogeneousComponent w k F ∈ S' := by
    intro F hF k
    by_cases hk : k < F.support.sup (Finsupp.weight w) + 1
    · refine coeffs_mem S' _ (fun j => weightedHomogeneousComponent w j F) ?_ k hk
      intro c hc
      have h := hS'tor (Units.mk0 c hc) F hF
      rwa [Units.val_mk0, sc_eq_sum w c F (F.support.sup (Finsupp.weight w) + 1)
        (fun m hm => Nat.lt_succ_of_le (Finset.le_sup hm))] at h
    · have h0 : weightedHomogeneousComponent w k F = 0 := by
        ext m
        rw [coeff_weightedHomogeneousComponent, coeff_zero]
        split_ifs with h
        · by_contra hc
          have := Finset.le_sup (f := Finsupp.weight w) (mem_support_iff.mpr hc)
          omega
        · rfl
      rw [h0]
      exact S'.zero_mem
  obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  have hx0' : (x : Pol ℂ ι n) ≠ 0 := fun h => hx0 (Subtype.ext h)
  obtain ⟨m0, hm0⟩ := MvPolynomial.ne_zero_iff.mp hx0'
  let good : ℕ → Prop := fun k => ∃ G ∈ S', weightedHomogeneousComponent w k G ≠ 0
  have hxS' : (x : Pol ℂ ι n) ∈ S' := Submodule.mem_map.mpr ⟨x, hxS, rfl⟩
  have hgood0 : good (Finsupp.weight w m0) := by
    refine ⟨x, hxS', fun h => hm0 ?_⟩
    have := congrArg (coeff m0) h
    rwa [coeff_weightedHomogeneousComponent, if_pos rfl, coeff_zero] at this
  have hbound : ∀ k, good k → k ≤ D := by
    rintro k ⟨G, hG, hne⟩
    by_contra h
    exact hne (hD G (hS'VV G hG) k (by omega))
  obtain ⟨G, hG, hGne⟩ : good (Nat.findGreatest good D) := Nat.findGreatest_spec (hbound _ hgood0) hgood0
  have hmax : ∀ k, Nat.findGreatest good D < k → ∀ F ∈ S', weightedHomogeneousComponent w k F = 0 := by
    intro k hk F hF
    by_cases hkD : k ≤ D
    · by_contra hne
      exact Nat.findGreatest_is_greatest hk hkD ⟨F, hF, hne⟩
    · exact hD F (hS'VV F hF) k (by omega)
  have hvGe : weightedHomogeneousComponent w (Nat.findGreatest good D) G ∈ Ge w (Nat.findGreatest good D) := by
    rw [mem_Ge]
    intro m hm
    rw [coeff_weightedHomogeneousComponent, if_neg (ne_of_lt hm)]
  obtain ⟨v0, hv0S, hv0⟩ := Submodule.mem_map.mp (hS'P G hG (Nat.findGreatest good D))
  refine ⟨v0, hv0S, fun h => hGne ?_, ?_⟩
  · rw [← hv0, h, map_zero]
  · intro g hg
    apply Subtype.ext
    show actP lam g (v0 : Pol ℂ ι n) = v0
    have hv0' : ((v0 : VV ℂ lam) : Pol ℂ ι n) = weightedHomogeneousComponent w (Nat.findGreatest good D) G := hv0
    rw [hv0', actP, LinearMap.smul_apply, detTwK_uni lam g hg, one_smul, AlgHom.toLinearMap_apply]
    have hd := uni_step w (trAct g) (uni_X g hg) _ _ hvGe
    have hd' : trAct g (weightedHomogeneousComponent w (Nat.findGreatest good D) G) -
        weightedHomogeneousComponent w (Nat.findGreatest good D) G ∈ S' := by
      refine S'.sub_mem ?_ (hS'P G hG _)
      have := hS'act g _ (hS'P G hG (Nat.findGreatest good D))
      rwa [actP, LinearMap.smul_apply, detTwK_uni lam g hg, one_smul, AlgHom.toLinearMap_apply] at this
    rw [← sub_eq_zero]
    ext m
    rw [coeff_zero]
    by_cases hm : Finsupp.weight w m < Nat.findGreatest good D + 1
    · exact mem_Ge.1 hd m hm
    · have := congrArg (coeff m) (hmax (Finsupp.weight w m) (by omega) _ hd')
      rwa [coeff_weightedHomogeneousComponent, if_pos rfl, coeff_zero] at this
end PI.HwFix.UnitaryGroupMassFormula
