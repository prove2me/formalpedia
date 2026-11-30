-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.locGen_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:40:32.415901+00:00
-- url     : https://prove2.me/submissions/76185ddb-3934-4564-bb49-2396b4cc5132

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_68.hex_5d.Thm_Formalism_MainNotions_BridgeLemma_isOpen_Uw
import Theorems.hex_6b.hex_b9.Thm_Formalism_MainNotions_BridgeLemma_Uw_eq
import Theorems.hex_cb.hex_5a.Thm_Formalism_MainNotions_BridgeLemma_bad_finite
import Theorems.hex_db.hex_fd.Thm_Formalism_MainNotions_BridgeLemma_diff_fwd
import Theorems.hex_a9.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_diff_bwd
import Theorems.hex_b1.hex_c3.Thm_Formalism_MainNotions_BridgeLemma_memLocalizedAt_inv
import Theorems.hex_66.hex_ac.Thm_Formalism_MainNotions_BridgeLemma_exists_val_eq
import Theorems.hex_dd.hex_cc.Thm_Formalism_MainNotions_BridgeLemma_unit_of
import Theorems.hex_a6.hex_0d.Thm_Formalism_MainNotions_BridgeLemma_mem_dual_iff
import Theorems.hex_eb.hex_a8.Thm_Formalism_MainNotions_BridgeLemma_vlt_iff
import Theorems.hex_10.hex_d2.Thm_Formalism_FourierDecayAlt_P_A5x7_int_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_85.hex_74.Thm_Formalism_MainNotions_BridgeLemma_O_scal
import Theorems.hex_a3.hex_38.Thm_Formalism_MainNotions_BridgeLemma_alg_mem_O
import Theorems.hex_ee.hex_f6.Thm_Formalism_MainNotions_BridgeLemma_int_iff
import Theorems.hex_28.hex_1b.Thm_Formalism_MainNotions_BridgeLemma_memLocalization_mul
import Theorems.hex_fd.hex_fd.Thm_Formalism_MainNotions_BridgeLemma_memLocalization_of_mem
import Theorems.hex_7e.hex_ef.Thm_Formalism_MainNotions_BridgeLemma_scal_iff
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f4.hex_9c.Thm_P2M_Formalism_MainNotions_BridgeLemma__E_alg_74cdad4e54d7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} (A : ∀ p : HeightOneSpectrum (𝓞 F), LocAt F E sig p) (δ : ∀ p, (A p).Fp)
variable {A δ}
variable (H : DiffHyp A δ)
include H
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (p : HeightOneSpectrum (𝓞 F)) :
    ∃ c : F, valuation (A p).Fp ((A p).ιF c) = valuation (A p).Fp (δ p) ∧
      LocGen p ((differentIdeal ℤ (𝓞 E) : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E) (algebraMap F E c) := by
  have hdd : ((differentIdeal ℤ (𝓞 E) : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E) =
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E))⁻¹ := coeIdeal_differentIdeal ℤ ℚ E (𝓞 E)
  set I : FractionalIdeal (𝓞 E)⁰ E := FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) with hIdef
  have hI0 : I ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ (one_ne_zero : (1 : FractionalIdeal (𝓞 E)⁰ E) ≠ 0)
  have hδ := H.hδ p
  have hvδ : valuation (A p).Fp (δ p) ≠ 0 := (Valuation.ne_zero_iff _).2 hδ
  obtain ⟨c, hc⟩ := exists_val_eq (A := A) (δ := δ) p hδ
  have hιc : (A p).ιF c ≠ 0 := by
    intro h0; rw [h0, map_zero] at hc; exact hvδ hc.symm
  have hc0 : c ≠ 0 := by
    rintro rfl; exact hιc (map_zero _)
  have hac : algebraMap F E c ≠ 0 := by
    rw [Ne, map_eq_zero]; exact hc0
  refine ⟨c, hc, ?_⟩

  have hb : atP p I⁻¹ (algebraMap F E c) := by
    refine memLocalizedAt_inv p I hI0 _ fun x hx => ?_
    rw [← int_iff (A p) H.hinv H.hfix, map_mul, ιE_alg, mul_comm]
    have h1 := diff_fwd H x ((mem_dual_iff x).1 hx) p
    rw [mul_comm] at h1
    exact (scal_iff (A p) ((A p).O : Set (A p).Ep) (O_scal _) _ _ hιc hδ hc _).2 h1

  have hcinv : atP p I (algebraMap F E c)⁻¹ := by
    obtain ⟨π0, hπ0, hπ00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot p.ne_bot
    set ϖ : (A p).Fp := (A p).ιF (π0 : F) with hϖdef
    have hϖ : valuation (A p).Fp ϖ < 1 := (vlt_iff p _).2 ((p.valuation_lt_one_iff_mem π0).2 hπ0)
    have hϖ0 : ϖ ≠ 0 := by
      rw [hϖdef, Ne, map_eq_zero]
      exact fun h => hπ00 (by exact_mod_cast h)
    have := H.top p
    obtain ⟨x0, hx0⟩ := H.sa
      (Function.update (fun p' => Uw A δ p' ((A p').ιE 1)) p
        ((A p).O.toAddSubgroup.comap (AddMonoidHom.mulLeft (algebraMap _ _ (δ p * ϖ⁻¹)))))
      (by
        intro p'
        by_cases hne : p' = p
        · subst hne; rw [Function.update_self]
          exact (H.opn p').preimage (continuous_const_mul _)
        · rw [Function.update_of_ne hne]; exact isOpen_Uw H _ _)
      (by
        refine ((bad_finite H 1).insert p).subset ?_
        intro p' hp'
        by_cases hne : p' = p
        · exact Set.mem_insert_iff.2 (Or.inl hne)
        · refine Set.mem_insert_iff.2 (Or.inr fun hmem => hp' ?_)
          rw [Function.update_of_ne hne]; exact Uw_eq p' _ hmem)
      (Function.update (fun _ => 0) p (algebraMap _ _ (δ p)⁻¹))
      (by
        refine (Set.finite_singleton p).subset ?_
        intro p' hp'
        by_contra hne
        apply hp'
        rw [Function.update_of_ne hne]
        exact (A p').O.zero_mem)
    have h1 : algebraMap _ _ (δ p * ϖ⁻¹) * ((A p).ιE x0 - algebraMap _ _ (δ p)⁻¹) ∈ (A p).O := by
      have := hx0 p
      rwa [Function.update_self, Function.update_self] at this
    set o := algebraMap (A p).Fp (A p).Ep (δ p * ϖ⁻¹) * ((A p).ιE x0 - algebraMap _ _ (δ p)⁻¹) with ho
    have e1 : algebraMap (A p).Fp (A p).Ep ϖ * algebraMap (A p).Fp (A p).Ep ϖ⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hϖ0, map_one]
    have e2 : algebraMap (A p).Fp (A p).Ep (δ p) * algebraMap (A p).Fp (A p).Ep (δ p)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hδ, map_one]
    have hw : (A p).ιE x0 * algebraMap _ _ (δ p) = 1 + algebraMap _ _ ϖ * o := by
      rw [ho, map_mul]
      linear_combination (-(algebraMap (A p).Fp (A p).Ep (δ p) * ((A p).ιE x0 - algebraMap _ _ (δ p)⁻¹))) * e1 + e2
    have hall : ∀ p', (A p').ιE x0 * algebraMap _ _ (δ p') ∈ (A p').O := by
      intro p'
      by_cases hne : p' = p
      · subst hne
        rw [hw]
        refine (A p').O.add_mem (A p').O.one_mem ((A p').O.mul_mem (alg_mem_O _ _ ?_) h1)
        rw [Valuation.mem_integer_iff]; exact hϖ.le
      · have := hx0 p'
        rw [Function.update_of_ne hne, Function.update_of_ne hne, sub_zero] at this
        have h2 : (A p').ιE 1 * algebraMap _ _ (δ p') * (A p').ιE x0 ∈ (A p').O := this.2
        rw [map_one, one_mul, mul_comm] at h2
        exact h2
    have hx0I : x0 ∈ I := (mem_dual_iff x0).2 (diff_bwd H x0 hall)
    obtain ⟨w', hw'O, hw'⟩ := unit_of H p ϖ hϖ0 hϖ o h1
    rw [← hw] at hw'
    have hx00 : x0 ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul, zero_mul] at hw'
      exact zero_ne_one hw'
    have hinv : (A p).ιE x0⁻¹ = algebraMap _ _ (δ p) * w' := by
      have e3 : (A p).ιE x0⁻¹ * (A p).ιE x0 = 1 := by rw [← map_mul, inv_mul_cancel₀ hx00, map_one]
      linear_combination (-((A p).ιE x0⁻¹)) * hw' + (algebraMap _ _ (δ p) * w') * e3
    have h3 : atP p (1 : FractionalIdeal (𝓞 E)⁰ E) ((algebraMap F E c)⁻¹ * x0⁻¹) := by
      rw [← int_iff (A p) H.hinv H.hfix, map_mul, hinv, ← map_inv₀, ιE_alg, map_inv₀, ← mul_assoc, ← map_mul]
      refine (A p).O.mul_mem (alg_mem_O _ _ ?_) hw'O
      rw [Valuation.mem_integer_iff, map_mul, map_inv₀, hc, inv_mul_cancel₀ hvδ]
    have h4 := memLocalization_mul h3 (memLocalization_of_mem (p := p) hx0I)
    rwa [one_mul, mul_assoc, inv_mul_cancel₀ hx00, mul_one] at h4
  rw [hdd]
  refine ⟨hac, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have := memLocalization_mul hx hcinv
    rwa [inv_mul_cancel₀ hI0, ← div_eq_mul_inv] at this
  · have := memLocalization_mul hx hb
    rwa [one_mul, div_mul_cancel₀ _ hac] at this
end Formalism.MainNotions.BridgeLemma
