-- Prove2me | Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
-- name    : Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T07:41:07.753878+00:00
-- url     : https://prove2.me/theorems/4f4a8c1d-dc98-41bf-94ea-4bc17b8466f4
-- title:
--   Ray Principal Ideals
-- statement:
--   Definitions and structural lemmas for Ray Principal Ideals, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/RayPrincipalIdeals.lean

import Mathlib
import Definitions.hex_3c.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SmulCommClassGalIntegers
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K]
def idealsPrimeTo (𝔪 : Ideal (𝓞 K)) : Subgroup (FractionalIdeal (𝓞 K)⁰ K)ˣ where
  carrier := {J | ∀ 𝔭 : HeightOneSpectrum (𝓞 K), 𝔭.asIdeal ∣ 𝔪 →
    FractionalIdeal.count K 𝔭 (J : FractionalIdeal (𝓞 K)⁰ K) = 0}
  one_mem' := fun 𝔭 _ => by simpa using FractionalIdeal.count_one K 𝔭
  mul_mem' := fun {a b} ha hb 𝔭 h => by
    rw [Units.val_mul, FractionalIdeal.count_mul K 𝔭 a.ne_zero b.ne_zero, ha 𝔭 h, hb 𝔭 h, add_zero]
  inv_mem' := fun {a} ha 𝔭 h => by
    rw [Units.val_inv_eq_inv_val, FractionalIdeal.count_inv K 𝔭, ha 𝔭 h, neg_zero]
def rayUnits (𝔪 : Ideal (𝓞 K)) : Subgroup Kˣ where
  carrier := {x | ∃ α β : 𝓞 K, GlobalTheory.NT.RayPair 𝔪 α β ∧ (x : K) * (β : K) = (α : K)}
  one_mem' := ⟨1, 1, ⟨one_ne_zero, one_ne_zero, by simp [← Ideal.one_eq_top, isCoprime_one_left],
    by simp [← Ideal.one_eq_top, isCoprime_one_left], by simp, fun φ => by simp⟩, by simp⟩
  mul_mem' := by
    rintro x y ⟨a, b, ⟨ha, hb, ha', hb', hab, hp⟩, hx⟩ ⟨c, d, ⟨hc, hd, hc', hd', hcd, hq⟩, hy⟩
    refine ⟨a * c, b * d, ⟨mul_ne_zero ha hc, mul_ne_zero hb hd, ?_, ?_, ?_, fun φ => ?_⟩, ?_⟩
    · rw [← Ideal.span_singleton_mul_span_singleton]; exact ha'.mul_left hc'
    · rw [← Ideal.span_singleton_mul_span_singleton]; exact hb'.mul_left hd'
    · have : a * c - b * d = c * (a - b) + b * (c - d) := by ring
      rw [this]
      exact 𝔪.add_mem (𝔪.mul_mem_left _ hab) (𝔪.mul_mem_left _ hcd)
    · have := mul_pos (hp φ) (hq φ)
      push_cast
      rw [map_mul, map_mul]
      linarith [this]
    · have e1 : ((b * d : 𝓞 K) : K) = (b : K) * (d : K) := rfl
      have e2 : ((a * c : 𝓞 K) : K) = (a : K) * (c : K) := rfl
      rw [e1, e2, Units.val_mul, ← hx, ← hy]; ring
  inv_mem' := by
    rintro x ⟨a, b, ⟨ha, hb, ha', hb', hab, hp⟩, hx⟩
    refine ⟨b, a, ⟨hb, ha, hb', ha', ?_, fun φ => ?_⟩, ?_⟩
    · simpa using 𝔪.neg_mem hab
    · rw [mul_comm]; exact hp φ
    · rw [← hx, ← mul_assoc, Units.inv_mul, one_mul]
def rayPrincipal (𝔪 : Ideal (𝓞 K)) : Subgroup (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  (rayUnits 𝔪).map (toPrincipalIdeal (𝓞 K) K)
abbrev RayClassGroup (𝔪 : Ideal (𝓞 K)) : Type :=
  idealsPrimeTo 𝔪 ⧸ (rayPrincipal 𝔪).subgroupOf (idealsPrimeTo 𝔪)
def primeElt (𝔪 : Ideal (𝓞 K)) (𝔭 : HeightOneSpectrum (𝓞 K)) (h : ¬ 𝔭.asIdeal ∣ 𝔪) : idealsPrimeTo 𝔪 :=
  ⟨Units.mk0 (𝔭.asIdeal : FractionalIdeal (𝓞 K)⁰ K) (FractionalIdeal.coeIdeal_ne_zero.2 𝔭.ne_bot),
    fun 𝔮 hq => FractionalIdeal.count_maximal_coprime K 𝔮 (by rintro rfl; exact h hq)⟩
def primeClass (𝔪 : Ideal (𝓞 K)) (𝔭 : HeightOneSpectrum (𝓞 K)) (h : ¬ 𝔭.asIdeal ∣ 𝔪) : RayClassGroup 𝔪 :=
  QuotientGroup.mk (primeElt 𝔪 𝔭 h)
def RayField : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (𝔪 : Ideal (𝓞 K)), 𝔪 ≠ ⊥ →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L), IsAbelianGalois K L ∧
      ∃ Art : RayClassGroup 𝔪 ≃* (L ≃ₐ[K] L),
        ∀ (𝔭 : HeightOneSpectrum (𝓞 K)) (h : ¬ 𝔭.asIdeal ∣ 𝔪),
          GlobalTheory.NT.UnramIn L 𝔭 ∧ GlobalTheory.NT.IsFrob L 𝔭 (Art (primeClass 𝔪 𝔭 h))
example : idealsPrimeTo (⊤ : Ideal (𝓞 K)) = ⊤ := by
  refine eq_top_iff.2 fun J _ 𝔭 h => absurd ?_ 𝔭.isPrime.ne_top
  exact top_le_iff.1 (Ideal.le_of_dvd h)
example (𝔪 : Ideal (𝓞 ℚ)) : (-1 : ℚˣ) ∉ rayUnits 𝔪 := by
  rintro ⟨a, b, ⟨-, -, -, -, -, hp⟩, hx⟩
  have := hp (Rat.castHom ℝ)
  rw [← hx] at this
  simp only [Units.val_neg, Units.val_one, map_mul, map_neg, map_one] at this
  nlinarith [mul_self_nonneg ((Rat.castHom ℝ) (b : ℚ))]
end GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals
end


