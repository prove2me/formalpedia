-- Prove2me | Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:10:03.627378+00:00
-- url     : https://prove2.me/theorems/d494c409-5eb0-48a3-845e-6e8c53515cff
-- title:
--   Continuous Algebra Map Padic Int
-- statement:
--   Definitions and structural lemmas for Continuous Algebra Map Padic Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousAlgebraMapPadicInt.lean

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_4f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCohomologyVanishesOfPrimeToLNormalNoInStatement
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_15.hex_9b.Thm_ReciprocityTheory_Gal_Ine_le_Dec
import Theorems.hex_2f.hex_31.Thm_ReciprocityTheory_Gal_isOpen_setOf_apply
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct Pointwise
namespace GlobalTheory.PrimeToInertia
open GlobalTheory.TameInertiaGen
section Galois
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
theorem exists_pow_apply_eq (σ : G E Ω) (y : Ω) : ∃ d : ℕ, 0 < d ∧ (σ ^ d) y = y := by
  have : IsGalois E Ω := {}
  have ho : IsOpen ((MulAction.stabilizer (G E Ω) y : Subgroup (G E Ω)) : Set (G E Ω)) :=
    isOpen_setOf_apply (F := E) y (fun t => t = y)
  have hf : Finite (G E Ω ⧸ MulAction.stabilizer (G E Ω) y) := Subgroup.quotient_finite_of_isOpen _ ho
  obtain ⟨d, hd, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := MulAction.stabilizer (G E Ω) y)) σ
  exact ⟨d, hd, h⟩
theorem valuation_apply_eq {A : ValuationSubring Ω} {σ : G E Ω} (hσ : σ ∈ Dec (F := E) A) (y : Ω) :
    A.valuation (σ y) = A.valuation y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  obtain ⟨d, hd, h⟩ := exists_pow_apply_eq σ y
  have key : ∀ (τ : G E Ω), τ ∈ Dec (F := E) A → ∀ a b : Ω, b ≠ 0 →
      A.valuation a < A.valuation b → A.valuation (τ a) < A.valuation (τ b) := by
    intro τ hτ a b hb hab
    have hb' : 0 < A.valuation b := zero_lt_iff.2 (by simpa using hb)
    have hb'' : 0 < A.valuation (τ b) := zero_lt_iff.2 (by simpa using hb)
    have h1 : A.valuation (a / b) < 1 := by rw [map_div₀, div_lt_one₀ hb']; exact hab
    rw [← valuation_apply_lt_one_iff hτ, map_div₀, map_div₀, div_lt_one₀ hb''] at h1
    exact h1
  rcases lt_trichotomy (A.valuation (σ y)) (A.valuation y) with h1 | h1 | h1
  · have : StrictAnti fun i : ℕ => A.valuation ((σ ^ i) y) := strictAnti_nat_of_succ_lt fun i => by
      rw [pow_succ, AlgEquiv.mul_apply]
      exact key _ (pow_mem hσ i) _ _ hy h1
    have := this hd
    simp [h] at this
  · exact h1
  · have : StrictMono fun i : ℕ => A.valuation ((σ ^ i) y) := strictMono_nat_of_lt_succ fun i => by
      rw [pow_succ, AlgEquiv.mul_apply]
      exact key _ (pow_mem hσ i) _ _ (by simpa using hy) h1
    have := this hd
    simp [h] at this
noncomputable def cobChar (A : ValuationSubring Ω) (y : Ωˣ) :
    Ine (F := E) A →* Ωˣ ⧸ A.principalUnitGroup :=
  MonoidHom.mk' (fun σ => QuotientGroup.mk (cob σ.1 y)) fun σ τ => by
    have h : cob σ.1 (cob τ.1 y) ∈ A.principalUnitGroup :=
      cob_mem_of_unit σ.2 (by
        rw [coe_cob, map_div₀, valuation_apply_eq (Ine_le_Dec A τ.2), div_self (by simp)])
    rw [Subgroup.coe_mul, cob_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      (QuotientGroup.eq_one_iff _).2 h, one_mul]
theorem cobChar_pow_eq_one (A : ValuationSubring Ω) (y : Ω) (hy : y ≠ 0) (σ : Ine (F := E) A) (n : ℕ) :
    cobChar A (Units.mk0 y hy) σ ^ n = 1 ↔ A.valuation ((σ.1 y / y) ^ n - 1) < 1 := by
  change (QuotientGroup.mk (cob σ.1 (Units.mk0 y hy)) : Ωˣ ⧸ A.principalUnitGroup) ^ n = 1 ↔ _
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, ValuationSubring.mem_principalUnitGroup_iff,
    Units.val_pow_eq_pow_val, coe_cob, Units.val_mk0]
variable (E) in

def primeTo (A : ValuationSubring Ω) (l : ℕ) : Subgroup (G E Ω) where
  carrier := {σ | σ ∈ Ine (F := E) A ∧ ∀ y : Ω, y ≠ 0 → ∃ n : ℕ, Nat.Coprime n l ∧
    A.valuation ((σ y / y) ^ n - 1) < 1}
  one_mem' := ⟨one_mem _, fun y hy => ⟨1, by simp, by simp [div_self hy]⟩⟩
  mul_mem' := by
    rintro σ τ ⟨hσ, h1⟩ ⟨hτ, h2⟩
    refine ⟨mul_mem hσ hτ, fun y hy => ?_⟩
    obtain ⟨n, hn, h1⟩ := h1 y hy
    obtain ⟨m, hm, h2⟩ := h2 y hy
    have e1 := (cobChar_pow_eq_one A y hy ⟨σ, hσ⟩ n).2 h1
    have e2 := (cobChar_pow_eq_one A y hy ⟨τ, hτ⟩ m).2 h2
    refine ⟨n * m, Nat.Coprime.mul_left hn hm, ?_⟩
    refine (cobChar_pow_eq_one A y hy (⟨σ, hσ⟩ * ⟨τ, hτ⟩) (n * m)).1 ?_
    rw [map_mul, mul_pow, pow_mul, e1, mul_comm n m, pow_mul, e2]
    simp
  inv_mem' := by
    rintro σ ⟨hσ, h1⟩
    refine ⟨inv_mem hσ, fun y hy => ?_⟩
    obtain ⟨n, hn, h1⟩ := h1 y hy
    have e1 := (cobChar_pow_eq_one A y hy ⟨σ, hσ⟩ n).2 h1
    refine ⟨n, hn, (cobChar_pow_eq_one A y hy (⟨σ, hσ⟩⁻¹) n).1 ?_⟩
    rw [map_inv, inv_pow, e1, inv_one]
end Galois
section Algebra
open IsLocalRing
variable {Γ O Λ B : Type} [Group Γ] [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ] [Algebra O Λ]
  [IsLocalHom (algebraMap O Λ)] [AddCommGroup B] [Module Λ B] {r : ℕ}
end Algebra
section HidaSetting
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
end HidaSetting
end GlobalTheory.PrimeToInertia


