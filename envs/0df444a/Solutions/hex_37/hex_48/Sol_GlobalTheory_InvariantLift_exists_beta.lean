-- Prove2me | solution 1 for GlobalTheory.InvariantLift.exists_beta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:24:01.992929+00:00
-- url     : https://prove2.me/submissions/89209f4e-c2cb-427f-8089-b65e21d4c67e

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
import Theorems.hex_dd.hex_8d.Thm_GlobalTheory_InvariantLift_iD_apply
import Theorems.hex_b1.hex_4e.Thm_GlobalTheory_InvariantLift_eE_coe
import Theorems.hex_22.hex_40.Thm_GlobalTheory_InvariantLift_xiU_coe
import Theorems.hex_9c.hex_f4.Thm_GlobalTheory_InvariantLift_beta_eE
import Theorems.hex_8b.hex_16.Thm_GlobalTheory_InvariantLift_beta_smul
import Theorems.hex_ba.hex_96.Thm_GlobalTheory_InvariantLift_beta_act
import Theorems.hex_1f.hex_f8.Thm_GlobalTheory_InvariantLift_zpow_mul_mem
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fa.hex_c2.Thm_GlobalTheory_BdRQuot_fil_quotient


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InvariantLift
open TensorProduct Module
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
variable (u : (P.R.BdR)ˣ)
variable (hu : (u : P.R.BdR) = iD AI AI.ξ)
include hu
omit hu
namespace GlobalTheory.InvariantLift
theorem _root_.solution (LT : LocTied l P AI) (J : ThetaL P AI) (K : FinExt l) (a : ℤ) :
    ∃ β : ↥(Mxi (AinfSub l) (xiU AI) a) →+ P.R.BdR,
      (∀ (c : ℤ_[l]) m, β (c • m) = algebraMap ℤ_[l] ℚ_[l] c • β m) ∧
      (∀ m, β m ∈ (P.PD K).Fil a) ∧
      (∀ b, a ≤ b → ∀ m, β m ∈ (P.PD K).Fil b ↔ (m : WCb l) ∈ Mxi (AinfSub l) (xiU AI) b) ∧
      (∀ b, a ≤ b → ∀ x ∈ (P.PD K).Fil a, ∃ (k : ℕ) (m : ↥(Mxi (AinfSub l) (xiU AI) a)),
        algebraMap ℤ_[l] ℚ_[l] (l : ℤ_[l]) ^ k • x - β m ∈ (P.PD K).Fil b) ∧
      ∀ (g : GQ l) (m m' : ↥(Mxi (AinfSub l) (xiU AI) a)), (m' : WCb l) = AI.actWCbHom g m →
        β m' = P.actQdR g (β m) := by
  have hF : ∀ c x, x ∈ (P.PD K).Fil c ↔ x ∈ (P.PD (botExt l)).Fil c := fun c x => by
    rw [← SetLike.mem_coe, P.PD_Fil K (botExt l) c, SetLike.mem_coe]
  obtain ⟨-, -, w, hw, ht, -⟩ := GlobalTheory.BdRQuot.fil_quotient l P AI LT J 0
  have hunit : IsUnit (P.ιB P.tB) := by
    have := (P.PD (botExt l)).t_unit
    rw [P.period_datum_t_eq] at this
    exact this.map P.ιB
  rw [ht] at hunit
  obtain ⟨u, hu⟩ := isUnit_of_mul_isUnit_left hunit
  have H := zpow_mul_mem AI u hu J w hw ht a
  refine ⟨beta AI u a, beta_smul AI u LT a, ?_, ?_, ?_, beta_act AI u hu a⟩
  · intro m
    obtain ⟨y, rfl⟩ := (eE AI a).surjective m
    rw [hF, beta_eE]
    have := (H 0 (iD AI y)).mpr (AI.ainf_image_mem_filtration_zero (botExt l) y)
    rwa [zero_add] at this
  · intro b hab m
    obtain ⟨n, rfl⟩ := Int.exists_add_of_le hab
    obtain ⟨y, rfl⟩ := (eE AI a).surjective m
    obtain ⟨-, h2, -⟩ := GlobalTheory.BdRQuot.fil_quotient l P AI LT J n
    rw [hF, beta_eE, add_comm a, H, iD_apply, h2, eE_coe]
    have key : ∀ y' : Ainf l, (((xiU AI) ^ ((n : ℤ) + a) : (WCb l)ˣ) : WCb l) * inclW l y' =
        (((xiU AI) ^ a : (WCb l)ˣ) : WCb l) * inclW l (AI.ξ ^ n * y') := by
      intro y'
      rw [zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, xiU_coe, map_mul, map_pow]
      ring
    constructor
    · rintro ⟨y', rfl⟩
      exact ⟨inclW l y', ⟨y', rfl⟩, key y'⟩
    · rintro ⟨_, ⟨y', rfl⟩, h⟩
      refine ⟨y', inclW_inj (((xiU AI) ^ a).isUnit.mul_left_cancel ?_)⟩
      rw [← key]
      exact h.symm
  · intro b hab x hx
    obtain ⟨n, rfl⟩ := Int.exists_add_of_le hab
    obtain ⟨h1, -, -⟩ := GlobalTheory.BdRQuot.fil_quotient l P AI LT J n
    have hx' : (((u ^ a)⁻¹ : (P.R.BdR)ˣ) : P.R.BdR) * x ∈ (P.PD (botExt l)).Fil 0 := by
      rw [← H 0, ← mul_assoc, Units.mul_inv, one_mul, zero_add, ← hF]
      exact hx
    obtain ⟨k, y, hy⟩ := h1 _ hx'
    refine ⟨k, eE AI a y, ?_⟩
    rw [← H, add_comm, ← hF] at hy
    convert hy using 1
    rw [beta_eE, mul_sub, iD_apply, mul_left_comm, ← mul_assoc _ _ x, Units.mul_inv, one_mul,
      map_natCast, Algebra.smul_def, map_pow, map_natCast]
end GlobalTheory.InvariantLift
