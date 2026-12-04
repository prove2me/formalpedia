-- Prove2me | solution 1 for GlobalTheory.AdTh.VacProj.proj_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:59:20.968144+00:00
-- url     : https://prove2.me/submissions/c65caa30-c317-426c-8c97-2964720ade08

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_ba.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FgOfSmulLe
import Definitions.hex_92.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjAGphiEqSum
import Theorems.hex_da.hex_3e.Thm_GlobalTheory_AdTh_VacProj_rho_eq_iff
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_73.hex_4e.Thm_GlobalTheory_SW_TensVac_Good_overlap
import Theorems.hex_f2.hex_c4.Thm_GlobalTheory_SW_TensVac_Good_proj
import Theorems.hex_5d.hex_5d.Thm_GlobalTheory_SW_TensVac_Good_vac
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_SW_TensVac_heisG_smul
import Theorems.hex_75.hex_25.Thm_GlobalTheory_SW_TensVac_ip_conj
import Theorems.hex_4e.hex_e5.Thm_GlobalTheory_SW_TensVac_ip_smul_left
import Theorems.hex_74.hex_8f.Thm_GlobalTheory_SW_TensVac_ip_smul_right
import Theorems.hex_e1.hex_f8.Thm_GlobalTheory_SW_TensVac_ncard_image_eq
import Theorems.hex_72.hex_fa.Thm_GlobalTheory_SW_TensVac_sb_smul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e5.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_I2_IsU_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.VacProj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {w : E} {A A' : AddSubgroup (Matrix (Fin n) (Fin r) E)}
namespace GlobalTheory.AdTh.VacProj
theorem _root_.solution (idx : Fin g ≃ X.Ψ × Fin r) (hs : IsSympl X bas) (hn : Even n)
    (hA : TensVac.Good X w A) (hA' : TensVac.Good X w A') {v : TF n g} (hv : IsVac X bas w A' v)
    (R : Finset (Matrix (Fin n) (Fin r) E)) (hR : ∀ y ∈ R, y ∈ A)
    (hR' : ∀ y ∈ A, ∃! y', y' ∈ R ∧ y - y' ∈ A') :
    R.card = A'.relIndex A ∧
      projA X bas w A v = ((R.card : ℂ))⁻¹ • ∑ y ∈ R, epsW X w y • heisG X bas y v ∧
      IsVac X bas w A ((Real.sqrt (R.card : ℝ) : ℂ) • projA X bas w A v) := by
  set f : Matrix (Fin n) (Fin r) E → TF n g := fun y => epsW X w y • heisG X bas y v with hf
  have hiff : ∀ a ∈ A, ∀ b ∈ A, f a = f b ↔ -a + b ∈ A' := fun a ha b hb =>
    rho_eq_iff idx hs hn hA hA' hv ha hb
  have hinj : Set.InjOn f R := fun a ha b hb h => by
    have h1 := (hiff a (hR a ha) b (hR b hb)).1 h
    rw [neg_add_eq_sub] at h1
    exact (hR' b (hR b hb)).unique ⟨ha, h1⟩ ⟨hb, by rw [sub_self]; exact A'.zero_mem⟩
  have him : f '' A = f '' R := by
    refine Set.Subset.antisymm ?_ (Set.image_mono fun y hy => hR y hy)
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, ⟨hb, h⟩, -⟩ := hR' a ha
    exact ⟨b, hb, (hiff b (hR b hb) a ha).2 (by rwa [neg_add_eq_sub])⟩
  have hc : (f '' A).ncard = R.card := by
    rw [him, hinj.ncard_image, Set.ncard_coe_finset]
  have hidx : R.card = A'.relIndex A := hc.symm.trans (TensVac.ncard_image_eq f hiff)
  refine ⟨hidx, ?_, ?_⟩
  · have h1 : ∑ᶠ ψ ∈ f '' R, ψ = ∑ y ∈ R, f y :=
      (finsum_mem_image (f := fun ψ : TF n g => ψ) hinj).trans (finsum_mem_coe_finset _ _)
    rw [projA, ← hf, hc, him, h1]
  · obtain ⟨u, hu, -⟩ := hA.vac hs
    have hov := hA.overlap idx hs hn hA' hu hv
    rw [(hA.proj idx hs hn hv.1 hu).2, smul_smul]
    set a := (Real.sqrt (R.card : ℝ) : ℂ) * SW.ip v u with ha
    have hn1 : ‖a‖ ^ 2 = 1 := by
      rw [ha, TensVac.ip_conj hu.1 hv.1, norm_mul, Complex.norm_conj, Complex.norm_real, mul_pow,
        Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _), hidx, hov]
    refine ⟨TensVac.sb_smul a hu.1, ?_, fun y hy => ?_⟩
    · rw [TensVac.ip_smul_left a hu.1 (TensVac.sb_smul a hu.1), TensVac.ip_smul_right a hu.1 hu.1,
        hu.2.1, _root_.mul_one, Complex.mul_conj']
      exact_mod_cast hn1
    · rw [TensVac.heisG_smul, smul_comm, hu.2.2 y hy]
end GlobalTheory.AdTh.VacProj
