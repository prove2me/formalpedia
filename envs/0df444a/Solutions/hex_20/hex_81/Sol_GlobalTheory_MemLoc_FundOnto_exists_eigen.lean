-- Prove2me | solution 1 for GlobalTheory.MemLoc.FundOnto.exists_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:33:40.073262+00:00
-- url     : https://prove2.me/submissions/fa544f67-0595-48fb-a38d-4bcac7ff6d83

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_f5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusFiltrationEqFontaineXiPow
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_5f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisFrobeniusFontaineTEqMul
import Definitions.hex_29.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlus
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLimitOfPowDvdSub
import Definitions.hex_cf.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalMapSurjective
import Theorems.hex_c7.hex_f6.Thm_GlobalTheory_MemLoc_FundOnto_map_inv_nat
import Theorems.hex_a6.hex_da.Thm_GlobalTheory_MemLoc_FundOnto_exists_eigen_int
import Theorems.hex_ab.hex_29.Thm_GlobalTheory_MemLoc_ActLaws_act_laws
import Theorems.hex_07.hex_81.Thm_GlobalTheory_RingBasics_mem_OC
import Theorems.hex_a5.hex_ee.Thm_GlobalTheory_RingBasics_norm_p_lt
import Theorems.hex_12.hex_3b.Thm_IntegralComplexMem_Bridge_RingBasics_mem_OC
import Theorems.hex_34.hex_b5.Thm_NormPrimeLtOne_Bridge_RingBasics_norm_p_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.FundOnto
set_option allowUnsafeReducibility true in
attribute [local irreducible] Per.Acris Per.Bcris
variable (l : ℕ) [hl : Fact l.Prime]
variable {l}
namespace GlobalTheory.MemLoc.FundOnto
theorem _root_.solution (C : Core l) (c : ℂ_[l]) : ∃ (a : Per.Bcris l) (a' : Per.BdRp l),
    Per.φB l a = l * a ∧ C.ι a = algebraMap (Per.BdRp l) (Per.BdR l) a' ∧ Per.θD l a' = c := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖(l : ℂ_[l]) ^ k * c‖ ≤ 1 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (GlobalTheory.RingBasics.norm_p_lt (p := l))).mul_const ‖c‖
    rw [zero_mul] at h
    obtain ⟨k, hk⟩ := (h.eventually (ge_mem_nhds zero_lt_one)).exists
    exact ⟨k, by rwa [norm_mul, norm_pow]⟩
  obtain ⟨y, h1, h2⟩ := exists_eigen_int C ⟨_, (GlobalTheory.RingBasics.mem_OC _).2 hk⟩
  obtain ⟨v, hv⟩ := (isUnit_l_Bcris l).exists_right_inv
  obtain ⟨v', hv'⟩ := (isUnit_l_BdRp l).exists_right_inv
  have e1 : Per.φB l v = v := by
    have := map_inv_nat l (Per.φB l) v hv
    linear_combination v * this - Per.φB l v * hv
  have e2 : C.ι v = algebraMap (Per.BdRp l) (Per.BdR l) v' := by
    have a := map_inv_nat l C.ι v hv
    have b := map_inv_nat l (algebraMap (Per.BdRp l) (Per.BdR l)) v' hv'
    linear_combination algebraMap (Per.BdRp l) (Per.BdR l) v' * a - C.ι v * b
  have e3 : (l : ℂ_[l]) * Per.θD l v' = 1 := by
    have := congrArg (Per.θD l) hv'
    rwa [map_mul, map_natCast, map_one] at this
  refine ⟨v ^ (k + 2) * algebraMap _ _ y, v' ^ (k + 2) * C.j y, ?_, ?_, ?_⟩
  · rw [map_mul, map_pow, e1, (ActLaws.act_laws l).2.2.2.2.2.2.2.2.2.2.2.2 y, h1, map_mul, map_natCast]
    ring
  · rw [map_mul, map_pow, e2, C.ι_j, map_mul, map_pow]
  · rw [map_mul, map_pow, h2]
    calc _ = ((l : ℂ_[l]) * Per.θD l v') ^ (k + 2) * c := by ring
      _ = c := by rw [e3, one_pow, one_mul]
end GlobalTheory.MemLoc.FundOnto
