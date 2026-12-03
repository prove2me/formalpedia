-- Prove2me | solution 1 for GlobalTheory.MemLoc.thetaP_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:10:42.394949+00:00
-- url     : https://prove2.me/submissions/ed1fa954-3a6a-4bec-97e6-53ad746c2fee

import Mathlib
import Definitions.hex_a1.hex_09.Def_ReciprocityTheory_DualLattices_AinfFacts
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLogAExtends
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Theorems.hex_00.hex_85.Thm_GlobalTheory_MemLoc_theta_ker_facts
import Theorems.hex_bc.hex_12.Thm_AlgebraMemThetaKernel_Bridge_alg_mem_kerP
import Theorems.hex_fa.hex_fd.Thm_GlobalTheory_MemLoc_Model_theta_xi
import Theorems.hex_58.hex_da.Thm_GlobalTheory_RingBasics_fontaineTheta_eq_zero_of_mem_ker
import Theorems.hex_b4.hex_b5.Thm_GlobalTheory_RingBasics_isUnit_l
import Theorems.hex_07.hex_81.Thm_GlobalTheory_RingBasics_mem_OC
import Theorems.hex_a5.hex_ee.Thm_GlobalTheory_RingBasics_norm_p_lt
import Theorems.hex_7c.hex_77.Thm_GlobalTheory_RingIface_X_alg_mem_kerP
import Theorems.hex_2c.hex_54.Thm_GlobalTheory_RingIface_alg_mem_kerP
import Theorems.hex_bc.hex_bc.Thm_GlobalTheory_RingIface_fontaineTheta_algebraMap
import Theorems.hex_62.hex_41.Thm_GlobalTheory_RingIface_thetaD_alg
import Theorems.hex_12.hex_3b.Thm_IntegralComplexMem_Bridge_RingBasics_mem_OC
import Theorems.hex_34.hex_b5.Thm_NormPrimeLtOne_Bridge_RingBasics_norm_p_lt
import Theorems.hex_19.hex_3c.Thm_PrimeIsUnit_Bridge_RingBasics_isUnit_l
import Theorems.hex_6e.hex_79.Thm_ReciprocityTheory_PGsh_Ainf_theta_xi
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_66.hex_c3.Thm_ThetaAlgebraMap_Bridge_fontaineTheta_algebraMap
import Theorems.hex_a8.hex_a9.Thm_ThetaDeRhamAlgebra_Bridge_thetaD_alg
import Theorems.hex_bd.hex_72.Thm_ThetaKernel_Bridge_RingBasics_fontaineTheta_eq_zero_of_mem_ker
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi



set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc
namespace GlobalTheory.MemLoc
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], Function.Surjective (Per.θP l) ∧ RingHom.ker (Per.θP l) = Per.kerP l ∧ (∀ a : Per.Ainf l, Per.θP l (algebraMap (Per.Ainf l) (Per.AinfP l) a) = (Per.θ l a : ℂ_[l])) ∧ (∀ a : Per.AinfP l, Per.θD l (algebraMap (Per.AinfP l) (Per.BdRp l) a) = Per.θP l a) ∧ IsDomain (Per.AinfP l) ∧ Function.Injective (algebraMap (Per.Ainf l) (Per.AinfP l)) ∧ ∀ e : Per.Fl l, IsEps e → Per.kerP l = Ideal.span {algebraMap (Per.Ainf l) (Per.AinfP l) (xi e)} := by
  intro l _
  obtain ⟨hs, hdom, hl, hk⟩ := theta_ker_facts l
  have hle : Submonoid.powers ((l : ℕ) : Per.Ainf l) ≤ nonZeroDivisors _ :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hl
  have hA : ∀ a : Per.Ainf l, Per.θP l (algebraMap (Per.Ainf l) (Per.AinfP l) a) = (Per.θ l a : ℂ_[l]) :=
    fun a => GlobalTheory.RingIface.fontaineTheta_algebraMap l a
  have hu := GlobalTheory.RingBasics.isUnit_l l
  have hsurj : ∀ y : Per.AinfP l, ∃ (n : ℕ) (a : Per.Ainf l),
      y * ((l : ℕ) : Per.AinfP l) ^ n = algebraMap (Per.Ainf l) (Per.AinfP l) a := fun y => by
    obtain ⟨n, a, h⟩ := IsLocalization.Away.surj ((l : ℕ) : Per.Ainf l) y
    exact ⟨n, a, by rwa [map_natCast] at h⟩
  have hz : ∀ y : Per.AinfP l, Per.θP l y = 0 → ∃ (n : ℕ) (a : Per.Ainf l), Per.θ l a = 0 ∧
      y * ((l : ℕ) : Per.AinfP l) ^ n = algebraMap (Per.Ainf l) (Per.AinfP l) a := fun y hy => by
    obtain ⟨n, a, h⟩ := hsurj y
    refine ⟨n, a, Subtype.ext ?_, h⟩
    rw [← hA, ← h, map_mul, hy, zero_mul]
    rfl
  have hker : RingHom.ker (Per.θP l) = Per.kerP l := by
    refine le_antisymm (fun y hy => ?_) (fun y hy => GlobalTheory.RingBasics.fontaineTheta_eq_zero_of_mem_ker l y (by rwa [pow_one]))
    obtain ⟨n, a, ha, h⟩ := hz y hy
    rw [← Ideal.mul_unit_mem_iff_mem _ (hu.pow n), h]
    exact GlobalTheory.RingIface.alg_mem_kerP l ha
  refine ⟨fun x => ?_, hker, hA, fun a => ?_, IsLocalization.isDomain_of_le_nonZeroDivisors _ hle,
    IsLocalization.injective _ hle, fun e he => ?_⟩
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, ‖x * ((l : ℕ) : ℂ_[l]) ^ n‖ ≤ 1 := by
      have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
        (GlobalTheory.RingBasics.norm_p_lt (p := l))).const_mul ‖x‖
      rw [mul_zero] at h1
      obtain ⟨n, hn⟩ := (h1.eventually (eventually_le_nhds one_pos)).exists
      exact ⟨n, by rwa [norm_mul, norm_pow]⟩
    obtain ⟨a, ha⟩ := hs ⟨_, (GlobalTheory.RingBasics.mem_OC _).2 hn⟩
    obtain ⟨d, hd⟩ := (hu.pow n).exists_right_inv
    refine ⟨algebraMap _ _ a * d, ?_⟩
    have h2 := congrArg (Per.θP l) hd
    rw [map_mul, map_pow, map_natCast, map_one] at h2
    rw [map_mul, hA, ha, mul_assoc, h2, mul_one]
  · exact GlobalTheory.RingIface.thetaD_alg l a
  · obtain ⟨h1, -⟩ := hk e he
    refine le_antisymm (fun y hy => ?_) ?_
    · rw [← hker] at hy
      obtain ⟨n, a, ha, h⟩ := hz y hy
      rw [← Ideal.mul_unit_mem_iff_mem _ (hu.pow n), h]
      have h2 : a ∈ Ideal.span {xi e} := h1 ▸ ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 h2
      rw [map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · rw [Ideal.span_singleton_le_iff_mem, ← hker, RingHom.mem_ker, hA, Model.theta_xi he]
      rfl
end GlobalTheory.MemLoc
