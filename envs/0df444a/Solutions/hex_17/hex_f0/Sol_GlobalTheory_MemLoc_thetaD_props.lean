-- Prove2me | solution 1 for GlobalTheory.MemLoc.thetaD_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:01:40.968823+00:00
-- url     : https://prove2.me/submissions/b025ef1b-8dcb-4107-bf5c-ac9d0fd0f7fb

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
import Theorems.hex_0d.hex_41.Thm_P2M_GlobalTheory_MemLoc_ThetaD_isUnit_of_eval__42c560dbd081
import Theorems.hex_17.hex_e7.Thm_P2M_GlobalTheory_MemLoc_ThetaD_fontaineTheta_algebraMap__0a078c09cb0c
import Theorems.hex_6d.hex_fa.Thm_GlobalTheory_MemLoc_ThetaD_fontaineTheta_eq_zero
import Theorems.hex_a2.hex_9c.Thm_P2M_GlobalTheory_MemLoc_ThetaD_fontaineTheta_surjective__2ba3d29c5b7f
import Theorems.hex_fa.hex_6a.Thm_P2M_GlobalTheory_MemLoc_ThetaD__P___bcd366a60bba
import Theorems.hex_3d.hex_9f.Thm_P2M_GlobalTheory_MemLoc_ThetaD__D_of_ev_1c16378fdc0f
import Theorems.hex_0e.hex_bd.Thm_P2M_GlobalTheory_MemLoc_ThetaD__D_alg_00d3628f40ba
import Theorems.hex_76.hex_15.Thm_DeRhamPlusEquivExists_Bridge_exists_bdRp_equiv
import Theorems.hex_86.hex_69.Thm_DividedPowerFiltrationIff_Bridge_mem_filtration_iff_mem_kerTheta_pow
import Theorems.hex_e1.hex_ba.Thm_EvaluationDividedPower_Bridge_ev_sigDp
import Theorems.hex_d2.hex_13.Thm_GlobalTheory_RingIface_ev_sigDp
import Theorems.hex_ff.hex_40.Thm_GlobalTheory_RingIface_exists_bdRp_equiv
import Theorems.hex_d8.hex_8c.Thm_GlobalTheory_RingIface_mem_filtration_iff_mem_kerTheta_pow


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
open GlobalTheory.MemLoc.ThetaD
namespace GlobalTheory.MemLoc
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], Function.Surjective (Per.θD l) ∧ (∀ y : Per.BdRp l, Per.θD l y = 0 ↔ y ∈ Per.FilP l 1) ∧ (∀ y : Per.BdRp l, Per.θD l y ≠ 0 → IsUnit y) ∧ (∀ a : Per.Ainf l, Per.θD l (aDp l a) = (Per.θ l a : ℂ_[l])) ∧ ∀ (g : Per.Gq l) (y : Per.BdRp l), Per.θD l (Per.σDp g y) = Per.σC g (Per.θD l y) := by
  intro l _
  refine ⟨fun c => ?_, fun y => ?_, fun y hy => ?_, fun a => ?_, fun g y => ?_⟩
  · obtain ⟨a, rfl⟩ := fontaineTheta_surjective' l c
    exact ⟨_, θD_alg l a⟩
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Per.ev l 1 y)
    rw [θD_of_ev l y a ha, fontaineTheta_eq_zero, GlobalTheory.RingIface.mem_filtration_iff_mem_kerTheta_pow, ← ha,
      Ideal.Quotient.eq_zero_iff_mem, pow_one]
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Per.ev l 1 y)
    rw [θD_of_ev l y a ha] at hy
    obtain ⟨b, hb⟩ := fontaineTheta_surjective' l (Per.θP l a)⁻¹
    have h1 : a * b - 1 ∈ Per.kerP l ^ 1 := by
      rw [pow_one, ← fontaineTheta_eq_zero, map_sub, map_mul, hb, map_one, mul_inv_cancel₀ hy, sub_self]
    have hu : IsUnit (Per.ev l 1 y) := by
      rw [← ha]
      refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ b) ?_
      rw [← map_mul, ← map_one (Ideal.Quotient.mk (Per.kerP l ^ 1)), Ideal.Quotient.eq]
      exact h1
    obtain ⟨e, -, he⟩ := GlobalTheory.RingIface.exists_bdRp_equiv l
    rw [← he] at hu
    have h2 := (isUnit_of_evalₐ (Per.kerP l) (e y) hu).map e.symm
    rwa [RingEquiv.symm_apply_apply] at h2
  · exact (θD_alg l _).trans (fontaineTheta_algebraMap₂ l a)
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Per.ev l 1 y)
    rw [θD_of_ev l y a ha, ← θP_σ]
    exact θD_of_ev l _ _ (GlobalTheory.RingIface.ev_sigDp l g 1 y a ha.symm).symm
end GlobalTheory.MemLoc
