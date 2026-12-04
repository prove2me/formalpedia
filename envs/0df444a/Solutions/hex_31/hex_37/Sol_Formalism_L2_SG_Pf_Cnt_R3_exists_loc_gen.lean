-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.R3.exists_loc_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:05:44.831354+00:00
-- url     : https://prove2.me/submissions/3b74c9b6-f17a-453a-ab45-0a7ff1fd163d

import Definitions.hex_bb.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_StepsR
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_9c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfLocalDiscriminant
import Definitions.hex_2e.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresInt
import Definitions.hex_5a.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodRDet
import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Theorems.hex_f6.hex_03.Thm_Formalism_L2_SG_Pf_Cnt_R3_mem_inv_coeIdeal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Field K] [NumberField K]
namespace Formalism.L2.SG.Pf.Cnt.R3
theorem _root_.solution {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) (P : Ideal (𝓞 K)) [hP : P.IsPrime] :
    ∃ c : K, c ≠ 0 ∧
      (∀ x ∈ ((J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K))⁻¹,
        ∃ o : 𝓞 K, x = algebraMap (𝓞 K) K o * c) ∧
      ∃ s : 𝓞 K, s ∉ P ∧
        algebraMap (𝓞 K) K s * c ∈ ((J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K))⁻¹ := by
  have hlt : J * P < J := by
    refine lt_of_le_of_ne Ideal.mul_le_left ?_
    intro h
    have h2 : J * P = J * ⊤ := by rw [Ideal.mul_top]; exact h
    exact hP.ne_top (mul_left_cancel₀ hJ h2)
  obtain ⟨a, haJ, haP⟩ := SetLike.exists_of_lt hlt
  have ha0 : a ≠ 0 := fun h => haP (h ▸ Submodule.zero_mem _)
  have haK : algebraMap (𝓞 K) K a ≠ 0 := by
    intro h; exact ha0 ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).1 h)
  obtain ⟨Q, hQ⟩ : J ∣ Ideal.span {a} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 haJ)
  have hQP : ¬ Q ≤ P := by
    intro hle
    apply haP
    have h1 : a ∈ Ideal.span {a} := Ideal.mem_span_singleton_self a
    rw [hQ] at h1
    exact Ideal.mul_mono_right hle h1
  obtain ⟨s, hsQ, hsP⟩ := Set.not_subset.1 hQP
  refine ⟨(algebraMap (𝓞 K) K a)⁻¹, inv_ne_zero haK, ?_, s, hsP, ?_⟩
  · intro x hx
    obtain ⟨o, ho⟩ := (mem_inv_coeIdeal hJ x).1 hx a haJ
    refine ⟨o, ?_⟩
    rw [ho]
    field_simp
  · rw [mem_inv_coeIdeal hJ]
    intro y hy
    have hsy : y * s ∈ J * Q := Ideal.mul_mem_mul hy hsQ
    rw [← hQ] at hsy
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hsy
    refine ⟨t, ?_⟩
    have h3 := congrArg (algebraMap (𝓞 K) K) ht
    rw [map_mul, map_mul] at h3
    field_simp
    linear_combination h3
end Formalism.L2.SG.Pf.Cnt.R3
