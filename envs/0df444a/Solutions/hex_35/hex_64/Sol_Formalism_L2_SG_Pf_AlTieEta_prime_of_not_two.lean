-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTieEta.prime_of_not_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:31:48.344645+00:00
-- url     : https://prove2.me/submissions/7311a2a6-46fb-4d1c-9f2b-40d343e5a190

import Mathlib
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieFD
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_4b.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlpBoundHolds
import Definitions.hex_61.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieEta
import Theorems.hex_8d.hex_8a.Thm_Formalism_L2_SG_Pf_AlTieEta_sigO_alg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq
import Theorems.hex_c1.hex_fc.Thm_Formalism_L2_SG_Pf_Cnt_field_dictionary_holds
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_9c.hex_78.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_comap
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3b.hex_53.Thm_Formalism_SL_Final_primesOver
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_c0.hex_14.Thm_PI_TCS_Tr_eq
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
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTieEta
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.AlTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.Pf.AlTieEta
theorem _root_.solution (𝔭 : Ideal (𝓞 D.host.F)) [h𝔭 : 𝔭.IsMaximal] (h0 : 𝔭 ≠ ⊥) (hn : ¬ TwoOver 𝔭) :
    (𝔭.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E))).IsPrime := by
  obtain ⟨⟨-, -, hU⟩, -, -⟩ := Formalism.L2.SG.Pf.Cnt.field_dictionary_holds D
  have huniq : ∀ P Q : Ideal (𝓞 D.host.E), P ∈ 𝔭.primesOver (𝓞 D.host.E) → Q ∈ 𝔭.primesOver (𝓞 D.host.E) →
      P = Q := by
    intro P Q hP hQ
    by_contra hne
    exact hn ⟨P, Q, hne, hP.1, hQ.1, hP.2.over.symm, hQ.2.over.symm⟩
  have hinj : Function.Injective (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) :=
    FaithfulSMul.algebraMap_injective (𝓞 D.host.F) (𝓞 D.host.E)
  obtain ⟨P0, hP0max, hP0c⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 D.host.E) 𝔭
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  have hP0 : P0 ∈ 𝔭.primesOver (𝓞 D.host.E) := ⟨hP0max.isPrime, ⟨hP0c.symm⟩⟩
  have : P0.IsPrime := hP0max.isPrime
  have : P0.LiesOver 𝔭 := ⟨hP0c.symm⟩
  have hfac := Ideal.map_algebraMap_eq_finsetProd_pow (R := 𝓞 D.host.E) (S := 𝓞 D.host.F) (p := 𝔭) h0
  have hS : (𝔭.primesOver (𝓞 D.host.E)).toFinset = {P0} := by
    ext P
    rw [Set.mem_toFinset, Finset.mem_singleton]
    exact ⟨fun hP => huniq P P0 hP hP0, fun h => h ▸ hP0⟩
  rw [hS, Finset.prod_singleton] at hfac
  have hsum := Ideal.sum_ramification_inertia (𝓞 D.host.E) D.host.F D.host.E h0
  have hS' : IsDedekindDomain.primesOverFinset 𝔭 (𝓞 D.host.E) = {P0} := by
    ext P
    rw [Finset.mem_singleton, ← Finset.mem_coe, IsDedekindDomain.coe_primesOverFinset h0]
    exact ⟨fun hP => huniq P P0 hP hP0, fun h => h ▸ hP0⟩
  rw [hS', Finset.sum_singleton, Formalism.BasicNotions.Examples₂.finrank_FE D.host,
    Ideal.ramificationIdx'_eq_ramificationIdx 𝔭 P0 h0] at hsum
  have hf0 := Ideal.inertiaDeg'_pos 𝔭 P0
  have he1 : P0.ramificationIdx (𝓞 D.host.F) = 1 := by
    by_contra hne
    have he0 : P0.ramificationIdx (𝓞 D.host.F) ≠ 0 := by
      intro h; rw [h, zero_mul] at hsum; exact absurd hsum (by norm_num)
    have hf1 : 𝔭.inertiaDeg' P0 = 1 := by
      rcases Nat.lt_or_ge (𝔭.inertiaDeg' P0) 2 with h | h
      · omega
      · exfalso
        have : 2 * 2 ≤ P0.ramificationIdx (𝓞 D.host.F) * 𝔭.inertiaDeg' P0 :=
          Nat.mul_le_mul (by omega) h
        omega
    rw [Ideal.inertiaDeg_algebraMap] at hf1
    letI : Field (𝓞 D.host.F ⧸ 𝔭) := Ideal.Quotient.field 𝔭
    have hbt := Subalgebra.bot_eq_top_of_finrank_eq_one hf1
    obtain ⟨θ, t, ht, hθt⟩ := hU P0 hP0max
    have hts : t = sigO θ := RingOfIntegers.ext ht
    have hmem : Ideal.Quotient.mk P0 θ ∈ (⊥ : Subalgebra (𝓞 D.host.F ⧸ 𝔭) (𝓞 D.host.E ⧸ P0)) := by
      rw [hbt]; trivial
    obtain ⟨c, hc⟩ := Algebra.mem_bot.1 hmem
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [Ideal.Quotient.algebraMap_mk_of_liesOver] at hc
    have h1 : θ - algebraMap (𝓞 D.host.F) (𝓞 D.host.E) a ∈ P0 := by
      rw [← Ideal.Quotient.eq]; exact hc.symm
    have hσP : P0.map (sigO (D := D)) ∈ 𝔭.primesOver (𝓞 D.host.E) := by
      refine ⟨Ideal.map_isPrime_of_equiv _, ⟨?_⟩⟩
      show 𝔭 = (P0.map (sigO (D := D))).comap (algebraMap (𝓞 D.host.F) (𝓞 D.host.E))
      ext x
      rw [Ideal.mem_comap, Ideal.mem_map_of_equiv]
      constructor
      · intro hx
        exact ⟨algebraMap (𝓞 D.host.F) (𝓞 D.host.E) x, by rw [← Ideal.mem_comap, hP0c]; exact hx, sigO_alg x⟩
      · rintro ⟨y, hy, hyx⟩
        have : y = algebraMap (𝓞 D.host.F) (𝓞 D.host.E) x := by
          rw [← sigO_alg x] at hyx; exact sigO.injective hyx
        rw [← hP0c, Ideal.mem_comap, ← this]; exact hy
    have hσ := huniq _ _ hσP hP0
    have h2 : sigO θ - algebraMap (𝓞 D.host.F) (𝓞 D.host.E) a ∈ P0 := by
      rw [← hσ, ← sigO_alg a, ← map_sub]
      exact Ideal.mem_map_of_mem _ h1
    apply hθt
    rw [hts]
    have := P0.sub_mem h1 h2
    rwa [sub_sub_sub_cancel_right] at this
  rw [hfac, he1, pow_one]
  exact hP0max.isPrime
end Formalism.L2.SG.Pf.AlTieEta
