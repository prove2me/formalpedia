-- Prove2me | solution 1 for GlobalTheory.DiscAutLenOne.cond_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:38:39.097638+00:00
-- url     : https://prove2.me/submissions/6982cd3a-c0de-47ad-9afd-918a4ed6a8a1

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_df.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_AlphaDiscriminantHolds
import Definitions.hex_04.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_JordanSplittingExists
import Definitions.hex_8c.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DiscEquiv
import Definitions.hex_cf.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FibreCountingDataFurther
import Definitions.hex_33.hex_ed.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_NormOneMkIff
import Definitions.hex_5e.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscriminantModuleIsometriesEqNormOneResidues
import Theorems.hex_bc.hex_50.Thm_GlobalTheory_DiscAutLenOne_div_mem_of_zero
import Theorems.hex_ce.hex_05.Thm_GlobalTheory_DiscAutLenOne_div_mem_iff_one
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_6f.hex_f3.Thm_Formalism_HermitianLattices_Ext_L3_HU_mem_SP_iff_locF
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq
import Theorems.hex_be.hex_5b.Thm_Formalism_L2_SG_Pf_G2_smul_eq_jK
import Theorems.hex_b6.hex_6e.Thm_Formalism_L2_SG_Pf_fibreCountingData_JD_crd_u
import Theorems.hex_c9.hex_6d.Thm_Formalism_L2_SG_Pf_fibreCountingData_JD_h_sub_mem
import Theorems.hex_ed.hex_60.Thm_Formalism_L2_SG_Pf_fibreCountingData_JD_memA
import Theorems.hex_08.hex_a1.Thm_Formalism_L2_SG_Pf_fibreCountingData_JD_u_mem
import Theorems.hex_c9.hex_12.Thm_Formalism_L2_SG_Pf_fibreCountingData_h_expand
import Theorems.hex_db.hex_2d.Thm_Formalism_L2_SG_Pf_fibreCountingData_jK_conjO
import Theorems.hex_d0.hex_ec.Thm_Formalism_L2_SG_Pf_fibreCountingData_star_mem_SP
import Theorems.hex_8d.hex_62.Thm_P2M_Formalism_L2_SG_Pf_G2_jK___ne_zero_6beb2ceebc99
import Theorems.hex_5c.hex_90.Thm_P2M_Formalism_L2_SG_Pf_G2_star_jK___e61469dbc055
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero



set_option autoImplicit false
open NumberField GlobalTheory.Mass Formalism.HermitianLatticesTheory Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.DiscAutLenOne
open Formalism.L2.SG.Pf.G2 Formalism.L2.SG.Pf.fibreCountingData
variable {K F V : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
  [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
local notation "ι" => algebraMap (𝓞 F) (𝓞 K)
local notation "jK" => algebraMap (𝓞 K) K
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {L : Submodule (𝓞 K) V} {𝔭 : Ideal (𝓞 F)} {m : ℕ}
  {b : Fin m → V} {a : Fin m → 𝓞 F}
namespace GlobalTheory.DiscAutLenOne
theorem _root_.solution (J : JD h L 𝔭 b a) {i : Fin m} (hi : vF 𝔭 (a i) = 1)
    (hj : ∀ j, j ≠ i → vF 𝔭 (a j) = 0) (c : 𝓞 K) :
    (∀ x y x' y' : ↥(locF 𝔭 (dualIn h ⊤ L)),
      (Submodule.Quotient.mk x' : DiscMod h ⊤ L 𝔭) =
        algebraMap (𝓞 K) (Module.End (𝓞 K) (DiscMod h ⊤ L 𝔭)) c (Submodule.Quotient.mk x) →
      (Submodule.Quotient.mk y' : DiscMod h ⊤ L 𝔭) =
        algebraMap (𝓞 K) (Module.End (𝓞 K) (DiscMod h ⊤ L 𝔭)) c (Submodule.Quotient.mk y) →
      h (x' : V) (y' : V) - h (x : V) (y : V) ∈ locF 𝔭 (1 : Submodule (𝓞 K) K)) ↔
      conjO K c * c - 1 ∈ extP K 𝔭 ^ 1 := by
  have := J.max.isPrime
  have hjc : jK (conjO K c * c - 1) = star (jK c) * jK c - 1 := by
    rw [map_sub, map_mul, map_one, jK_conjO]
  constructor
  · intro H
    let u : ↥(locF 𝔭 (dualIn h ⊤ L)) := ⟨_, J.u_mem i⟩
    have e1 : (Submodule.Quotient.mk (c • u) : DiscMod h ⊤ L 𝔭) =
        algebraMap (𝓞 K) (Module.End (𝓞 K) (DiscMod h ⊤ L 𝔭)) c (Submodule.Quotient.mk u) := by
      rw [Module.algebraMap_end_apply, Submodule.Quotient.mk_smul]
    have H1 := H u u (c • u) (c • u) e1 e1
    rw [← HU.mem_SP_iff_locF] at H1
    have huu : h (u : V) (u : V) = 1 / jK (ι (a i)) := by
      rw [h_expand J.orth J.diag J.ne J.bX J.loc J.max.isPrime J.lat, Finset.sum_eq_single i]
      · simp only [u]
        rw [J.crd_u, if_pos rfl, star_div₀, star_one, star_jK_ι J.fix]
        field_simp [jK_ι_ne_zero (J.ne i)]
      · intro k _ hk
        simp only [u]
        rw [J.crd_u, if_neg hk, star_zero, zero_mul, zero_mul]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    have e2 : h ((c • u : ↥(locF 𝔭 (dualIn h ⊤ L))) : V) ((c • u : ↥(locF 𝔭 (dualIn h ⊤ L))) : V) -
        h (u : V) (u : V) = jK (conjO K c * c - 1) / jK (ι (a i)) := by
      rw [Submodule.coe_smul, smul_eq_jK c, LinearMap.map_smulₛₗ₂, LinearMap.map_smul,
        smul_eq_mul, smul_eq_mul, starRingEnd_apply, huu, hjc]
      ring
    rw [e2] at H1
    exact (div_mem_iff_one J hi _).1 H1
  · intro hc x y x' y' hx hy
    rw [Module.algebraMap_end_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
      Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub, Submodule.coe_smul] at hx hy
    rw [← HU.mem_SP_iff_locF]
    have e : h (x' : V) (y' : V) - h (x : V) (y : V) =
        (h (x' : V) (y' : V) - h (c • (x : V)) (c • (y : V))) +
          (h (c • (x : V)) (c • (y : V)) - h (x : V) (y : V)) := by ring
    rw [e]
    refine add_mem (J.h_sub_mem _ _ _ _ (Submodule.smul_mem _ c x.2) (Submodule.smul_mem _ c y.2)
      hx hy) ?_
    have e3 : h (c • (x : V)) (c • (y : V)) - h (x : V) (y : V) =
        (star (jK c) * jK c - 1) * h (x : V) (y : V) := by
      rw [smul_eq_jK c, smul_eq_jK c, LinearMap.map_smulₛₗ₂, LinearMap.map_smul,
        smul_eq_mul, smul_eq_mul, starRingEnd_apply]
      ring
    rw [e3, h_expand J.orth J.diag J.ne J.bX J.loc J.max.isPrime J.lat, Finset.mul_sum]
    refine sum_mem fun k _ => ?_
    have hxA := (J.memA x).1 x.2 k
    have hyA := (J.memA y).1 y.2 k
    have hW : jK (conjO K c * c - 1) / jK (ι (a k)) ∈ HU.SP K 𝔭 := by
      by_cases hk : k = i
      · subst hk; exact (div_mem_iff_one J hi _).2 hc
      · exact div_mem_of_zero J (hj k hk) _
    have hne := jK_ι_ne_zero (K := K) (J.ne k)
    have e4 : (star (jK c) * jK c - 1) * (star (crd h b a (x : V) k) * jK (ι (a k)) * crd h b a (y : V) k) =
        star (jK (ι (a k)) * crd h b a (x : V) k) * (jK (conjO K c * c - 1) / jK (ι (a k))) *
          (jK (ι (a k)) * crd h b a (y : V) k) := by
      rw [star_mul', star_jK_ι J.fix, hjc]
      field_simp
    rw [e4]
    exact mul_mem (mul_mem (star_mem_SP J.fix hxA) hW) hyA
end GlobalTheory.DiscAutLenOne
