-- Prove2me | solution 1 for GlobalTheory.DiscAutLenOne.exists_smul_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:38:36.728695+00:00
-- url     : https://prove2.me/submissions/c4941f3b-93cf-4aa3-a95d-62b6bb087a76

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
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq
import Theorems.hex_07.hex_df.Thm_Formalism_L2_SG_Pf_G2_exists_sub_div_mem_SP
import Theorems.hex_b6.hex_6e.Thm_Formalism_L2_SG_Pf_fibreCountingData_JD_crd_u
import Theorems.hex_ed.hex_60.Thm_Formalism_L2_SG_Pf_fibreCountingData_JD_memA
import Theorems.hex_42.hex_f7.Thm_Formalism_L2_SG_Pf_fibreCountingData_JD_memB
import Theorems.hex_ec.hex_31.Thm_Formalism_L2_SG_Pf_fibreCountingData_crd_smul
import Theorems.hex_0f.hex_f7.Thm_Formalism_L2_SG_Pf_fibreCountingData_crd_sub
import Theorems.hex_8d.hex_62.Thm_P2M_Formalism_L2_SG_Pf_G2_jK___ne_zero_6beb2ceebc99


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution (J : JD h L 𝔭 b a) {i : Fin m} (hj : ∀ j, j ≠ i → vF 𝔭 (a j) = 0)
    (q : DiscMod h ⊤ L 𝔭) : ∃ c : 𝓞 K, q = c • gen J i := by
  have := J.max.isPrime
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hx := (J.memA x).1 x.2
  obtain ⟨z, hz⟩ := exists_sub_div_mem_SP J.max (J.ne i) (hx i)
  refine ⟨z, ?_⟩
  rw [gen, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap,
    Submodule.subtype_apply, Submodule.coe_sub, Submodule.coe_smul, J.memB]
  intro k
  rw [crd_sub, crd_smul, J.crd_u]
  split_ifs with hk
  · subst hk
    have e : crd h b a (x : V) k - jK z * (1 / jK (ι (a k))) =
        (jK (ι (a k)) * crd h b a (x : V) k - jK z) / jK (ι (a k)) := by
      rw [sub_div, mul_div_cancel_left₀ _ (jK_ι_ne_zero (J.ne k))]; ring
    rw [e]; exact hz
  · rw [mul_zero, sub_zero]
    have e : crd h b a (x : V) k = (jK (ι (a k)) * crd h b a (x : V) k) * (jK 1 / jK (ι (a k))) := by
      rw [map_one]; field_simp [jK_ι_ne_zero (J.ne k)]
    rw [e]
    exact mul_mem (hx k) (div_mem_of_zero J (hj k hk) 1)
end GlobalTheory.DiscAutLenOne
