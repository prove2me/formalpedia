-- Prove2me | solution 1 for UpperTheory.TorsionCardinalitySetup.mem_smul_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:10:11.648197+00:00
-- url     : https://prove2.me/submissions/ca2942c1-3cad-450c-a5ff-7b5c9fbbd40f

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorEqNsmulOfAdelicNsmulStatement
import Definitions.hex_23.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDvdOfEqNatMulIntegralAdeleAwayFromPStatement
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionEqLatticeVectorAddNsmulStatement
import Definitions.hex_35.hex_d5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TraceIdentityOfTjElement
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_9d.hex_03.Thm_P2M_GlobalTheory_UnRep_WeakApprox_map_smul___9facef897ec7
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.TorsionCardinalitySetup
variable {R La V P : Type} [CommRing R] [AddCommGroup La] [Module R La] [AddCommGroup V] [Module R V] [Group P]
variable {Λ : Submodule R V} {ι : La →ₗ[R] V} {H₀ U U' J : V →ₗ[R] V} {M : ℕ}
namespace UpperTheory.TorsionCardinalitySetup
theorem _root_.solution (I : Ideal R) (v : Λ) :
    Submodule.Quotient.mk (p := (Λ.map H₀).submoduleOf Λ) v ∈ (I • ⊤ : Submodule R (Qt Λ H₀)) ↔ v.1 ∈ Λ.map H₀ ⊔ I • Λ := by
  have h1 : (I • ⊤ : Submodule R (Qt Λ H₀)) =
      (I • ⊤ : Submodule R Λ).map ((Λ.map H₀).submoduleOf Λ).mkQ := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
  rw [h1]
  change v ∈ Submodule.comap ((Λ.map H₀).submoduleOf Λ).mkQ
    ((I • ⊤ : Submodule R Λ).map ((Λ.map H₀).submoduleOf Λ).mkQ) ↔ _
  rw [Submodule.comap_map_mkQ, Submodule.mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, he⟩
    exact ⟨y.1, hy, z.1, (Submodule.mem_smul_top_iff I Λ z).mp hz, by rw [← he]; rfl⟩
  · rintro ⟨y, hy, z, hz, he⟩
    have hzΛ : z ∈ Λ := Submodule.smul_le_right hz
    have hyΛ : y ∈ Λ := by
      have : y = v.1 - z := eq_sub_of_add_eq he
      rw [this]
      exact Λ.sub_mem v.2 hzΛ
    refine ⟨⟨y, hyΛ⟩, hy, ⟨z, hzΛ⟩, (Submodule.mem_smul_top_iff I Λ _).mpr hz, ?_⟩
    ext
    exact he
end UpperTheory.TorsionCardinalitySetup
