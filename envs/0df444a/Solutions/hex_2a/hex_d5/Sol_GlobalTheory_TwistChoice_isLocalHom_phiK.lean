-- Prove2me | solution 1 for GlobalTheory.TwistChoice.isLocalHom_phiK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:14:40.475523+00:00
-- url     : https://prove2.me/submissions/52e590b5-d7cc-45cf-9794-c06acafd4470

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_23.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivMapLattice
import Definitions.hex_23.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsReadsAtOfCover
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable (D : D7)
variable {D}
namespace GlobalTheory.TwistChoice
theorem _root_.solution (i : D.ntw.Tw) (k : ℕ) : IsLocalHom (BlochKatoReduction.Gen.phiK D.ntw i k) := by
  haveI := D.ntw.Ok_fin i k
  haveI : FaithfulSMul (D.ntw.O i) (D.ntw.Ok i k) := (faithfulSMul_iff_algebraMap_injective _ _).2 (D.ntw.Ok_inj i k)
  haveI : IsLocalHom (algebraMap (D.ntw.O0 i) (D.ntw.O i)) := by
    refine ⟨fun y hy => ?_⟩
    by_contra hu
    haveI : CharZero (FractionRing (D.ntw.O0 i)) := (RingHom.charZero_iff (D.ntw.emb0 i).injective).1 inferInstance
    have hl : ((D.ntw.l i : ℕ) : D.ntw.O0 i) ≠ 0 := fun h => by
      have := congrArg (algebraMap _ (FractionRing (D.ntw.O0 i))) h
      rw [map_natCast, map_zero] at this
      exact (D.ntw.lPrime i).out.ne_zero (Nat.cast_eq_zero.1 this)
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (D.ntw.O0 i)
    obtain ⟨n, u, hu'⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hl hϖ
    have hy' : y ∈ IsLocalRing.maximalIdeal (D.ntw.O0 i) := hu
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hy'
    obtain ⟨a, rfl⟩ := hy'
    rw [map_mul] at hy
    refine D.ntw.O_l i ?_
    rw [← map_natCast (algebraMap (D.ntw.O0 i) (D.ntw.O i)), hu', map_mul, map_pow]
    exact (u.isUnit.map _).mul ((isUnit_of_mul_isUnit_left hy).pow n)
  unfold BlochKatoReduction.Gen.phiK
  infer_instance
end GlobalTheory.TwistChoice
