-- Prove2me | solution 1 for GlobalTheory.FractionRingRootRange.isAlgClosed_fractionRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:28:27.177668+00:00
-- url     : https://prove2.me/submissions/2325d79e-9d5b-44bf-ab42-5c10e47dddf3

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_5a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgClosedFractionRing
import Theorems.hex_ac.hex_79.Thm_GlobalTheory_FractionRingRootRange_root_mem_range
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.FractionRingRootRange
namespace GlobalTheory.FractionRingRootRange
theorem _root_.solution (A : Type) [CommRing A] [IsDomain A] (h : GlobalTheory.EtC.AIC A) :
    IsAlgClosed (FractionRing A) := by
  refine IsAlgClosed.of_exists_root _ fun p hmon hirr => ?_
  have hdeg : p.degree ≠ 0 := (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p.map (algebraMap (FractionRing A) (AlgebraicClosure (FractionRing A))))
    (by rwa [degree_map])
  have hpz : aeval z p = 0 := by
    rw [aeval_def, ← eval_map]
    exact hz
  obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) p
  have hbK : algebraMap A (FractionRing A) b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hbM
  have hq0 : IsLocalization.integerNormalization (nonZeroDivisors A) p ≠ 0 := by
    intro h0
    have h1 := congrArg (fun r => r.coeff p.natDegree) hb
    simp only [h0, Polynomial.map_zero, coeff_zero, coeff_smul, hmon.coeff_natDegree] at h1
    rw [Algebra.smul_def, mul_one] at h1
    exact hbK h1.symm
  have hqz : aeval z (IsLocalization.integerNormalization (nonZeroDivisors A) p) = 0 := by
    rw [← aeval_map_algebraMap (FractionRing A), hb, Algebra.smul_def, map_mul, hpz, mul_zero]
  have inj : ∀ x : A, algebraMap A (AlgebraicClosure (FractionRing A)) x = 0 → x = 0 := by
    intro x hx
    rw [IsScalarTower.algebraMap_apply A (FractionRing A), map_eq_zero] at hx
    exact IsFractionRing.to_map_eq_zero_iff.mp hx
  have hw := integralNormalization_aeval_eq_zero hqz inj
  have hmon' : (integralNormalization (IsLocalization.integerNormalization (nonZeroDivisors A) p)).Monic := by
    exact monic_integralNormalization hq0
  obtain ⟨a, ha⟩ := root_mem_range (B := AlgebraicClosure (FractionRing A)) h _ _ _ rfl hmon' hw
  set c := (IsLocalization.integerNormalization (nonZeroDivisors A) p).leadingCoeff
  have hc : algebraMap A (FractionRing A) c ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    exact leadingCoeff_ne_zero.mpr hq0
  have ha' : algebraMap A (AlgebraicClosure (FractionRing A)) a =
      algebraMap A (AlgebraicClosure (FractionRing A)) c * z := by
    rw [ha]
  refine ⟨algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) c, ?_⟩
  have hcB : algebraMap (FractionRing A) (AlgebraicClosure (FractionRing A)) (algebraMap A (FractionRing A) c) ≠ 0 :=
    (_root_.map_ne_zero _).mpr hc
  have hx : algebraMap (FractionRing A) (AlgebraicClosure (FractionRing A))
      (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) c) = z := by
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, ha']
    rw [← IsScalarTower.algebraMap_apply] at hcB
    field_simp
  apply (algebraMap (FractionRing A) (AlgebraicClosure (FractionRing A))).injective
  rw [map_zero, ← eval₂_hom, ← eval_map, hx]
  exact hz
end GlobalTheory.FractionRingRootRange
