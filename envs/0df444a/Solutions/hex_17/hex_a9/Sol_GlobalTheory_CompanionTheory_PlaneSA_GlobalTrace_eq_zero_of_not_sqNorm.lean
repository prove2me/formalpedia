-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.GlobalTrace.eq_zero_of_not_sqNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:13:07.26336+00:00
-- url     : https://prove2.me/submissions/95e31399-48b6-4e28-b7f0-b0d83b9b8875

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_ce.hex_b4.Def_GroundTheory_AutomorphicForms_HermitianBinaryValues
import Definitions.hex_e3.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HassePrincipleNormTrace
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_f1.hex_1d.Thm_GroundTheory_Automorphic_SqNorm_inv
import Theorems.hex_e3.hex_2c.Thm_GroundTheory_Automorphic_SqNorm_mul
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_77.hex_c3.Thm_GroundTheory_Automorphic_sqNorm_of_eq_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open GroundTheory.Automorphic GroundTheory.Global
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.GlobalTrace
namespace GlobalTheory.CompanionTheory.PlaneSA.GlobalTrace
theorem _root_.solution {K : Type} [Field K] (h2 : (2 : K) ≠ 0) {d β : K} (hd0 : d ≠ 0)
    (h : ¬ SqNorm d β) {a b c e : K}
    (hz : (a ^ 2 - d * b ^ 2) - β * (c ^ 2 - d * e ^ 2) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0 := by
  have hd : ∀ r : K, r ^ 2 ≠ d := by
    intro r hr
    have hr0 : r ≠ 0 := by rintro rfl; exact hd0 (by rw [← hr]; ring)
    exact h (sqNorm_of_eq_sq h2 hr.symm hr0 β)
  have hN : ∀ x y : K, x ^ 2 - d * y ^ 2 = 0 → x = 0 ∧ y = 0 := by
    intro x y hxy
    have hy : y = 0 := by
      by_contra hy
      refine hd (x / y) ?_
      field_simp
      linear_combination hxy
    subst hy
    refine ⟨?_, rfl⟩
    have : x ^ 2 = 0 := by linear_combination hxy
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  by_cases hn : c ^ 2 - d * e ^ 2 = 0
  · obtain ⟨rfl, rfl⟩ := hN c e hn
    obtain ⟨rfl, rfl⟩ := hN a b (by linear_combination hz)
    exact ⟨rfl, rfl, rfl, rfl⟩
  · exfalso
    apply h
    have hA : SqNorm d (a ^ 2 - d * b ^ 2) := ⟨a, b, rfl⟩
    have hB : SqNorm d (c ^ 2 - d * e ^ 2) := ⟨c, e, rfl⟩
    have := hA.mul hB.inv
    have he : (a ^ 2 - d * b ^ 2) * (c ^ 2 - d * e ^ 2)⁻¹ = β := by
      field_simp
      linear_combination hz
    rwa [he] at this
end GlobalTheory.CompanionTheory.PlaneSA.GlobalTrace
