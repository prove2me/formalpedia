-- Prove2me | solution 1 for GroundTheory.Automorphic.exists_int_mul_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:13:30.258052+00:00
-- url     : https://prove2.me/submissions/09713412-9b70-4faa-9518-58df8cff8cea

import Mathlib
import Definitions.hex_2c.hex_11.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Places
import Definitions.hex_c2.hex_5d.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_LatticeCompact
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_47.hex_e1.Def_GroundTheory_GlobalFields_Adele_Topology
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain GroundTheory.Global
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
namespace GroundTheory.Automorphic
theorem _root_.solution (s : Finset K) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ z ∈ s, IsIntegral ℤ ((m : K) * z) := by
  classical
  let ω := integralBasis K
  let m : ℤ := ∏ z ∈ s, ∏ t, ((ω.repr z t).den : ℤ)
  refine ⟨m, ?_, fun z hz => ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun z _ => Finset.prod_ne_zero_iff.2 fun t _ => by
      exact_mod_cast (ω.repr z t).den_nz
  · have hω : ∀ t, IsIntegral ℤ (ω t) := fun t => by
      rw [integralBasis_apply]
      exact RingOfIntegers.isIntegral_coe _
    have hdvd : ∀ t, ((ω.repr z t).den : ℤ) ∣ m := fun t =>
      (Finset.dvd_prod_of_mem (fun t => ((ω.repr z t).den : ℤ)) (Finset.mem_univ t)).trans
        (Finset.dvd_prod_of_mem (fun z => ∏ t, ((ω.repr z t).den : ℤ)) hz)
    have hz' : (m : K) * z = ∑ t, ((m * ω.repr z t : ℚ) : K) * ω t := by
      conv_lhs => rw [← ω.sum_repr z]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Rat.smul_def]
      push_cast
      ring
    rw [hz']
    refine IsIntegral.sum _ fun t _ => IsIntegral.mul ?_ (hω t)
    obtain ⟨k, hk⟩ := hdvd t
    have : (m * ω.repr z t : ℚ) = (k * (ω.repr z t).num : ℤ) := by
      rw [hk]
      push_cast
      rw [mul_comm ((ω.repr z t).den : ℚ) k, mul_assoc, Rat.den_mul_eq_num]
    rw [this, Rat.cast_intCast]
    exact isIntegral_algebraMap (x := ((k * (ω.repr z t).num : ℤ)))
end GroundTheory.Automorphic
