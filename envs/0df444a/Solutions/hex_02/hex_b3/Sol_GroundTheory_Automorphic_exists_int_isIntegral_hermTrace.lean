-- Prove2me | solution 1 for GroundTheory.Automorphic.exists_int_isIntegral_hermTrace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:19:36.423477+00:00
-- url     : https://prove2.me/submissions/8fe160ab-cbca-4547-862f-7fd89fe6cf35

import Mathlib
import Definitions.hex_2c.hex_11.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Places
import Definitions.hex_c2.hex_5d.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_LatticeCompact
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_47.hex_e1.Def_GroundTheory_GlobalFields_Adele_Topology
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Theorems.hex_36.hex_95.Thm_GroundTheory_Automorphic_exists_int_mul_isIntegral
import Theorems.hex_06.hex_a4.Thm_GroundTheory_Automorphic_algebraMap_hermTrace
import Theorems.hex_7f.hex_d7.Thm_GroundTheory_Automorphic_isIntegral_of_algebraMap_mem
import Theorems.hex_16.hex_3d.Thm_GroundTheory_Automorphic_algebraMap_mem_of_isIntegral
import Theorems.hex_c9.hex_d0.Thm_GroundTheory_Automorphic_hermTrace_eq_sum_traceGram
import Theorems.hex_36.hex_69.Thm_GroundTheory_Automorphic_hermTrace_mulVec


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
variable {H : Matrix ι ι E} {b}
variable (H b)
namespace GroundTheory.Automorphic
theorem _root_.solution : ∃ d : ℤ, d ≠ 0 ∧
    ∀ (g : unitaryPoints K E H (FinAdele K)) (x y : ι → K ⊗[K] E), x ∈ adelicLattice b H g →
      y ∈ adelicLattice b H g → IsIntegral ℤ ((d : K) * hermTrace K H K x y) := by
  classical
  obtain ⟨d, hd0, hd⟩ := exists_int_mul_isIntegral
    (Finset.univ.image fun p : (ι × κ) × (ι × κ) => traceGram H b p.1 p.2)
  refine ⟨d, hd0, fun g x y hx hy => isIntegral_of_algebraMap_mem ?_⟩
  rw [map_mul, algebraMap_hermTrace, ← hermTrace_mulVec g⁻¹,
    hermTrace_eq_sum_traceGram (H := H) (b := b) (FinAdele K), Finset.mul_sum]
  refine Subring.sum_mem _ fun a _ => ?_
  rw [Finset.mul_sum]
  refine Subring.sum_mem _ fun c _ => ?_
  have h1 := ((mem_stdLattice_iff b _ _).1 hx) a
  have h2 := ((mem_stdLattice_iff b _ _).1 hy) c
  have h3 := algebraMap_mem_of_isIntegral (hd _ (Finset.mem_image_of_mem _
    (Finset.mem_univ (a, c))))
  rw [map_mul, map_intCast] at h3
  have : algebraMap K (FinAdele K) d * (vecCoords (FinAdele K) b
      (unitaryMat g⁻¹ *ᵥ toFinAdele K E ι x) a * vecCoords (FinAdele K) b
      (unitaryMat g⁻¹ *ᵥ toFinAdele K E ι y) c * algebraMap K (FinAdele K) (traceGram H b a c)) =
      vecCoords (FinAdele K) b (unitaryMat g⁻¹ *ᵥ toFinAdele K E ι x) a *
        vecCoords (FinAdele K) b (unitaryMat g⁻¹ *ᵥ toFinAdele K E ι y) c *
        ((d : FinAdele K) * algebraMap K (FinAdele K) (traceGram H b a c)) := by
    rw [map_intCast]; ring
  rw [this]
  exact mul_mem (mul_mem h1 h2) h3
end GroundTheory.Automorphic
