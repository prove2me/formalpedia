-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_isIntegral_coords_b551ce6d05d2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:26:19.716702+00:00
-- url     : https://prove2.me/submissions/894dea28-a521-404d-a8ad-b93db5543f9a

import Mathlib
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer
import Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
import Definitions.hex_30.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsIntegralVecCoordsOfMemAdelicLatticeOne
import Theorems.hex_22.hex_66.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_isUnit_det_traceGram_of_isUnit_4e2425c1f660
import Theorems.hex_e6.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_isIntegral_vecCoords_of_mem_adelicLattice_one_10358c7804a2
import Theorems.hex_02.hex_b3.Thm_GroundTheory_Automorphic_exists_int_isIntegral_hermTrace
import Theorems.hex_46.hex_d2.Thm_GroundTheory_Automorphic_exists_int_smul_mem_adelicLattice
import Theorems.hex_be.hex_2d.Thm_GroundTheory_Automorphic_exists_int_smul_mem_of_forall_isIntegral
import Theorems.hex_ee.hex_02.Thm_GroundTheory_Automorphic_vecCoords_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain GroundTheory.Automorphic
  GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [Field E] [NumberField E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
variable {H : Matrix ι ι E}
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
theorem _root_.solution (hH : IsUnit H.det) (g : unitaryPoints K E H (FinAdele K)) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ y ∈ adelicLattice b H g, ∀ a, IsIntegral ℤ ((m : K) * vecCoords K b y a) := by
  classical
  obtain ⟨r, hr0, hr⟩ := exists_int_smul_mem_adelicLattice (b := b) g
  obtain ⟨d₁, hd₁0, hd₁⟩ := exists_int_isIntegral_hermTrace b H
  obtain ⟨m, hm0, hm⟩ := exists_int_smul_mem_of_forall_isIntegral b H
    (isUnit_det_traceGram_of_isUnit b hH) ((d₁ * r : ℤ) : K) (by exact_mod_cast mul_ne_zero hd₁0 hr0)
  refine ⟨m, hm0, fun y hy a => ?_⟩
  have h1 : ∀ x ∈ adelicLattice b H 1, IsIntegral ℤ (((d₁ * r : ℤ) : K) * hermTrace K H K y x) := by
    intro x hx
    have := hd₁ g y _ hy (hr x (isIntegral_vecCoords_of_mem_adelicLattice_one b hx))
    rw [hermTrace_smul_right] at this
    rw [show ((d₁ * r : ℤ) : K) * hermTrace K H K y x = (d₁ : K) * ((r : K) * hermTrace K H K y x) by
      push_cast; ring]
    exact this
  have := isIntegral_vecCoords_of_mem_adelicLattice_one b (hm 1 y h1) a
  rwa [vecCoords_smul] at this
end GroundTheory.Heights₂.Heights.FiniteCovolume
