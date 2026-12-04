-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.nonempty_isogeny_of_cmCurve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:20:07.786037+00:00
-- url     : https://prove2.me/submissions/43900fbf-043e-4bc0-9ebc-a1e18f858eed

import Mathlib
import Definitions.hex_d4.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimes
import Definitions.hex_50.hex_1a.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldModels
import Theorems.hex_03.hex_14.Thm_GroundTheory_Global_Elliptic_existsUnique_smul_eq
import Theorems.hex_d3.hex_94.Thm_GroundTheory_Global_Elliptic_homConstSet_of_smul
import Theorems.hex_aa.hex_6e.Thm_GroundTheory_Global_Elliptic_map_mem_idealLattice
import Theorems.hex_f5.hex_5d.Thm_GroundTheory_Global_mem_homConstSet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian IntermediateField Polynomial
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (A B : CMCurve K) : Nonempty (Isogeny A.curve B.curve) := by
  classical
  obtain ⟨a, ha, -⟩ := existsUnique_smul_eq (algebraMap K ℂ) hK A.toEll B.toEll
  obtain ⟨I, rfl⟩ := classGroup_mk_surjective hK a
  obtain ⟨c, hc, hset⟩ := homConstSet_of_smul (algebraMap K ℂ) hK ha
  have hI : (((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K) ≠ ⊥ := by
    rw [Ne, FractionalIdeal.coeToSubmodule_eq_bot]
    exact Units.ne_zero _
  obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hmem : c * algebraMap K ℂ t ∈ (homConstSet A.curve B.curve : Set ℂ) := by
    rw [hset]
    exact ⟨_, map_mem_idealLattice _ ht, rfl⟩
  obtain ⟨Q, hQ⟩ := mem_homConstSet.1 hmem
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    rw [map_zero] at hQ
    exact mul_ne_zero hc ((_root_.map_ne_zero _).2 ht0) hQ.symm
  exact ⟨isogOfHom Q hQ0⟩
end GroundTheory.Global.Elliptic
