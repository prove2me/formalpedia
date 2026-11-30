-- Prove2me | solution 1 for GroundTheory.Automorphic.intSmul_mem_adelicLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:50:50.057033+00:00
-- url     : https://prove2.me/submissions/ef9908f0-10fc-4edb-8113-b9b8f74636f6

import Mathlib
import Definitions.hex_2c.hex_11.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Places
import Definitions.hex_c2.hex_5d.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_LatticeCompact
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_47.hex_e1.Def_GroundTheory_GlobalFields_Adele_Topology
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Theorems.hex_39.hex_9c.Thm_GroundTheory_Automorphic_toFinAdele_smul
import Theorems.hex_48.hex_97.Thm_GroundTheory_Automorphic_stdLattice_smul
import Theorems.hex_5d.hex_97.Thm_GroundTheory_Automorphic_mem_adelicLattice
import Theorems.hex_63.hex_73.Thm_GroundTheory_Global_algebraMap_integers_mem_integralFiniteAdeles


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
variable (H : Matrix ι ι E)
variable {H b}
omit [Fintype κ]
namespace GroundTheory.Automorphic
theorem _root_.solution {g : unitaryPoints K E H (FinAdele K)} {x : ι → K ⊗[K] E}
    (hx : x ∈ adelicLattice b H g) (z : 𝓞 K) : (z : K) • x ∈ adelicLattice b H g := by
  rw [mem_adelicLattice, toFinAdele_smul, mulVec_smul]
  exact stdLattice_smul b hx (algebraMap_integers_mem_integralFiniteAdeles K z)
end GroundTheory.Automorphic
