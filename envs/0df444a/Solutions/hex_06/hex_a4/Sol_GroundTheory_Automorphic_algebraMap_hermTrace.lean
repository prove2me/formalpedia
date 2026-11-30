-- Prove2me | solution 1 for GroundTheory.Automorphic.algebraMap_hermTrace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:58:54.139852+00:00
-- url     : https://prove2.me/submissions/b4b70ded-1293-4c96-90ec-6a389b7df54a

import Mathlib
import Definitions.hex_2c.hex_11.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Places
import Definitions.hex_c2.hex_5d.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_LatticeCompact
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_47.hex_e1.Def_GroundTheory_GlobalFields_Adele_Topology
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Theorems.hex_e1.hex_d5.Thm_GroundTheory_Automorphic_hermTrace_tensorMap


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
omit [Fintype κ] [DecidableEq ι]
namespace GroundTheory.Automorphic
theorem _root_.solution (x y : ι → K ⊗[K] E) :
    algebraMap K (FinAdele K) (hermTrace K H K x y) =
      hermTrace K H (FinAdele K) (toFinAdele K E ι x) (toFinAdele K E ι y) :=
  hermTrace_tensorMap (Algebra.ofId K (FinAdele K)) x y
end GroundTheory.Automorphic
