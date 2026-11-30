-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.continuous_rmatUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:31:46.710511+00:00
-- url     : https://prove2.me/submissions/df4565d2-c8e6-4a09-a1d6-1d7943fc41a9

import Mathlib
import Definitions.hex_3c.hex_74.Def_GroundTheory_AutomorphicForms_AnisotropicDivision
import Definitions.hex_41.hex_65.Def_GroundTheory_AutomorphicForms_AnisotropicDivisionCompact
import Theorems.hex_8b.hex_83.Thm_GroundTheory_Automorphic_Anisotropic_continuous_rmat_adele

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable (K : Type*) [Field K] [NumberField K] (D : Type*) [DivisionRing D] [Algebra K D]
attribute [local instance] adeleTensorTopology
attribute [local instance] isModuleTopology_adeleTensor
attribute [local instance] isTopologicalRing_adeleTensor
variable {K D}
variable [FiniteDimensional K D] {d : ℕ} (b : Basis (Fin d) K D)
attribute [local instance] t2Space_adeleTensor
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution : Continuous (rmatUnits b 𝔸[K]) :=
  Units.continuous_iff.2 ⟨(continuous_rmat_adele b).comp Units.continuous_val,
    (continuous_rmat_adele b).comp Units.continuous_coe_inv⟩
end GroundTheory.Automorphic.Anisotropic
