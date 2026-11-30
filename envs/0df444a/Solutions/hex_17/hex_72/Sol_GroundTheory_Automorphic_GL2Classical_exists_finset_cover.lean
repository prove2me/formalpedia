-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.exists_finset_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:44:16.437421+00:00
-- url     : https://prove2.me/submissions/d1c35004-6a77-4736-9249-942bb891bf5e

import Mathlib
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
import Definitions.hex_aa.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_HasModerateGrowthZero
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Theorems.hex_6f.hex_db.Thm_GroundTheory_Automorphic_AdelicGLn_isCompact_integralFiniteGL
import Theorems.hex_1c.hex_b6.Thm_GroundTheory_Automorphic_GL2Classical_isOpen_Gamma0Level
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Set Filter Topology
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global
variable {N : ℕ} [NeZero N] {k : ℤ}
variable (N)
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution :
    ∃ C : Finset (FiniteAdelicGL ℚ 2), ∀ x ∈ integralFiniteGL ℚ 2, ∃ c ∈ C, c⁻¹ * x ∈ Gamma0Level N := by
  obtain ⟨t, ht⟩ := (isCompact_integralFiniteGL ℚ 2).elim_finite_subcover
    (fun c : FiniteAdelicGL ℚ 2 => (fun x => c⁻¹ * x) ⁻¹' (Gamma0Level N : Set (FiniteAdelicGL ℚ 2)))
    (fun c => (isOpen_Gamma0Level N).preimage (continuous_const.mul continuous_id))
    (fun x _ => Set.mem_iUnion.2 ⟨x, show x⁻¹ * x ∈ (Gamma0Level N : Set (FiniteAdelicGL ℚ 2)) by
      rw [inv_mul_cancel]
      exact one_mem _⟩)
  refine ⟨t, fun x hx => ?_⟩
  obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 (ht hx)
  exact ⟨c, hc, hxc⟩
end GroundTheory.Automorphic.GL2Classical
