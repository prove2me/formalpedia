-- Prove2me | solution 1 for UpperTheory.acyclic_spec_integral_algebra_strictHenselian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:32:37.244291+00:00
-- url     : https://prove2.me/submissions/dbcccec7-f54e-4b52-aa18-8c13741c5211

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_65.hex_1e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AcyclicSpecFiniteAlgebraStrictHenselian
import Definitions.hex_cb.hex_3e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TwistCohomologyCommutesWithFilteredColimits
import Definitions.hex_7c.hex_dd.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AcyclicSpecIntegralAlgebraStrictHenselian
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_92.hex_88.Thm_UpperTheory_acyclic_spec_finite_algebra_strictHenselian
import Theorems.hex_c8.hex_41.Thm_UpperTheory_twistCohomology_commutes_with_filtered_colimits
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace UpperTheory
theorem _root_.solution :
    ∀ (q : ℕ) (O R : Type) [CommRing O] [CommRing R] [Algebra O R] [Algebra.IsIntegral O R], SH O → IsUnit (q : O) → Acyc q (sp R) := by
  intro q O R _ _ _ _ hO hq n i hn
  have hqR : IsUnit (q : R) := by
    simpa using hq.map (algebraMap O R)
  have hz : ∀ x : Ht q (sp R) n i, x = 0 := by
    intro x
    obtain ⟨j, y, hy⟩ := (UpperTheory.twistCohomology_commutes_with_filtered_colimits q (UpperTheory.IntegralColim.FD O R) (UpperTheory.IntegralColim.FC O R)
      UpperTheory.IntegralColim.isColim n i).1 x hqR
    haveI := j.2
    have hA : Acyc q (sp j.1) := UpperTheory.acyclic_spec_finite_algebra_strictHenselian q O j.1 hO hq
    haveI := hA n i hn
    have hy0 : y = 0 := Subsingleton.elim (α := Ht q (sp j.1) n i) y 0
    rw [← hy, hy0]
    exact map_zero _
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩
end UpperTheory
