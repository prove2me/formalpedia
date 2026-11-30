-- Prove2me | solution 1 for GlobalTheory.finite_quotient_submoduleOf_of_isZLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:31:59.004037+00:00
-- url     : https://prove2.me/submissions/23317644-4148-4912-9ffe-7912dd1beb28

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_db.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteQuotientOfIsLatLe
import Theorems.hex_95.hex_41.Thm_GlobalTheory_finite_inter_of_discrete_submodule
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a8.hex_af.Thm_GlobalTheory_existsUnique_add_mem_latticeDomain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (M M' : Submodule ℤ E) [DiscreteTopology M]
    [IsZLattice ℝ M] [DiscreteTopology M'] (h : M ≤ M') :
    Finite (↥M' ⧸ M.submoduleOf M') := by
  have hfin' := finite_inter_of_discrete_submodule M' (latticeDomain_isBounded M)
  rw [← Set.finite_univ_iff]
  refine (hfin'.image (M.submoduleOf M').mkQ).subset ?_
  intro q _
  obtain ⟨x, rfl⟩ := (M.submoduleOf M').mkQ_surjective q
  obtain ⟨a, ha, -⟩ := existsUnique_add_mem_latticeDomain M (x : E)
  let y : M' := x + ⟨(a : E), h a.2⟩
  have hy : (y : E) = (x : E) + a := rfl
  refine ⟨y, by rw [Set.mem_setOf_eq, hy]; exact ha, ?_⟩
  show Submodule.Quotient.mk y = Submodule.Quotient.mk x
  rw [Submodule.Quotient.eq]
  show ((y - x : M') : E) ∈ M
  have : ((y - x : M') : E) = (a : E) := by
    rw [Submodule.coe_sub, hy]; abel
  rw [this]; exact a.2
end GlobalTheory
