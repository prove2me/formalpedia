-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.exists_norm_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:21:04.309319+00:00
-- url     : https://prove2.me/submissions/709f33fa-6e77-41e6-b6cb-f20f5b66b1d5

import Definitions.hex_47.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantReferenceCoordinateMap
import Definitions.hex_6c.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_CoordinateEquivariance
import Definitions.hex_3a.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceSubdivisionRegular
import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
import Mathlib.Topology.UniformSpace.HeineCantor
import Definitions.hex_fd.hex_8f.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionZeroFreeApproximation

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
theorem _root_.solution
    (F : ContinuousCoordinateMap p) :
    ∃ B : Real, 0 < B ∧ ∀ x : Realization p, ‖F x‖ < B := by
  have hcont : Continuous (fun x : Realization p => ‖F x‖) := F.continuous.norm
  obtain ⟨x0, hx0⟩ :=
    IsCompact.exists_isMaxOn (isCompact_univ : IsCompact (Set.univ : Set (Realization p)))
      ⟨Classical.choice inferInstance, Set.mem_univ _⟩ hcont.continuousOn
  refine ⟨‖F x0‖ + 1, by positivity, ?_⟩
  intro x
  exact lt_of_le_of_lt (hx0.2 (Set.mem_univ x)) (lt_add_one _)
end NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
