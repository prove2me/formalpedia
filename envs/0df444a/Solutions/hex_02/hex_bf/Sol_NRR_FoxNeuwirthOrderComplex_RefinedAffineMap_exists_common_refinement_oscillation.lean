-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.exists_common_refinement_oscillation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:12:41.153206+00:00
-- url     : https://prove2.me/submissions/1c8d78ae-7cc8-4f67-bbef-da403368caa8

import Definitions.hex_47.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantReferenceCoordinateMap
import Definitions.hex_6c.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_CoordinateEquivariance
import Definitions.hex_3a.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceSubdivisionRegular
import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
import Mathlib.Topology.UniformSpace.HeineCantor
import Definitions.hex_fd.hex_8f.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionZeroFreeApproximation
import Theorems.hex_60.hex_ab.Thm_NRR_Geometry_ConvexBody_isBounded
import Theorems.hex_24.hex_3e.Thm_NRR_IsPrimeEquivariant_comp
import Theorems.hex_d2.hex_04.Thm_SphereOddDegree_AffineBarycentricSubdivision_exists_diam_range_affineCompMap_lt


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
    (hp : Nat.Prime p)
    (F : ContinuousCoordinateMap p)
    {eps : Real} (heps : 0 < eps) :
    ∃ N : Nat, ∀ (q : TopCell hp N)
      (u v : StandardSimplex (p - 1)),
      dist (F (chart hp N q (StandardSimplex.toDelta u)))
        (F (chart hp N q (StandardSimplex.toDelta v))) < eps := by
  classical
  let Q := PrimeOrbitCycle.TopOrbit hp
  by_cases hQ : Nonempty Q
  · have huc : ∀ q : Q,
        UniformContinuous
          (F.comp (ReferenceAffineOrbitCount.topRepr hp q).realizationContinuousMap) := by
      intro q
      exact CompactSpace.uniformContinuous_of_continuous
        (F.comp (ReferenceAffineOrbitCount.topRepr hp q).realizationContinuousMap).continuous
    obtain ⟨delta, hdelta⟩ :
        ∃ delta : Q → Real, ∀ q, 0 < delta q ∧
          ∀ a b : Delta (p - 1), dist a b < delta q →
            dist ((F.comp (ReferenceAffineOrbitCount.topRepr hp q).realizationContinuousMap) a)
              ((F.comp (ReferenceAffineOrbitCount.topRepr hp q).realizationContinuousMap) b) < eps := by
      refine ⟨fun q => Classical.choose
        ((Metric.uniformContinuous_iff.1 (huc q)) eps heps), ?_⟩
      intro q
      exact Classical.choose_spec ((Metric.uniformContinuous_iff.1 (huc q)) eps heps)
    let deltas : Finset Real := Finset.univ.image delta
    have hdeltas : deltas.Nonempty :=
      ⟨delta (Classical.choice hQ), Finset.mem_image_of_mem delta (Finset.mem_univ _)⟩
    let d : Real := deltas.min' hdeltas
    have hdpos : 0 < d := by
      have hdmem := Finset.min'_mem deltas hdeltas
      obtain ⟨q, _, heq⟩ := Finset.mem_image.mp hdmem
      change 0 < deltas.min' hdeltas
      rw [← heq]
      exact (hdelta q).1
    have hdle : ∀ q : Q, d ≤ delta q := by
      intro q
      exact Finset.min'_le deltas (delta q)
        (Finset.mem_image_of_mem delta (Finset.mem_univ q))
    obtain ⟨N, hN⟩ := exists_diam_range_affineCompMap_lt (p - 1) d hdpos
    refine ⟨N, ?_⟩
    rintro ⟨q, rho⟩ u v
    let rho' : Fin N → Equiv.Perm (Fin (p - 1 + 1)) :=
      fun k => Simplex.refinementIndexPerm (rho k)
    change
      dist
        ((F.comp (ReferenceAffineOrbitCount.topRepr hp q).realizationContinuousMap)
          ((affineCompMap (p - 1) N rho') (StandardSimplex.toDelta u)))
        ((F.comp (ReferenceAffineOrbitCount.topRepr hp q).realizationContinuousMap)
          ((affineCompMap (p - 1) N rho') (StandardSimplex.toDelta v))) < eps
    apply (hdelta q).2
    apply lt_of_lt_of_le ?_ (hdle q)
    apply lt_of_le_of_lt (Metric.dist_le_diam_of_mem
      (isCompact_range (affineCompMap (p - 1) N rho').continuous).isBounded
      ⟨StandardSimplex.toDelta u, rfl⟩
      ⟨StandardSimplex.toDelta v, rfl⟩) (hN rho')
  · refine ⟨0, ?_⟩
    intro q
    exact (hQ ⟨q.1⟩).elim
end NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
