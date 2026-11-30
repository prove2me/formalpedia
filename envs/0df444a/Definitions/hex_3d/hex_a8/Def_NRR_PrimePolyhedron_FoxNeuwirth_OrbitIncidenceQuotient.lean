-- Prove2me | Definitions.hex_3d.hex_a8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrbitIncidenceQuotient
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_OrbitIncidenceQuotient
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:35:23.796713+00:00
-- url     : https://prove2.me/theorems/3da83d73-a221-531b-93e1-6ff1877fcfb4
-- title:
--   Orbit Incidence Quotient
-- statement:
--   Definitions and structural lemmas for Orbit Incidence Quotient, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrbitIncidenceQuotient.lean

import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Definitions.hex_79.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteAffineZeroCount
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
namespace NRR
open scoped BigOperators
namespace FiniteIncidenceCycle
variable {R G : Type*} [CommRing R] [Group G] [Fintype G]
structure EquivariantData
    (C : FiniteIncidenceCycle R)
    [MulAction G C.TopCell] [MulAction G C.Facet] : Prop where
  coefficient_smul : ∀ (g : G) (c : C.TopCell), C.coefficient (g • c) = C.coefficient c
  incidence_smul : ∀ (g : G) (f : C.Facet) (c : C.TopCell),
    C.incidence (g • f) (g • c) = C.incidence f c
variable (C : FiniteIncidenceCycle R)
variable [MulAction G C.TopCell] [MulAction G C.Facet]
abbrev TopOrbit := MulAction.orbitRel.Quotient G C.TopCell
abbrev FacetOrbit := MulAction.orbitRel.Quotient G C.Facet
noncomputable instance topOrbitFintype : Fintype (TopOrbit (G := G) C) :=
  Fintype.ofFinite _
noncomputable instance facetOrbitFintype : Fintype (FacetOrbit (G := G) C) :=
  Fintype.ofFinite _
noncomputable instance topOrbitDecidableEq : DecidableEq (TopOrbit (G := G) C) :=
  Classical.decEq _
noncomputable instance facetOrbitDecidableEq : DecidableEq (FacetOrbit (G := G) C) :=
  Classical.decEq _
noncomputable def topRepresentative (q : TopOrbit (G := G) C) : C.TopCell :=
  Quotient.out q
noncomputable def facetRepresentative (q : FacetOrbit (G := G) C) : C.Facet :=
  Quotient.out q
noncomputable def orbitCoefficient (q : TopOrbit (G := G) C) : R :=
  C.coefficient (topRepresentative (G := G) C q)
noncomputable def orbitIncidence
    (qf : FacetOrbit (G := G) C) (qt : TopOrbit (G := G) C) : R := by
  classical
  exact ∑ c : qt.orbit, C.incidence (facetRepresentative (G := G) C qf) c
theorem coefficient_eq_representative
    (E : EquivariantData (G := G) C)
    (q : TopOrbit (G := G) C) (c : q.orbit) :
    C.coefficient c = orbitCoefficient (G := G) C q := by
  classical
  unfold orbitCoefficient topRepresentative
  have hc : (c : C.TopCell) ∈ MulAction.orbit G (Quotient.out q) := by
    rw [← MulAction.orbitRel.Quotient.orbit_eq_orbit_out q Quotient.out_eq']
    exact c.property
  rcases MulAction.mem_orbit_iff.mp hc with ⟨g, hg⟩
  rw [← hg, E.coefficient_smul]
theorem orbitBoundary_eq_coveringBoundary
    (E : EquivariantData (G := G) C)
    (qf : FacetOrbit (G := G) C) :
    (∑ qt : TopOrbit (G := G) C,
      orbitIncidence (G := G) C qf qt * orbitCoefficient (G := G) C qt) =
    ∑ c : C.TopCell,
      C.incidence (facetRepresentative (G := G) C qf) c * C.coefficient c := by
  classical
  let e := MulAction.selfEquivSigmaOrbits' G C.TopCell
  calc
    (∑ qt : TopOrbit (G := G) C,
      orbitIncidence (G := G) C qf qt * orbitCoefficient (G := G) C qt) =
        ∑ qt : TopOrbit (G := G) C, ∑ c : qt.orbit,
          C.incidence (facetRepresentative (G := G) C qf) c * C.coefficient c := by
            apply Finset.sum_congr rfl
            intro qt hqt
            unfold orbitIncidence
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun c _ => ?_)
            rw [coefficient_eq_representative (G := G) C E qt c]
    _ = ∑ c : C.TopCell,
          C.incidence (facetRepresentative (G := G) C qf) c * C.coefficient c := by
            rw [← Equiv.sum_comp e.symm (fun c =>
              C.incidence (facetRepresentative (G := G) C qf) c * C.coefficient c)]
            rw [Fintype.sum_sigma (fun x =>
              C.incidence (facetRepresentative (G := G) C qf) (e.symm x) *
                C.coefficient (e.symm x))]
            rfl
noncomputable def orbitQuotient
    (E : EquivariantData (G := G) C) : FiniteIncidenceCycle R where
  TopCell := TopOrbit (G := G) C
  Facet := FacetOrbit (G := G) C
  incidence := orbitIncidence (G := G) C
  coefficient := orbitCoefficient (G := G) C
  boundary_zero := by
    intro qf
    rw [orbitBoundary_eq_coveringBoundary (G := G) C E qf]
    exact C.boundary_zero (facetRepresentative (G := G) C qf)
end FiniteIncidenceCycle
end NRR


