-- Prove2me | solution 1 for NRR.FiniteIncidenceCycle.orbitQuotient_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:36:04.167336+00:00
-- url     : https://prove2.me/submissions/d32bf3f7-bc5a-4d98-a6f0-5014b164ac04

import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Definitions.hex_79.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteAffineZeroCount
import Definitions.hex_3d.hex_a8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrbitIncidenceQuotient

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
open NRR
open scoped BigOperators
open NRR.FiniteIncidenceCycle
variable {R G : Type*} [CommRing R] [Group G] [Fintype G]
variable (C : FiniteIncidenceCycle R)
variable [MulAction G C.TopCell] [MulAction G C.Facet]
namespace NRR.FiniteIncidenceCycle
theorem _root_.solution
    (E : EquivariantData (G := G) C)
    (q : TopOrbit (G := G) C) :
    (orbitQuotient (G := G) C E).coefficient q = orbitCoefficient (G := G) C q :=
  rfl
end NRR.FiniteIncidenceCycle
