-- Prove2me | solution 1 for NRR.AAK.simplestRoute_primeOrbitCycle_complete
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:02:38.772686+00:00
-- url     : https://prove2.me/submissions/b36ad168-6d27-43bf-9210-1ab84a0644a8

import Mathlib.GroupTheory.SpecificGroups.Alternating
import Definitions.hex_4e.hex_dd.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagEncodingStepTwo
import Definitions.hex_3d.hex_a8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrbitIncidenceQuotient
import Definitions.hex_56.hex_a9.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrbitRepresentatives
import Definitions.hex_c8.hex_20.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeOrbitCycle

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open scoped BigOperators
variable {p d : Nat}
open NRR.AAK
namespace NRR.AAK
theorem _root_.solution :
    ∀ {p : Nat} (hp : Nat.Prime p),
      Nonempty (FiniteIncidenceCycle.{0, 0, 0} (ZMod p)) :=
  fun hp => ⟨FoxNeuwirthOrderComplex.PrimeOrbitCycle.orbitCycle hp⟩
end NRR.AAK
