-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.topExtension_card_cast_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:49:18.24541+00:00
-- url     : https://prove2.me/submissions/6e930f66-e81e-49d8-b465-00552714ee75

import Definitions.hex_f0.hex_87.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagSubdivision
import Definitions.hex_ea.hex_97.Def_NRR_PrimePolyhedron_FoxNeuwirth_FacetShuffleEquiv
import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
variable {p d : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision
namespace NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision
theorem _root_.solution
    (hp : Nat.Prime p) (a : BarredPermutation p) :
    (Fintype.card (FoxNeuwirth.TopExtension a) : ZMod p) = 0 := by
  rw [FoxNeuwirth.card_topExtension]
  have hdivInt : (p : Int) ∣ (FoxNeuwirth.topExtensionMultiplicity a : Int) := by
    exact_mod_cast FoxNeuwirth.prime_dvd_topExtensionMultiplicity hp
      (FoxNeuwirth.facetShuffleCardinality hp) a
  have hcast : ((FoxNeuwirth.topExtensionMultiplicity a : Int) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (FoxNeuwirth.topExtensionMultiplicity a : Int) p).2
      hdivInt
  exact_mod_cast hcast
end NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision
