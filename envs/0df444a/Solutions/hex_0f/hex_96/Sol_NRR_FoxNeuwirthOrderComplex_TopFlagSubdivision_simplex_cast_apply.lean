-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.simplex_cast_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:49:03.586266+00:00
-- url     : https://prove2.me/submissions/1d08c885-de41-46de-bb26-1e9f8864062e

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
theorem _root_.solution {p d d' : Nat} (h : d = d') (s : Simplex p d) (j : Fin (d' + 1)) :
    (h ▸ s) j = s (Fin.cast (by rw [h]) j) := by
  subst h; rfl
end NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision
