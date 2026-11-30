-- Prove2me | solution 1 for NRR.BarredPermutation.sameBlock_relabel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:09:24.642128+00:00
-- url     : https://prove2.me/submissions/84ae1b79-f292-409c-be00-633016effc4b

import Mathlib
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation

set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : ℕ}
open NRR.BarredPermutation
namespace NRR.BarredPermutation
theorem _root_.solution
    (σ : Equiv.Perm (Fin p)) (c : BarredPermutation p) (i j : Fin p) :
    (c.relabel σ).SameBlock i j ↔
      c.SameBlock (σ.symm i) (σ.symm j) := by
  exact Iff.rfl
end NRR.BarredPermutation
