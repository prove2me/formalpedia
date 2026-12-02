-- Prove2me | Definitions.hex_f1.hex_8d.Def_HKOT23Verified_HKOT23PermutationTraceRecurrence
-- name    : HKOT23Verified_HKOT23PermutationTraceRecurrence
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:42:52.120457+00:00
-- url     : https://prove2.me/theorems/f18d1c02-ca27-5a44-bf47-e004a30063d2
-- statement:
--   For a permutation $\pi$ of $r$ positions and a word $w$ of length $r$ over a $d$-symbol alphabet, define the predicate that permuting the positions leaves $w$ unchanged. It is the combinatorial condition counted in traces of tensor permutation operators.
-- source:
--   HKOT23 Appendix C and its BHH16, Schur-Weyl, and exact gate-synthesis dependencies. Source-aligned local formalization: HKOT23PermutationTraceRecurrence.lean. https://arxiv.org/pdf/1208.0692v4

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Mathlib
section
set_option autoImplicit false

namespace HKOT23.PermutationTrace
open IncoherentPurity.Adaptive (permutationOp)
attribute [local instance] Classical.propDecidable Classical.decEq

def FixedWord {d r : ℕ} (π : Equiv.Perm (Fin r)) (w : Fin r → Fin d) : Prop :=
  ∀ i,w (π i)=w i

















end HKOT23.PermutationTrace

end


