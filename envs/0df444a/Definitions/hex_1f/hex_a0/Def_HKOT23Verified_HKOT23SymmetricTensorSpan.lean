-- Prove2me | Definitions.hex_1f.hex_a0.Def_HKOT23Verified_HKOT23SymmetricTensorSpan
-- name    : HKOT23Verified_HKOT23SymmetricTensorSpan
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:42:50.969147+00:00
-- url     : https://prove2.me/theorems/1fa07f65-fdf1-5247-b176-0b26b93716c5
-- statement:
--   For a word of length $r$ over a type with decidable equality, define its finitely supported multiplicity function, recording the number of occurrences of each symbol. This groups tensor-basis words by occupation numbers in the proof of the span of symmetric pure tensor powers.
-- source:
--   HKOT23 Appendix C and its BHH16, Schur-Weyl, and exact gate-synthesis dependencies. Source-aligned local formalization: HKOT23SymmetricTensorSpan.lean. https://arxiv.org/pdf/1208.0692v4

import Mathlib
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HKOT23.BHH

noncomputable def wordMultiplicity {K : Type*} [DecidableEq K] {r : ℕ}
    (w : Fin r → K) : K →₀ ℕ := ∑ i,Finsupp.single (w i) 1











end HKOT23.BHH

end


