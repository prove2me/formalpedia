-- Prove2me | Definitions.hex_1c.hex_84.Def_RNotes_PartI_Chapter11_Entry_11_3_2
-- name    : RNotes_PartI_Chapter11_Entry_11_3_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:23:36.425016+00:00
-- url     : https://prove2.me/theorems/1c847a37-de39-5125-b66c-b44e1c5f8fd2
-- title:
--   Lost Notebook formalization support module PartI.Chapter11.Entry_11_3_2
-- statement:
--   Support module `RNotes.PartI.Chapter11.Entry_11_3_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter11.Entry_11_3_2 of the rnote repository at 10f18208.

import Definitions.hex_7c.hex_13.Def_RNotes_PartI_Chapter11_Statements
import Definitions.hex_3f.hex_5a.Def_RNotes_PartI_Chapter11_Entry_11_3_2_Proof

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 11.3.2

Andrews--Berndt, printed p. 254, one-based PDF p. 258 (lost notebook pp. 6, 16).
`H₆(q) := (q;q^6)_∞ (q^5;q^6)_∞ (q^6;q^6)_∞` is (11.3.2), printed p. 253 /
PDF p. 257 (Lean: `H6`); `φ(q) = ∑_{n∈ℤ} q^{n^2}` (Lean: `phi`).

Transcription, `|q| < 1`:

  (11.3.5)  `∑_{n≥0} (-q^2;q^2)_n q^{n(n+1)} / (q;q)_{2n+1} = H₆(-q) / φ(-q^2)`.

Lean proposition: `Entry_11_3.entry02` of `Statements`.

Proof: Entry 3.4.5 (`transformedSeries_evaluation`, Entry 3.4.1 at the removable
diagonal `a = q`) gives the sum as `(q;q²)∞ ψ(-q³)/φ(-q)`; the helper file
`Entry_11_3_2_Proof.lean` converts `ψ(-q³)`, `φ(-q)`, `φ(-q²)` to q-products and
checks the identity with `H6(-q)`.

Numerical check (mpmath, 40 digits, q = 0.31+0.22i, -0.45+0.1i, 0.5-0.3i):
residual `< 2e-40`.  Verdict: TRUE.  (Slater (28); proof left open.)
-/

namespace RNotes.PartI.Chapter11.Entry_11_3_2

open RNotes.PartI.Chapter11.Entry_11_3

/-- (11.3.5). -/
theorem entry_11_3_2 (q : ℂ) : entry02 q := by
  unfold entry02
  intro hq
  rw [Entry_11_3_2_Proof.sum_eq_transformedSeries]
  exact Entry_11_3_2_Proof.entry02_all q hq

end RNotes.PartI.Chapter11.Entry_11_3_2


