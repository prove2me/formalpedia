-- Prove2me | Definitions.hex_e9.hex_8b.Def_RNotes_PartI_Chapter11_Entry_11_3_5
-- name    : RNotes_PartI_Chapter11_Entry_11_3_5
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:27:07.243994+00:00
-- url     : https://prove2.me/theorems/e98b999c-129d-5b05-b92f-c3aa8c769eb5
-- title:
--   Lost Notebook formalization support module PartI.Chapter11.Entry_11_3_5
-- statement:
--   Support module `RNotes.PartI.Chapter11.Entry_11_3_5` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter11.Entry_11_3_5 of the rnote repository at 10f18208.

import Definitions.hex_7c.hex_13.Def_RNotes_PartI_Chapter11_Statements
import Definitions.hex_78.hex_b1.Def_RNotes_PartI_Chapter11_Entry_11_3_5_Proof

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 11.3.5

Andrews--Berndt, printed p. 255, one-based PDF p. 259 (lost notebook pp. 6, 12).
`J₆(q) := (-q;q^3)_∞ (-q^2;q^3)_∞ (q^3;q^3)_∞` is (11.3.3), printed p. 253 /
PDF p. 257 (Lean: `J6`); `φ(q) = ∑_{n∈ℤ} q^{n^2}` (Lean: `phi`).

Transcription, `|q| < 1`:

  (11.3.10)  `∑_{n≥0} (-q;q^2)_n q^n / (q;q)_{2n} = J₆(-q) / φ(-q)`.

Lean proposition: `Entry_11_3.entry05` of `Statements`.

Numerical check (mpmath, 40 digits, q = 0.31+0.22i, -0.45+0.1i, 0.5-0.3i,
300 terms): residual `< 3e-40`.  Verdict: TRUE.  (Book proof: Heine plus
Slater (25); proof left open.)
-/

namespace RNotes.PartI.Chapter11.Entry_11_3_5

open RNotes.PartI.Chapter11.Entry_11_3

/-- (11.3.10). -/
theorem entry_11_3_5 (q : ℂ) : entry05 q := by
  exact Entry_11_3_5_Proof.prove_entry05 q

end RNotes.PartI.Chapter11.Entry_11_3_5


