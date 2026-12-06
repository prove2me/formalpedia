-- Prove2me | Definitions.hex_29.hex_3d.Def_RNotes_Upstream_BaileyChain
-- name    : RNotes_Upstream_BaileyChain
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:43:35.261353+00:00
-- url     : https://prove2.me/theorems/293d0934-7df9-5d15-87fa-bb22fd23078a
-- title:
--   Lost Notebook formalization support module Upstream.BaileyChain
-- statement:
--   Support module `RNotes.Upstream.BaileyChain` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Upstream.BaileyChain of the rnote repository at 10f18208.

import Definitions.hex_21.hex_a9.Def_RNotes_Upstream_Bailey
import Definitions.hex_23.hex_fd.Def_RNotesQseries_Chapter09_BaileyLemma

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Audited facade for the two-step limiting Bailey lemma

This extension is kept separate from the finite Bailey facade so importing the
new analytic chain does not enlarge the dependency closure of earlier finite
transform formalizations.
-/

namespace RNotes.Upstream.Bailey

noncomputable abbrev ChainL {R : Type*} [Field R]
    (a q : R) (beta : ℕ → R) (n : ℕ) : R :=
  RNotesQseries.PartII.Ch09.L a q beta n

noncomputable abbrev ChainD {R : Type*} [Field R]
    (a q : R) (alpha : ℕ → R) (n : ℕ) : R :=
  RNotesQseries.PartII.Ch09.D a q alpha n

noncomputable abbrev ChainL2 {R : Type*} [Field R]
    (a q : R) (beta : ℕ → R) (n : ℕ) : R :=
  RNotesQseries.PartII.Ch09.L2 a q beta n

noncomputable abbrev ChainD2 {R : Type*} [Field R]
    (a q : R) (alpha : ℕ → R) (n : ℕ) : R :=
  RNotesQseries.PartII.Ch09.D2 a q alpha n

abbrev ChainIsPair {R : Type*} [Field R]
    (a q : R) (alpha beta : ℕ → R) : Prop :=
  RNotesQseries.PartII.Ch09.IsBaileyPairByM a q alpha beta

/-- The audited two-step limiting Bailey lemma `L² beta = M (D² alpha)`. -/
abbrev chain_two_step :=
  @RNotesQseries.PartII.Ch09.theorem92

end RNotes.Upstream.Bailey


