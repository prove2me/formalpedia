-- Prove2me | Definitions.hex_5a.hex_98.Def_FaginSpectra_BIN
-- name    : FaginSpectra_BIN
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:09.838007+00:00
-- url     : https://prove2.me/theorems/5a9840fc-f975-5578-998a-8637bb7ad221
-- title:
--   BIN: spectra definable with one graph predicate symbol
-- statement:
--   BIN is the set of all spectra of first-order sentences whose only symbol is one graph predicate symbol (a binary predicate symbol interpreted, in every structure, by an irreflexive symmetric relation).
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, BIN (Section 4, PDF 18), p. 59 (PDF 18)

import Definitions.hex_85.hex_88.Def_FaginSpectra_Logic

set_option autoImplicit false

/-!
# BIN (Fagin 1974, p. 59, PDF 18)

`BIN` is the set of all spectra definable using only one graph predicate symbol: spectra
`spectrumOf graphType σ` of first-order sentences `σ` whose only (non-logical) symbol is one
binary predicate symbol interpreted, in every structure, by a graph (irreflexive and symmetric).
-/

namespace FaginSpectra

open FirstOrder FirstOrder.Language

/-- BIN (p. 59): the set of spectra definable using only one graph predicate symbol. -/
def BIN : Set (Set ℕ+) :=
  {X | ∃ σ : graphType.L.Sentence, X = spectrumOf graphType σ}

end FaginSpectra


