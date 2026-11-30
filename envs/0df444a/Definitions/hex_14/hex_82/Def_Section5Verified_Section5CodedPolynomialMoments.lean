-- Prove2me | Definitions.hex_14.hex_82.Def_Section5Verified_Section5CodedPolynomialMoments
-- name    : Section5Verified_Section5CodedPolynomialMoments
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-11-26T12:17:31.814191+00:00
-- url     : https://prove2.me/theorems/14823458-8084-42e8-b06c-d3ee135f7c0b
-- title:
--   Section5CodedPolynomialMoments — verified interface
-- statement:
--   Finite register types, encodings, and structural interfaces used by the Section 5 supporting constructions. The included identities are required to make these definitions importable with their verified semantics.
-- source:
--   Supporting formalization for https://arxiv.org/html/2609.40331v3, Section 5; original source Solutions.Section5CodedPolynomialMoments; mechanically extracted with exact Lean declaration spans.

import Mathlib
section
set_option autoImplicit false

namespace Section5PowerCode

variable {F ι : Type*} [Field F] [Fintype F] [CharP F 2]
  [Fintype ι] [DecidableEq ι]





noncomputable def amplitudePolynomial (w : ι → ℝ) : MvPolynomial ι ℝ :=
  ∑ i, MvPolynomial.C (w i)*MvPolynomial.X i







end Section5PowerCode

end


