-- Prove2me | Definitions.hex_32.hex_8c.Def_Prove2MeCyrusianKaplanOrdinarization
-- name    : Prove2MeCyrusianKaplanOrdinarization
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:19:08.191549+00:00
-- url     : https://prove2.me/theorems/328cda94-abfe-5189-b497-d49f7cc7a1d3
-- title:
--   Exact fixed-ordinarization quasipolynomial and eventual increase — definitions
-- statement:
--   Count the cofinite additive submonoids of the natural numbers by their exact complement cardinality and their number of positive elements at most the genus. Proposition 1.4 identifies the second count with the number of ordinarization steps.
-- source:
--   Cyrusian and Kaplan, Ordinarization numbers of numerical semigroups, Proposition 1.4, Theorem 3.4 and Remark 3.7, https://arxiv.org/html/2506.10222

import Mathlib

namespace Prove2MeCyrusianKaplanOrdinarization

def Semigroups (g r : ℕ) : Set (AddSubmonoid ℕ) :=
  {S | (S : Set ℕ)ᶜ.Finite ∧ (S : Set ℕ)ᶜ.ncard = g ∧
    ((S : Set ℕ) ∩ Set.Icc 1 g).ncard = r}

noncomputable def count (g r : ℕ) : ℕ :=
  (Semigroups g r).ncard

end Prove2MeCyrusianKaplanOrdinarization


