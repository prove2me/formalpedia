-- Prove2me | Definitions.hex_e1.hex_c6.Def_CentralStrQ_Supp_SeqToStr
-- name    : CentralStrQ_Supp_SeqToStr
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T14:04:55.250042+00:00
-- url     : https://prove2.me/theorems/e1c6477d-a40a-55e9-a216-1b1f93c0cb22
-- title:
--   Sequence-to-string mapping $\mathrm{seq\text{-}to\text{-}str}_\sigma(W)$ (Definition 4.25)
-- statement:
--   Let $\sigma\in\mathbb Z_{\ge2}$ and let $W[1\,.\,.\,m]$ be a sequence of strings over the alphabet $[0\,.\,.\,\sigma)$. For every $t\in[0\,.\,.\,m)$ let
--
--   $$s(t)=\mathrm{increase}_\sigma(\mathrm{map}_{m,\sigma}(t)),$$
--
--   i.e. the $\lceil\log_\sigma m\rceil$-digit base-$\sigma$ representation of $t$ (Definition 4.10) with $\sigma$ added to every digit (Definition 4.8), so that $s(t)\in[\sigma\,.\,.\,2\sigma)^{\lceil\log_\sigma m\rceil}$. With the separator $c=\sigma$, the **sequence-to-string mapping** is
--
--   $$\mathrm{seq\text{-}to\text{-}str}_\sigma(W)=\bigodot_{i=1}^{m}\Bigl(\overline{W[i]}\cdot c\cdot s(i-1)\Bigr)\in[0\,.\,.\,2\sigma)^*,$$
--
--   where $\overline{W[i]}$ denotes the reversal of $W[i]$ and $\bigodot$ is concatenation.
--
--   In the paper the mapping is applied to sequences of $m\ge\sigma$ strings of a common length $\ell\ge1$; then every block has length $\ell+\lceil\log_\sigma m\rceil+1$, and occurrences of $\overline X\cdot c$ in the text correspond exactly to the strings of $W$ having $X$ as a prefix, sorted by their indices (Lemma 4.26). This is the text construction behind the reductions from prefix queries on sequences to BWT, LF and related text queries.
--
--   **Formalization Note** A sequence of strings is a `List (List ℕ)` with $m$ its length; `mapSym m σ` and `increase σ` are the published Definitions 4.10 and 4.8. The function is defined for every sequence; the hypotheses of Definition 4.25 ($m\ge\sigma$, common length $\ell\ge1$, symbols below $\sigma$) are imposed by the theorems that use it.
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Definition 4.25, p.29 (PDF p.30)

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_28.hex_ac.Def_CentralStrQ_Supplement_TextArrays

set_option autoImplicit false

namespace CentralStrQ.Supplement

open CentralStrQ

/-!
# The sequence-to-string mapping (Definition 4.25)

Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*,
STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Definition 4.25, p.29 (PDF p.30):
"Let σ ∈ ℤ≥2, and let W[1..m] be a sequence of m ≥ σ strings of length ℓ ≥ 1 over alphabet
[0..σ). For every t ∈ [0..m), let s(t) = increase_σ(map_{m,σ}(t)) (Definitions 4.8 and 4.10), and
denote c = σ. The sequence-to-string mapping is defined as
seq-to-str_σ(W) := ⨀_{i=1}^{m} ( rev(W[i]) · c · s(i−1) ) ∈ [0..2σ)*."
(`rev(W[i])` is the reversal of `W[i]`, printed with an overline.)

**Formalization Note.** A sequence of strings is a `List (List ℕ)` with 1-based indices (`W[i]` is
entry `i − 1`), and `m = |W|`. `map_{m,σ}` is the published `mapSym m σ` (Definition 4.10: the
`⌈log_σ m⌉`-digit base-`σ` representation) and `increase_σ` is the published `increase σ`
(Definition 4.8). The function is defined for every sequence; the hypotheses of Definition 4.25
(`m ≥ σ`, common length `ℓ ≥ 1`, symbols in `[0..σ)`) are imposed by the statements that use it.
-/

/-- `seq-to-str_σ(W) = ⨀_{i=1}^{m} rev(W[i]) · σ · increase_σ(map_{m,σ}(i − 1))`
(Definition 4.25), with `m = |W|`. -/
def seqToStr (σ : ℕ) (W : List (List ℕ)) : List ℕ :=
  (List.range W.length).flatMap fun i =>
    (W.getD i []).reverse ++ [σ] ++ increase σ (mapSym W.length σ i)

end CentralStrQ.Supplement


