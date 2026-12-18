-- Prove2me | Definitions.hex_37.hex_40.Def_IdentifyControl_SetCoverY
-- name    : IdentifyControl_SetCoverY
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T08:35:54.486574+00:00
-- url     : https://prove2.me/theorems/37409159-942c-5eb0-a74a-1613aee7f4fc
-- title:
--   The set $Y$: Theorem 6.2's construction with $\ell = \lceil\log_2 n\rceil^2 + 1$ copies
-- statement:
--   A variant $Y$ of the set $X$ in the proof of Theorem 6.2, with only polylogarithmically many copies.
--
--   Let a Set Cover instance have ground set $U = \{0, \dots, n-1\}$ and sets $T_0, \dots, T_{r-1}$. Put $k = \lceil \log_2 n \rceil$ and
--
--   $$
--   \ell = k^2 + 1
--   $$
--
--   (the source uses $\ell = 2^k$). The arcs are $e_{T,i}$ for $T$ a set and $i < \ell$, and $e'_j$ for $j < k$. The vectors are:
--
--   1. $x^{u,i}$ for $u \in U$ and $i < \ell$, exactly as in the source: $1$ on $e_{T,i}$ when $u \in T$, $0$ on the other $e_{T,i'}$, and the binary code of $u$ on $e'_0, \dots, e'_{k-1}$;
--   2. $\bar x^h$ for the *codes* $h \in \{0, \dots, n-1\} \cup \{2^j : j < k\}$ only (the source uses all $h < 2^k$): $0$ on every $e_{T,i}$ and the binary code of $h$ on the $e'_j$.
--
--   Then
--
--   $$
--   Y = \{x^{u,i}\} \cup \{\bar x^h : h \text{ a code}\} .
--   $$
--
--   The pairs $\bar x^0, \bar x^{2^j}$ still force every $e'_j$ into an identifying set, so Claim 6.3 holds for $Y$. Because $\ell$ is only polylogarithmic in $n$, $\ln|Y| = (1 + o(1)) \ln n$, which improves the hardness constant of Theorem 6.2.
--
--   The definition also gives the explicitly listed instance `gadgetY I` (arcs ordered $e_{T_0,0}, \dots, e_{T_{r-1},\ell-1}, e'_0, \dots, e'_{k-1}$; vectors $x^{u,i}$ with $u$ major, then $\bar x^h$ in the order of the codes).
--
--   **Formalization Note** `kk` is $k$ from `IdentifyControl_SetCoverX`; Set Cover instances are the published `SetCoverThreshold.SetCover.SCInstance`.
-- source:
--   Variant of Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, proof of Theorem 6.2, p. 18 (PDF 19): the set X with l := k^2 + 1 copies instead of 2^k and x-bar^h only for the codes h < n and h = 2^j

import Mathlib
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_be.hex_b9.Def_IdentifyControl_SetCoverX
import Definitions.hex_ab.hex_49.Def_SetCoverThreshold_SetCover_Instance

set_option autoImplicit false

/-! # A variant of the set `X` of Theorem 6.2 with polylogarithmically many copies

A variant of the construction in the proof of Theorem 6.2 (Klimm and Matuschke,
arXiv:2602.16311v1, p. 18 (PDF 19)). For a Set Cover instance with ground set
`U = {0, …, n − 1}` and sets `T_0, …, T_{r−1}`, let `k = ⌈log₂ n⌉` and `ℓ = k² + 1` (instead of
`ℓ = 2^k`). The arcs are `e_{T,i}` (`i < ℓ`) and `e'_j` (`j < k`). The vectors are `x^{u,i}`
(`u < n`, `i < ℓ`) as in the source, and `x̄^h` only for the codes `h < n` and `h = 2^j`
(`j < k`) instead of all `h < 2^k`. -/

namespace IdentifyControl.SCY

open IdentifyControl.SCX SetCoverThreshold.SetCover

/-- the number of copies `ℓ = k² + 1`, `k = ⌈log₂ n⌉` -/
def lY (n : ℕ) : ℕ := kk n ^ 2 + 1

/-- the arcs: `e_{T,i}` is `Sum.inl (T, i)` and `e'_j` is `Sum.inr j` -/
abbrev ArcY (n r : ℕ) : Type := (Fin r × Fin (lY n)) ⊕ Fin (kk n)

/-- the codes `h` for which `x̄^h` is included: `0, …, n − 1` and the powers `2^j`, `j < k` -/
def codes (n : ℕ) : List ℕ := List.range n ++ (List.range (kk n)).map (fun j => 2 ^ j)

/-- `x^{u,i}`: the indicator of `u ∈ T` on `e_{T,i}`, zero on `e_{T,i'}` for `i' ≠ i`, and the
binary code of `u` on `e'_0, …, e'_{k−1}` -/
def yui {n r : ℕ} (fam : Fin r → Finset (Fin n)) (u : Fin n) (i : Fin (lY n)) : ArcY n r → ℝ
  | Sum.inl (T, i') => if i' = i ∧ u ∈ fam T then 1 else 0
  | Sum.inr j => if u.val.testBit j.val then 1 else 0

/-- `x̄^h`: zero on every `e_{T,i}`, the binary code of `h` on `e'_0, …, e'_{k−1}` -/
def ybar (n r h : ℕ) : ArcY n r → ℝ
  | Sum.inl _ => 0
  | Sum.inr j => if h.testBit j.val then 1 else 0

/-- `Y = {x^{u,i} : u < n, i < ℓ} ∪ {x̄^h : h a code}` -/
def Ysc {n r : ℕ} (fam : Fin r → Finset (Fin n)) : Set (ArcY n r → ℝ) :=
  {x | (∃ (u : Fin n) (i : Fin (lY n)), x = yui fam u i) ∨ ∃ h ∈ codes n, x = ybar n r h}

/-- The bit string of `x^{u,i}` for an instance, arcs ordered `e_{T_0,0}, …, e_{T_{r−1},ℓ−1},
e'_0, …, e'_{k−1}`. -/
def yrowList (I : SCInstance) (u : Fin I.n) (i : ℕ) : List Bool :=
  I.sets.flatMap (fun T => (List.range (lY I.n)).map (fun i' => decide (i' = i ∧ u ∈ T))) ++
    (List.range (kk I.n)).map (fun j => u.val.testBit j)

/-- The bit string of `x̄^h`. -/
def ybrowList (I : SCInstance) (h : ℕ) : List Bool :=
  List.replicate (I.sets.length * lY I.n) false ++ (List.range (kk I.n)).map (fun j => h.testBit j)

/-- The explicit instance listing `Y`: `m = r ℓ + k` arcs, the vectors `x^{u,i}` (`u` major),
then `x̄^h` for the codes `h` in the order of `codes n`. -/
def gadgetY (I : SCInstance) : ExplicitInst where
  m := I.sets.length * lY I.n + kk I.n
  X := (List.finRange I.n).flatMap (fun u => (List.range (lY I.n)).map
          (fun i (p : Fin (I.sets.length * lY I.n + kk I.n)) => (yrowList I u i).getD p.val false)) ++
       (codes I.n).map
          (fun h (p : Fin (I.sets.length * lY I.n + kk I.n)) => (ybrowList I h).getD p.val false)

end IdentifyControl.SCY


