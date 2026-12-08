-- Prove2me | Definitions.hex_23.hex_ef.Def_AHU_Arith_HGCDCorrected
-- name    : AHU_Arith_HGCDCorrected
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:55:17.846489+00:00
-- url     : https://prove2.me/theorems/23eff7f8-0ddb-56c0-b112-aed55886b09e
-- title:
--   The half-GCD procedure HGCD of Fig. 8.7, corrected (early return after line 5; lines 7–8 split at x^{2m−DEG(e)})
-- statement:
--   The procedure HGCD$(a_0,a_1)$ of Fig. 8.7 on polynomials over a field, with two corrections. (1) if $\mathrm{DEG}(a_1)\le\mathrm{DEG}(a_0)/2$ return $I$; otherwise (2–3) write $a_i=b_ix^m+c_i$ with $m=\lfloor\mathrm{DEG}(a_0)/2\rfloor$, $\mathrm{DEG}(c_i)<m$; (4) $R=\mathrm{HGCD}(b_0,b_1)$; (5) $[d;e]=R[a_0;a_1]$; **(5a, inserted) if $\mathrm{DEG}(e)\le\mathrm{DEG}(a_0)/2$ return $R$**; (6) $f=d\bmod e$; **(7–8, corrected) write $e=g_0x^{k'}+h_0$, $f=g_1x^{k'}+h_1$ with $k'=2m-\mathrm{DEG}(e)$** (the book splits at $x^{\lfloor m/2\rfloor}$); (9) $S=\mathrm{HGCD}(g_0,g_1)$; (10) $q=\lfloor d/e\rfloor$; (11) return $S\begin{bmatrix}0&1\\1&-q\end{bmatrix}R$.
--
--   **Formalization Note** The procedure is the inductive relation `HGCDCorrected a₀ a₁ M` ("the call terminates and returns $M$"), one constructor per `return`; the branch conditions are complementary, so the relation is functional. $\mathrm{DEG}(p)\le\mathrm{DEG}(a_0)/2$ is written $\mathrm{DEG}(p)+\mathrm{DEG}(p)\le\mathrm{DEG}(a_0)$ with $\mathrm{DEG}(0)=-\infty$; $b=a$ div $x^m$ is `a /ₘ X ^ m`. The corrections are needed because Theorem 8.17 fails for the printed procedure (e.g. $a_0=x^8$, $a_1=x^7+1$ over $\mathbb Q$; the printed line 6 also divides by $e=0$ for $a_0=x^7$, $a_1=x^6$). They are the repair of the half-GCD algorithm in later literature (Thull & Yap 1990), transcribed to the book's conventions.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Procedure HGCD, Fig. 8.7, p. 304 (corrected)

import Mathlib
import Definitions.hex_b2.hex_4c.Def_AHU_Arith_Rmat

/-!
The procedure HGCD (half GCD) of Fig. 8.7 — Aho, Hopcroft & Ullman, *The Design and Analysis of
Computer Algorithms* (1974), §8.9, p. 304 — **with two corrections** (see below).

Fig. 8.7 as printed:
```
     procedure HGCD(a₀, a₁):
1.   if DEG(a₁) ≤ DEG(a₀)/2 then return [1 0; 0 1]
     else begin
2.     let a₀ = b₀x^m + c₀, where m = ⌊DEG(a₀)/2⌋ and DEG(c₀) < m;
3.     let a₁ = b₁x^m + c₁, where DEG(c₁) < m;
4.     R ← HGCD(b₀, b₁);
5.     [d; e] ← R [a₀; a₁];
6.     f ← d modulo e;
7.     let e = g₀x^{⌊m/2⌋} + h₀, where DEG(h₀) < ⌊m/2⌋;
8.     let f = g₁x^{⌊m/2⌋} + h₁, where DEG(h₁) < ⌊m/2⌋;
9.     S ← HGCD(g₀, g₁);
10.    q ← ⌊d/e⌋;
11.    return S * [0 1; 1 −q] * R
     end
```
Corrections (Theorem 8.17 is false for the printed procedure, e.g. for `a₀ = x⁸`,
`a₁ = x⁷ + 1` over `ℚ`; see the mission's DISPROOF.md):
* **5a (inserted after line 5)**: `if DEG(e) ≤ DEG(a₀)/2 then return R`.  This also covers
  `e = 0`, where lines 6 and 10 (division by `e`) are undefined in the book;
* **lines 7–8**: `e` and `f` are split at `x^{k'}` with `k' = 2m − DEG(e)` instead of
  `x^{⌊m/2⌋}`.
These are the repairs of Thull & Yap (1990), *A unified approach to HGCD algorithms for
polynomials and integers*, transcribed to the book's conventions.

Encoding: the procedure is the inductive relation `HGCDCorrected a₀ a₁ M` ("HGCD(a₀, a₁)
terminates and returns `M`"), with one constructor per exit (`return` at line 1, at 5a and at
line 11).  The three branch conditions are mutually exclusive, so the relation is functional.
`DEG = Polynomial.degree` with `DEG(0) = −∞`; `DEG(p) ≤ DEG(a₀)/2` is written
`DEG(p) + DEG(p) ≤ DEG(a₀)`.  `b = a /ₘ x^m` is the unique `b` with `a = b x^m + c`,
`DEG(c) < m`; `d % e` and `d / e` are the remainder and quotient of polynomial division.
-/

namespace AHU.Arith

open Polynomial Matrix

/-- `HGCDCorrected a₀ a₁ M`: the half-GCD procedure of Fig. 8.7 (p. 304), with the corrections
5a and lines 7–8 stated in the module documentation, terminates on input `(a₀, a₁)` and returns
the matrix `M`. -/
inductive HGCDCorrected {K : Type*} [Field K] :
    K[X] → K[X] → Matrix (Fin 2) (Fin 2) K[X] → Prop
  /-- line 1: if `DEG(a₁) ≤ DEG(a₀)/2` then return `I`. -/
  | line1 {a₀ a₁ : K[X]} (h₁ : a₁.degree + a₁.degree ≤ a₀.degree) :
      HGCDCorrected a₀ a₁ 1
  /-- lines 2–5 and the inserted line 5a: `m = ⌊DEG(a₀)/2⌋`, `R = HGCD(b₀, b₁)` with
  `b_i = a_i div x^m`, `[d; e] = R [a₀; a₁]`, and if `DEG(e) ≤ DEG(a₀)/2` then return `R`. -/
  | line5a {a₀ a₁ d e : K[X]} {R : Matrix (Fin 2) (Fin 2) K[X]}
      (h₁ : ¬ a₁.degree + a₁.degree ≤ a₀.degree)
      (hR : HGCDCorrected (a₀ /ₘ X ^ (a₀.natDegree / 2)) (a₁ /ₘ X ^ (a₀.natDegree / 2)) R)
      (hde : R *ᵥ ![a₀, a₁] = ![d, e])
      (he : e.degree + e.degree ≤ a₀.degree) :
      HGCDCorrected a₀ a₁ R
  /-- lines 2–11 with corrected lines 7–8: `f = d mod e`, `g₀ = e div x^{k'}`,
  `g₁ = f div x^{k'}` with `k' = 2m − DEG(e)`, `S = HGCD(g₀, g₁)`, `q = ⌊d/e⌋`, and return
  `S * [0 1; 1 −q] * R`. -/
  | line11 {a₀ a₁ d e : K[X]} {R S : Matrix (Fin 2) (Fin 2) K[X]}
      (h₁ : ¬ a₁.degree + a₁.degree ≤ a₀.degree)
      (hR : HGCDCorrected (a₀ /ₘ X ^ (a₀.natDegree / 2)) (a₁ /ₘ X ^ (a₀.natDegree / 2)) R)
      (hde : R *ᵥ ![a₀, a₁] = ![d, e])
      (he : ¬ e.degree + e.degree ≤ a₀.degree)
      (hS : HGCDCorrected (e /ₘ X ^ (2 * (a₀.natDegree / 2) - e.natDegree))
        ((d % e) /ₘ X ^ (2 * (a₀.natDegree / 2) - e.natDegree)) S) :
      HGCDCorrected a₀ a₁ (S * elemMat (d / e) * R)

end AHU.Arith


