-- Prove2me | Definitions.hex_eb.hex_fd.Def_DenserPlanarSC_MANormalForm
-- name    : DenserPlanarSC_MANormalForm
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:14:22.885766+00:00
-- url     : https://prove2.me/theorems/ebfd230a-cda6-5372-ab4d-c0297530cc63
-- title:
--   Matsumoto–Amano normal form and the alphabets $G_i$, $V_1$, $V_0$ (eqs. (5.7)-(5.8))
-- statement:
--   Matrices act right to left. The single-qubit Clifford group $\mathcal C_\infty$ is the set of all finite products of $H$ and $S$; it contains $e^{i\pi/4}I=(SH)^3$, so it is the 192-element Clifford group with all phases.
--
--   An **MA normal form** with $k$ $T$ gates is $W_kTW_{k-1}T\cdots TW_1TW_0$ with $W_k\in\{I,H,SH\}$, $W_i\in\{H,SH\}$ for $0<i<k$ and $W_0\in\mathcal C_\infty$ (eq. (5.7)); for $k=0$ it is the Clifford $W_0$.
--
--   The target alphabets of Proposition 5 are: $G_i\in\{T,TS\}$ for odd $i$ and $G_i\in\{HTH,HTSH\}$ for even $i$; $V_1\in\{I,H,SH\}$ when $k$ is odd and $V_1\in\{H,I,S\}$ when $k$ is even; $V_0=H^bS^cX^dZ^e$ with $b,c,d,e\in\{0,1\}$. The value of the data $(V_1,G_k,\dots,G_1,V_0)$ is the product $V_1G_kG_{k-1}\cdots G_1V_0$ (eq. (5.8)).
--
--   **Formalization Note** Letters are coded by indices: $W_k$ by its position in $[I,H,SH]$, $W_i$ ($0<i<k$) by a bit ($H$ or $SH$), $G_i$ by a bit (first or second option), $V_1$ by its position in the printed list for the parity of $k$, $V_0$ by $(b,c,d,e)$. The published MA definitions of `QAlgorithms.Papers.Independent.Gap48.P10` encode the normal form differently (as words for the uniqueness theorem) and do not define the alphabets $G_i,V_1,V_0$.
-- source:
--   Low, Huggins, Berry, Khattar, White, Rubin, Babbush, A Denser Planar Surface Code, arXiv:2605.30455v1, Section V C 1, eqs. (5.7)-(5.8), p. 41

import Mathlib
import Definitions.hex_a2.hex_83.Def_DenserPlanarSC_QubitGates

set_option autoImplicit false

noncomputable section

open Matrix

namespace DenserPlanarSC

/-!
# Matsumoto–Amano normal form and the alphabets `G_i`, `V_1`, `V_0` (Proposition 5)

arXiv:2605.30455v1, Section V C 1, eqs. (5.7)-(5.8), p. 41.

Matrices act right to left: in `W_k T W_{k-1} T ⋯ T W_1 T W_0`, `W_0` acts first.

* The single-qubit Clifford group `C_∞` is the set of finite products of `H` and `S`
  (it contains `ω = e^{iπ/4}` as `(SH)^3 = ω I`, so all 192 Cliffords with their phases).
* An MA normal form with `k ≥ 1` `T` gates is `W_k T W_{k-1} T ⋯ T W_1 T W_0` with
  `W_k ∈ {I, H, SH}`, `W_i ∈ {H, SH}` for `0 < i < k` and `W_0 ∈ C_∞`; with `k = 0` it is a
  single Clifford `W_0`. The letters are coded: `topLetter : Fin 3` indexes `[I, H, SH]`,
  `midLetter i : Bool` picks `H` (`false`) or `SH` (`true`), `W0` is the Clifford matrix.
* The target alphabets: `G_i ∈ {T, TS}` for odd `i` and `G_i ∈ {HTH, HTSH}` for even `i`
  (`false` = first option); `V_1 ∈ [I, H, SH]` for odd `k` and `V_1 ∈ [H, I, S]` for even `k`
  (indexed by `Fin 3` in the printed order); `V_0 = H^b S^c X^d Z^e` with `b, c, d, e ∈ {0, 1}`.
-/

/-- The single-qubit Clifford group `C_∞`: all finite products of `H` and `S`. -/
def cliffordGroup : Submonoid (Matrix Bool Bool ℂ) :=
  Submonoid.closure {gateH, gateS}

/-- The letter `W_k ∈ {I, H, SH}`, indexed in this order. -/
def topLetterMat : Fin 3 → Matrix Bool Bool ℂ :=
  ![gateI, gateH, gateS * gateH]

/-- The letter `W_i ∈ {H, SH}` (`0 < i < k`): `false ↦ H`, `true ↦ SH`. -/
def midLetterMat (w : Bool) : Matrix Bool Bool ℂ :=
  if w then gateS * gateH else gateH

/-- Data of an MA normal form with `k` `T` gates. -/
structure MAForm where
  /-- the number of `T` gates -/
  k : ℕ
  /-- `W_k ∈ {I, H, SH}` (used only when `k ≥ 1`) -/
  topLetter : Fin 3
  /-- `W_i ∈ {H, SH}` for `0 < i < k` -/
  midLetter : ℕ → Bool
  /-- `W_0` -/
  W0 : Matrix Bool Bool ℂ
  W0_mem : W0 ∈ cliffordGroup

/-- The letter `W_i` of an MA form (`W_0`, the middle letters, and `W_k`). -/
def MAForm.letter (F : MAForm) (i : ℕ) : Matrix Bool Bool ℂ :=
  if i = 0 then F.W0 else if i = F.k then topLetterMat F.topLetter else midLetterMat (F.midLetter i)

/-- The partial products `W_i T W_{i-1} T ⋯ T W_0`. -/
def MAForm.partialValue (F : MAForm) : ℕ → Matrix Bool Bool ℂ
  | 0 => F.letter 0
  | i + 1 => F.letter (i + 1) * gateT * F.partialValue i

/-- The value `W_k T W_{k-1} T ⋯ T W_1 T W_0` of an MA normal form (eq. (5.7)). -/
def MAForm.value (F : MAForm) : Matrix Bool Bool ℂ :=
  F.partialValue F.k

/-- `G_i`: `{T, TS}` for odd `i`, `{HTH, HTSH}` for even `i` (`false` = the first option). -/
def gLetterMat (i : ℕ) (g : Bool) : Matrix Bool Bool ℂ :=
  if i % 2 = 1 then (if g then gateT * gateS else gateT)
  else (if g then gateH * gateT * gateS * gateH else gateH * gateT * gateH)

/-- `V_1`: `[I, H, SH]` for odd `k`, `[H, I, S]` for even `k`. -/
def v1Mat (k : ℕ) (v : Fin 3) : Matrix Bool Bool ℂ :=
  if k % 2 = 1 then ![gateI, gateH, gateS * gateH] v else ![gateH, gateI, gateS] v

/-- `V_0 = H^b S^c X^d Z^e`. -/
def v0Mat (b c d e : Bool) : Matrix Bool Bool ℂ :=
  (if b then gateH else 1) * (if c then gateS else 1) * (if d then gateX else 1) *
    (if e then gateZ else 1)

/-- The value `V_1 G_k G_{k-1} ⋯ G_1 V_0` of eq. (5.8), for letters `v1`, `g i` (`1 ≤ i ≤ k`) and
`V_0 = v0Mat v0.1 v0.2.1 v0.2.2.1 v0.2.2.2`. -/
def gFormValue (k : ℕ) (v1 : Fin 3) (g : ℕ → Bool) (v0 : Bool × Bool × Bool × Bool) :
    Matrix Bool Bool ℂ :=
  v1Mat k v1 * ((List.range k).reverse.map fun i => gLetterMat (i + 1) (g (i + 1))).prod *
    v0Mat v0.1 v0.2.1 v0.2.2.1 v0.2.2.2

end DenserPlanarSC


