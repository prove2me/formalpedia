-- Prove2me | Definitions.hex_f0.hex_e3.Def_CityGadget
-- name    : CityGadget
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T22:29:40.121861+00:00
-- url     : https://prove2.me/theorems/f0e33ec8-fc9a-5d2d-923c-247c59923212
-- title:
--   Gadget matrix, bit decomposition, gadget decoder, G-trapdoors and statistical distance
-- statement:
--   The definitions shared by every statement of the mission, for the modulus $q=2^k$.
--
--   - `Zq k` is $\mathbb{Z}_q=\mathbb{Z}/2^k\mathbb{Z}$; `gvec k` is the gadget vector $g=(1,2,\dots,2^{k-1})$ and `G n k` the gadget matrix $G=I_n\otimes g^t\in\mathbb{Z}_q^{n\times nk}$, columns indexed by pairs $(i,j)$.
--   - `bitDecomp` is bit decomposition $G^{-1}:\mathbb{Z}_q^n\to\{0,1\}^{nk}$ (as an integer vector); `castVec`, `castMat` reduce integer vectors and matrices modulo $q$.
--   - `gDecode` is the bit-by-bit decoder for $G$: in each block, having found $a=s_i\bmod 2^t$ (`decPartial`), bit $t$ is $1$ iff $b_{(i,k-1-t)}-2^{k-1-t}a$ has representative in $[q/4,3q/4)$ (`isHigh`).
--   - `trapA Abar R H` is $A=[\,\bar A\mid HG-\bar AR\,]$ for an integer matrix $R$ and a tag $H$; `trapT R` is $T=\begin{bmatrix}R\\ I\end{bmatrix}$.
--   - `trapInvert` is $b\mapsto\mathrm{gDecode}(b^tT)^t H_{inv}$; `trapPreimage` is $u\mapsto T\cdot G^{-1}(H_{inv}u)$; `trapKer` is $T\cdot(2e_{(i,j)}-e_{(i,j+1)})$.
--   - `pmfOf f x` is $\Pr_\omega[f(\omega)=x]$ for uniform $\omega$ in a finite type, and `SD f g` $=\tfrac12\sum_x|\Pr[f=x]-\Pr[g=x]|$ is the statistical distance of two such output distributions.
--   - `bitMat` turns a Boolean matrix into a $\{0,1\}$ integer matrix; `lhlBound n k mbar` $=\tfrac12\sqrt{(2^k)^n/2^{\bar m}}$.
--
--   These are the objects of the gadget-trapdoor framework restricted to a power-of-two modulus. The preimage map is deterministic and leaks $R$; Gaussian sampling is not modelled.
--
--   **Formalization Note.** Trapdoors are integer matrices so that norms are integer absolute values; sizes in $\mathbb{Z}_q$ use `ZMod.valMinAbs`; probabilities are real-valued uniform averages.
-- source:
--   D. Micciancio, C. Peikert, Trapdoors for Lattices: Simpler, Tighter, Faster, Smaller, EUROCRYPT 2012, https://eprint.iacr.org/2011/501 (cf. §4–5; cited by content, internal item numbers not checked)

import Mathlib

/-!
# Gadget trapdoors for lattices (Micciancio–Peikert, EUROCRYPT 2012)

Self-contained definitions for the power-of-two gadget `g = (1, 2, …, 2^(k-1))` over
`ℤ_q`, `q = 2^k`, the gadget matrix `G = I_n ⊗ gᵗ`, bit decomposition `G⁻¹`, the bit-by-bit
LWE decoder for `G`, `G`-trapdoors `A = [Ā | H·G − Ā·R]`, and the statistical distance used
to state that such an `A` is close to uniform.

Conventions.
* The modulus is `q = 2^k`; `Zq k = ZMod (2^k)`.
* Columns of `G` are indexed by `Fin n × Fin k`; `G i (i', j) = 2^j` if `i = i'`, else `0`.
* Trapdoors `R` are *integer* matrices (so that norms are unambiguous); they act on
  `ℤ_q`-vectors through the entrywise cast `ℤ → ℤ_q`.
* Sizes of elements of `ℤ_q` are measured by `ZMod.valMinAbs` (representative in `(-q/2, q/2]`).
* Probabilities are finite uniform averages, real valued.
-/

namespace CityGadget

open Matrix

/-- The ring `ℤ_q` for `q = 2^k`. -/
abbrev Zq (k : ℕ) : Type := ZMod (2 ^ k)

/-- The gadget vector `g = (1, 2, 4, …, 2^(k-1))`. -/
def gvec (k : ℕ) : Fin k → Zq k := fun j => (2 : Zq k) ^ (j : ℕ)

/-- The gadget matrix `G = I_n ⊗ gᵗ ∈ ℤ_q^{n × nk}`. -/
def G (n k : ℕ) : Matrix (Fin n) (Fin n × Fin k) (Zq k) :=
  fun i p => if i = p.1 then gvec k p.2 else 0

/-- Bit decomposition `G⁻¹ : ℤ_q^n → {0,1}^{nk}` as an integer vector:
the `(i, j)` entry is the `j`-th bit of the canonical representative of `u i`. -/
def bitDecomp {n k : ℕ} (u : Fin n → Zq k) : Fin n × Fin k → ℤ :=
  fun p => if (u p.1).val.testBit (p.2 : ℕ) then 1 else 0

/-- Entrywise cast of an integer vector into `ℤ_q`. -/
def castVec {ι : Type*} (k : ℕ) (x : ι → ℤ) : ι → Zq k := fun c => ((x c : ℤ) : Zq k)

/-- Threshold test: `x` is closer to `q/2` than to `0`, i.e. `x.val ∈ [q/4, 3q/4)`. -/
def isHigh (k : ℕ) (x : Zq k) : Bool :=
  decide (2 ^ k ≤ 4 * x.val ∧ 4 * x.val < 3 * 2 ^ k)

/-- Bit-by-bit decoder for one block (cf. Micciancio–Peikert 2012, §4–5).  Given `c j ≈ 2^j · s` for `j < k`,
`decPartial c t` is the recovered value of `s mod 2^t`: the `t`-th bit of `s` is read off
`c (k-1-t) − 2^(k-1-t) · (s mod 2^t) ≈ 2^(k-1) · bit_t(s)`. -/
def decPartial {k : ℕ} (c : Fin k → Zq k) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    let a := decPartial c t
    if h : t < k then
      a + 2 ^ t *
        (if isHigh k (c ⟨k - 1 - t, by omega⟩ - (2 : Zq k) ^ (k - 1 - t) * (a : Zq k))
          then 1 else 0)
    else a

/-- LWE decoder for the gadget matrix: from `b ≈ sᵗ G` recover `s`. -/
def gDecode {n k : ℕ} (b : Fin n × Fin k → Zq k) : Fin n → Zq k :=
  fun i => ((decPartial (fun j => b (i, j)) k : ℕ) : Zq k)

/-- Entrywise cast of an integer matrix into `ℤ_q`. -/
def castMat {ι κ : Type*} (k : ℕ) (R : Matrix ι κ ℤ) : Matrix ι κ (Zq k) :=
  R.map (fun z => ((z : ℤ) : Zq k))

/-- The matrix with `G`-trapdoor `R` and tag `H` (cf. Micciancio–Peikert 2012, §4–5):
`A = [Ā | H·G − Ā·R] ∈ ℤ_q^{n × (m̄ + nk)}`. -/
def trapA {n k mbar : ℕ} (Abar : Matrix (Fin n) (Fin mbar) (Zq k))
    (R : Matrix (Fin mbar) (Fin n × Fin k) ℤ) (H : Matrix (Fin n) (Fin n) (Zq k)) :
    Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin k)) (Zq k) :=
  Matrix.fromCols Abar (H * G n k - Abar * castMat k R)

/-- The integer matrix `[R; I] ∈ ℤ^{(m̄ + nk) × nk}`. -/
def trapT {n k mbar : ℕ} (R : Matrix (Fin mbar) (Fin n × Fin k) ℤ) :
    Matrix (Fin mbar ⊕ (Fin n × Fin k)) (Fin n × Fin k) ℤ :=
  Matrix.fromRows R 1

/-- LWE inversion with a trapdoor (deterministic part; cf. Micciancio–Peikert 2012, §4–5): from `b ≈ sᵗ A`
compute `b·[R; I] ≈ sᵗ H G`, decode with the gadget decoder, and undo the tag with `Hinv`. -/
def trapInvert {n k mbar : ℕ} (R : Matrix (Fin mbar) (Fin n × Fin k) ℤ)
    (Hinv : Matrix (Fin n) (Fin n) (Zq k)) (b : Fin mbar ⊕ (Fin n × Fin k) → Zq k) :
    Fin n → Zq k :=
  gDecode (b ᵥ* castMat k (trapT R)) ᵥ* Hinv

/-- Deterministic preimage with a trapdoor (non-Gaussian; cf. Micciancio–Peikert 2012, §4–5):
the integer vector `x = [R; I] · G⁻¹(H⁻¹ u)`.  WARNING: publishing such `x` leaks `R`
(each `x` is a known subset-sum of the columns of `[R; I]`), which is why MP12 and GPV08 add
a Gaussian perturbation; this definition captures only the algebra and the norm bound. -/
def trapPreimage {n k mbar : ℕ} (R : Matrix (Fin mbar) (Fin n × Fin k) ℤ)
    (Hinv : Matrix (Fin n) (Fin n) (Zq k)) (u : Fin n → Zq k) :
    Fin mbar ⊕ (Fin n × Fin k) → ℤ :=
  trapT R *ᵥ bitDecomp (Hinv *ᵥ u)

/-- A short integer vector in the kernel of `G`: `2·e_(i,j) − e_(i,j+1)` (for `j + 1 < k`). -/
def kerG {n k : ℕ} (i : Fin n) (j : ℕ) (hj : j + 1 < k) : Fin n × Fin k → ℤ :=
  fun p => (if p = (i, ⟨j, by omega⟩) then 2 else 0) - (if p = (i, ⟨j + 1, hj⟩) then 1 else 0)

/-- The short kernel vector of `A` obtained from the trapdoor: `[R; I] · kerG i j`. -/
def trapKer {n k mbar : ℕ} (R : Matrix (Fin mbar) (Fin n × Fin k) ℤ)
    (i : Fin n) (j : ℕ) (hj : j + 1 < k) : Fin mbar ⊕ (Fin n × Fin k) → ℤ :=
  trapT R *ᵥ kerG i j hj

/-! ### Finite probability -/

/-- Probability mass at `x` of the output of `f` on a uniform `ω : Ω`. -/
noncomputable def pmfOf {Ω X : Type*} [Fintype Ω] [DecidableEq X] (f : Ω → X) (x : X) : ℝ :=
  ((Finset.univ.filter (fun ω => f ω = x)).card : ℝ) / (Fintype.card Ω : ℝ)

/-- Statistical (total variation) distance between the output of `f` on uniform `Ω` and the
output of `g` on uniform `Ω'`. -/
noncomputable def SD {Ω Ω' X : Type*} [Fintype Ω] [Fintype Ω'] [Fintype X] [DecidableEq X]
    (f : Ω → X) (g : Ω' → X) : ℝ :=
  (1 / 2) * ∑ x : X, |pmfOf f x - pmfOf g x|

/-- `{0,1}`-valued integer from a bit. -/
def bitZ (b : Bool) : ℤ := if b then 1 else 0

/-- The integer `{0,1}`-matrix encoded by a Boolean matrix (the trapdoor distribution:
`R` uniform in `{0,1}^{m̄ × nk}`). -/
def bitMat {ι κ : Type*} (Rb : Matrix ι κ Bool) : Matrix ι κ ℤ := Rb.map bitZ

/-- The leftover-hash-lemma bound for one column: `(1/2)·√(q^n / 2^m̄)`, `q = 2^k`. -/
noncomputable def lhlBound (n k mbar : ℕ) : ℝ :=
  (1 / 2) * Real.sqrt (((2 : ℝ) ^ k) ^ n / (2 : ℝ) ^ mbar)

end CityGadget


