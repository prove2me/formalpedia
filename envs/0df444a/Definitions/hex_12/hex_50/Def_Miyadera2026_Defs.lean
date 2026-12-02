-- Prove2me | Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
-- name    : Miyadera2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T15:16:39.996897+00:00
-- url     : https://prove2.me/theorems/12502c21-c678-540e-a1ca-0df0607b4e21
-- title:
--   True/false tests without three equal answers in a row: keys, surplus, teachers, transfer matrices
-- statement:
--   An answer key is $\varepsilon\in\{1,-1\}^n$, stored as a Boolean vector; it is admissible if no three consecutive answers are equal, and $A_n$ is the set of admissible keys. The surplus is $d(\varepsilon)=\sum_j\varepsilon_j$. For a weight $w$ on the positive integers, $D^w_i(n)=\sum_{\varepsilon\in A_n,\,d(\varepsilon)>0}w(d(\varepsilon))\varepsilon_i$; $D_i(n)$ is the case $w\equiv1$ and $W_i(n)=\sum_{\varepsilon\in A_n}d(\varepsilon)\varepsilon_i$. The score of a strategy is the total weighted number of correct guesses over the keys with both habits, and a strategy is uniquely optimal if every other strategy scores strictly less. The pattern answers false exactly at questions $2$ and $n-3$. Also defined: Fibonacci and Lucas numbers on $\mathbb Z$, the function $g$ of equation (5), the matrices $A$, $B$, the generating function $G_i(z)=\sum_{\varepsilon\in A_n}\varepsilon_iz^{d(\varepsilon)}$ and its coefficients, the predicate that $h$ is the coefficient function of $H_i$, the $4\times4$ transfer data $T(z)$, $a(z)$, $E$ of Lemma 7.2, and $\varphi$, $\gamma_r$, $A(L)$ of Section 7.5. Questions are counted from $0$ in Lean: question $i$ below is the paper's question $i+1$.
-- source:
--   R. Miyadera, A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle, arXiv:2612.00079v1 (2026), Sections 2 to 7

import Mathlib

/-!
# A habit of a teacher

Definitions for R. Miyadera, "A habit of a teacher: an exact formula for a weighted version and a
computer-assisted proof of the original puzzle", arXiv:2612.00079v1 (2026), Sections 2 to 7.

Conventions. An answer key is `ε : Fin n → Bool` (`true` = the statement is true); its value
`εⱼ ∈ {1, -1}` is `sgn (ε j)`. Positions are counted from `0`: question `i : Fin n` is the paper's
question `i + 1`, so the paper's `L = i - 1` and `M = n - i` are `i.val` and `n - 1 - i.val`.
-/

namespace Miyadera2026

open Finset

/-- The value of an answer: `true ↦ 1`, `false ↦ -1`. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- Definition 2.1: no three equal answers in a row. -/
def IsAdmissible {n : ℕ} (ε : Fin n → Bool) : Prop :=
  ∀ j : Fin n, ∀ h : j.val + 2 < n,
    ¬ (ε j = ε ⟨j.val + 1, by omega⟩ ∧ ε ⟨j.val + 1, by omega⟩ = ε ⟨j.val + 2, h⟩)

instance {n : ℕ} : DecidablePred (@IsAdmissible n) := fun ε => by
  unfold IsAdmissible; infer_instance

/-- The set `Aₙ` of admissible answer keys. -/
def adm (n : ℕ) : Finset (Fin n → Bool) := univ.filter IsAdmissible

/-- The surplus `d(ε) = ε₁ + ⋯ + εₙ` of true answers. -/
def surplus {n : ℕ} (ε : Fin n → Bool) : ℤ := ∑ j, sgn (ε j)

/-- The answer keys allowed by both habits: admissible with `d(ε) > 0`. -/
def keys (n : ℕ) : Finset (Fin n → Bool) := (adm n).filter (fun ε => 0 < surplus ε)

/-- Equation (2): `D^w_i(n) = ∑_{ε ∈ Aₙ, d(ε) > 0} w(d(ε)) εᵢ` for a weight `w` on the positive
integers. -/
noncomputable def Dw (w : ℕ → ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  ∑ ε ∈ keys n, w (surplus ε).toNat * (sgn (ε i) : ℝ)

/-- `Dᵢ(n)`, the original puzzle (`w ≡ 1`). -/
def D (n : ℕ) (i : Fin n) : ℤ := ∑ ε ∈ keys n, sgn (ε i)

/-- Equation (4): `Wᵢ(n) = ∑_{ε ∈ Aₙ} d(ε) εᵢ`. -/
def W (n : ℕ) (i : Fin n) : ℤ := ∑ ε ∈ adm n, surplus ε * sgn (ε i)

/-- Total weighted number of correct guesses of the strategy `s` against the `w`-teacher; the
expected number of correct guesses is this divided by the positive constant `∑ w(d(ε))`. -/
noncomputable def score (w : ℕ → ℝ) (n : ℕ) (s : Fin n → Bool) : ℝ :=
  ∑ ε ∈ keys n, w (surplus ε).toNat * ((univ.filter fun i => s i = ε i).card : ℝ)

/-- `s` is the unique optimal strategy against the `w`-teacher. -/
def IsUniqueOptimal (w : ℕ → ℝ) (n : ℕ) (s : Fin n → Bool) : Prop :=
  ∀ t : Fin n → Bool, t ≠ s → score w n t < score w n s

/-- Strategy (1): "false" exactly at the third and at the `(n-2)`-nd question. -/
def pattern (n : ℕ) : Fin n → Bool := fun i => !(i.val == 2 || i.val + 3 == n)

/-- Fibonacci numbers on `ℤ`, extended to negative indices by the same recurrence:
`F₋ₖ = (-1)^(k+1) Fₖ`. -/
def fibZ (k : ℤ) : ℤ :=
  if 0 ≤ k then (Nat.fib k.toNat : ℤ) else (-1) ^ (k.natAbs + 1) * (Nat.fib k.natAbs : ℤ)

/-- Lucas numbers `Lₖ = Fₖ₋₁ + Fₖ₊₁` (so `L₀ = 2`, `L₁ = 1`). -/
def lucas (k : ℤ) : ℤ := fibZ (k - 1) + fibZ (k + 1)

/-- Equation (5). -/
def g (m x : ℕ) : ℤ :=
  if m % 3 = 0 then lucas (x + 1) else if m % 3 = 1 then fibZ ((x : ℤ) - 1) else -fibZ (x + 3)

/-- The matrix `B` (unweighted step). -/
def matB : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 0]

/-- The matrix `A` (weighted step). -/
def matA : Matrix (Fin 2) (Fin 2) ℤ := !![-1, -1; 1, 0]

/-- `e₁ = (1, 0)ᵀ`. -/
def e1 : Fin 2 → ℤ := ![1, 0]

/-- `1₂ = (1, 1)`. -/
def one2 : Fin 2 → ℤ := ![1, 1]

/-- The generating function `Gᵢ(z) = ∑_{ε ∈ Aₙ} εᵢ z^{d(ε)}`, evaluated at `z ∈ ℂ`. -/
noncomputable def G (n : ℕ) (i : Fin n) (z : ℂ) : ℂ :=
  ∑ ε ∈ adm n, (sgn (ε i) : ℂ) * z ^ surplus ε

/-- The coefficient of `z^k` in `Gᵢ(z)`. -/
def gcoef (n : ℕ) (i : Fin n) (k : ℤ) : ℤ :=
  ∑ ε ∈ (adm n).filter (fun ε => surplus ε = k), sgn (ε i)

/-- `h` is the coefficient function of the Laurent polynomial `Hᵢ` of Lemma 6.1: finitely
supported, symmetric, and `Gᵢ(z) = (z - z⁻¹) Hᵢ(z)`, i.e. `[z^k] Gᵢ = h(k-1) - h(k+1)`. -/
def IsH (n : ℕ) (i : Fin n) (h : ℤ → ℤ) : Prop :=
  (∃ N : ℕ, ∀ k : ℤ, (N : ℤ) < |k| → h k = 0) ∧ (∀ k, h (-k) = h k) ∧
    ∀ k, gcoef n i k = h (k - 1) - h (k + 1)

/-- States of the `4 × 4` transfer matrix, ordered `(+,1), (+,2), (-,1), (-,2)`. -/
def stSign : Fin 4 → Bool := ![true, true, false, false]

/-- Run length of a state. -/
def stRun : Fin 4 → ℕ := ![1, 2, 1, 2]

/-- Admissible transitions: `(σ,1) → (σ,2)` and `(σ,r) → (-σ,1)`. -/
def stTrans (a b : Fin 4) : Prop :=
  (stRun a = 1 ∧ stSign b = stSign a ∧ stRun b = 2) ∨ (stSign b ≠ stSign a ∧ stRun b = 1)

instance : DecidableRel stTrans := fun a b => by unfold stTrans; infer_instance

/-- `T(z)`: entry `z^{σ'}` on admissible transitions into a state with answer `σ'`. -/
noncomputable def matT (z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun a b => if stTrans a b then (if stSign b then z else z⁻¹) else 0

/-- `a(z) = (z, 0, z⁻¹, 0)`. -/
noncomputable def vecA (z : ℂ) : Fin 4 → ℂ := ![z, 0, z⁻¹, 0]

/-- `E = diag(1, 1, -1, -1)`. -/
noncomputable def matE : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1, 1, -1, -1]

/-- The golden ratio `φ = (1 + √5)/2`. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- `γ₀ = φ`, `γ₁ = 1/(√5 φ)`, `γ₂ = -φ³/√5` (Section 7.5). -/
noncomputable def gam (r : ℕ) : ℝ :=
  if r % 3 = 0 then phi else if r % 3 = 1 then 1 / (Real.sqrt 5 * phi) else -phi ^ 3 / Real.sqrt 5

/-- `A(L) = (1 - (-1)^L φ^{-2L})/5 + γ_{L mod 3}/(2 φ^L)`. -/
noncomputable def Acoef (L : ℕ) : ℝ :=
  (1 - (-1) ^ L * phi⁻¹ ^ (2 * L)) / 5 + gam L / (2 * phi ^ L)

end Miyadera2026


