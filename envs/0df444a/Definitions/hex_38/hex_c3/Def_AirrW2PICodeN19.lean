-- Prove2me | Definitions.hex_38.hex_c3.Def_AirrW2PICodeN19
-- name    : AirrW2PICodeN19
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-18T18:43:12.829118+00:00
-- url     : https://prove2.me/theorems/38c31556-e413-5a14-8d62-d55d70289816
-- title:
--   Dicke Space $\mathrm{Sym}^n(\mathbb{C}^2)$, Collective Spin Operators $(J_+, J_z, J_-)$, and Knill–Laflamme PI Codes
-- statement:
--   Direct complex-vector definitions on `Fin (n+1) -> ℂ`: Hermitian inner product `dickeInner`, collective spin operators `spinZ`, `spinPlus`, `spinMinus`, weight-$\le 2t$ spin monomials `spinMonomial`, exact Knill–Laflamme predicate `IsPICode n t u v`, and the Pollatsek–Ruskai $((7,2,3))$ codewords `ruskai0, ruskai1`.
--
--   **Formalization Note** Open-frontier formalization challenge for AIRR.SCIENCE record [`ARR-2026-518P6N969N95KV05`](https://airr.science/papers/ARR-2026-518P6N969N95KV05/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-518P6N969N95KV05, https://airr.science/papers/ARR-2026-518P6N969N95KV05/ (definitions)

/-
  AIRR.SCIENCE Open-Frontier Wave #2 (ARR-2026-518P6N969N95KV05)
  The Minimal Blocklength of Two-Error Permutation-Invariant Qubit Codes Is Nineteen
  Apache-2.0 — Lluis Eriksson (2026)
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace AirrW2PICodeN19

open Finset

/-- Standard Hermitian inner product `⟨u | v⟩ = ∑_k conj(u_k) * v_k` on the symmetric Dicke space
    `Sym^n(ℂ^2) ≅ ℂ^(n+1)` indexed by Dicke weights `k = 0, ..., n`. -/
noncomputable def dickeInner {n : ℕ} (u v : Fin (n + 1) → ℂ) : ℂ :=
  ∑ k : Fin (n + 1), starRingEnd ℂ (u k) * v k

/-- Collective `J_z` spin operator on `Sym^n(ℂ^2)`: `(J_z v)_k = (n/2 - k) v_k`. -/
noncomputable def spinZ (n : ℕ) (v : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  fun k => ((((n : ℝ) / 2 - (k.val : ℝ)) : ℝ) : ℂ) * v k

/-- Collective raising operator `J_+` on `Sym^n(ℂ^2)`:
    `(J_+ v)_k = √((k + 1)(n - k)) * v_{k + 1}`. -/
noncomputable def spinPlus (n : ℕ) (v : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  fun k =>
    if h : k.val + 1 < n + 1 then
      ((Real.sqrt (((k.val + 1) * (n - k.val) : ℕ) : ℝ) : ℝ) : ℂ) * v ⟨k.val + 1, h⟩
    else 0

/-- Collective lowering operator `J_-` on `Sym^n(ℂ^2)`:
    `(J_- v)_k = √(k (n + 1 - k)) * v_{k - 1}`. -/
noncomputable def spinMinus (n : ℕ) (v : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  fun k =>
    if h : 0 < k.val then
      ((Real.sqrt ((k.val * (n + 1 - k.val) : ℕ) : ℝ) : ℝ) : ℂ) * v ⟨k.val - 1, by omega⟩
    else 0

/-- Iterate a linear map `L` `m` times. -/
def iterOp {α : Type} (L : α → α) : ℕ → α → α
  | 0, x => x
  | m + 1, x => L (iterOp L m x)

/-- Weight-`(p, q, r)` collective spin monomial `J_+^p J_z^q J_-^r` on `Sym^n(ℂ^2)`. -/
noncomputable def spinMonomial (n p q r : ℕ) (v : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  iterOp (spinPlus n) p (iterOp (spinZ n) q (iterOp (spinMinus n) r v))

/-- Exact Knill–Laflamme conditions for a two-dimensional (`K = 2`) `t`-error-correcting
    (distance `d = 2t + 1`) permutation-invariant qubit code `span{|0_L⟩, |1_L⟩} ⊆ Sym^n(ℂ^2)`:
    `|0_L⟩, |1_L⟩` are orthonormal and satisfy
    `⟨0_L | E | 0_L⟩ = ⟨1_L | E | 1_L⟩` and `⟨0_L | E | 1_L⟩ = 0`
    for every collective spin monomial `E = J_+^p J_z^q J_-^r` of weight `p + q + r <= 2t`. -/
def IsPICode (n t : ℕ) (u v : Fin (n + 1) → ℂ) : Prop :=
  dickeInner u u = 1 ∧ dickeInner v v = 1 ∧ dickeInner u v = 0 ∧
  ∀ p q r : ℕ, p + q + r ≤ 2 * t →
    dickeInner u (spinMonomial n p q r u) = dickeInner v (spinMonomial n p q r v) ∧
    dickeInner u (spinMonomial n p q r v) = 0

/-- Pollatsek–Ruskai (2004) explicit `((7, 2, 3))` single-error PI logical codeword `|0_L⟩`:
    `(√3 |D_0^7⟩ - √7 |D_5^7⟩) / √10`. -/
noncomputable def ruskai0 : Fin 8 → ℂ := fun k =>
  if k.val = 0 then ((Real.sqrt 3 / Real.sqrt 10 : ℝ) : ℂ)
  else if k.val = 5 then ((- Real.sqrt 7 / Real.sqrt 10 : ℝ) : ℂ)
  else 0

/-- Pollatsek–Ruskai (2004) explicit `((7, 2, 3))` single-error PI logical codeword `|1_L⟩`:
    `(√7 |D_2^7⟩ + √3 |D_7^7⟩) / √10`. -/
noncomputable def ruskai1 : Fin 8 → ℂ := fun k =>
  if k.val = 2 then ((Real.sqrt 7 / Real.sqrt 10 : ℝ) : ℂ)
  else if k.val = 7 then ((Real.sqrt 3 / Real.sqrt 10 : ℝ) : ℂ)
  else 0

end AirrW2PICodeN19


