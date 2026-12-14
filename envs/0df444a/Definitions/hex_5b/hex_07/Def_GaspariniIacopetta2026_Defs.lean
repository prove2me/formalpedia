-- Prove2me | Definitions.hex_5b.hex_07.Def_GaspariniIacopetta2026_Defs
-- name    : GaspariniIacopetta2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:00:48.08419+00:00
-- url     : https://prove2.me/theorems/5b07e74e-1cbe-56f1-9ec5-8ad405368c05
-- title:
--   Classical checkpoints: outcome distributions, total variation, conditioning, joint conclusions
-- statement:
--   IsDist P: P is a probability distribution on a finite type. tv P Q = (1/2) sum |P x - Q x| (total variation). IsSubstochastic S and applyMap S P: a classical trace-nonincreasing map and its unnormalized output. For outcomes in Option C (none = heralded failure, some c = conclusion): succ P = sum_c P (some c) and condSucc P = the conclusion distribution given success. joint c0 K n: joint distribution of the first n conclusions when round t draws its conclusion from K t (last conclusion), starting from c0. concKernel O: outcome kernel conditioned on success. expectedAttempts s = sum_j prod_{i<j} (1 - s i), the tail-sum form of the expected number of attempts. phi al x = e^x (1 - e^{-x})^{-al}; guaranteedCost al a q eta = sum_t a_t eta_t^{-al}/(q_t - eta_t) (Eq. 11); logShare q eta = -ln(1 - eta/q) (Eq. 12). tightIdeal, tightActual: the two devices of the tightness construction of Theorem 1.
-- source:
--   A. Gasparini, D. Iacopetta, Classical checkpoints in quantum reasoning: tight bounds on restart cost and reliability, arXiv:2612.07470 (2026), Definitions 1 and 2, Eqs. (7), (11), (12), proof of Theorem 1

import Mathlib

/-!
# Definitions for Gasparini and Iacopetta (2026), arXiv:2612.07470

"Classical checkpoints in quantum reasoning: tight bounds on restart cost and reliability".

Only the classical (finite outcome) layer of the paper is modelled here: outcome
distributions of single attempts over the conclusions and a heralded failure `none`,
total variation distance, conditioning on success, the joint distribution of the
conclusions of a computation whose rounds are given by premise-dependent kernels,
and the cost function `φ` of the error-allocation problem (Section 4).
-/

set_option autoImplicit false

namespace GaspariniIacopetta2026

open scoped BigOperators

/-- A probability distribution on a finite type, as a real-valued function. -/
def IsDist {ι : Type*} [Fintype ι] (P : ι → ℝ) : Prop :=
  (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1

/-- Total variation distance `d(P,Q) = (1/2) ∑ |P x - Q x|`. -/
noncomputable def tv {ι : Type*} [Fintype ι] (P Q : ι → ℝ) : ℝ :=
  (∑ x, |P x - Q x|) / 2

/-- A classical trace-nonincreasing map: a substochastic matrix `S x y`. -/
def IsSubstochastic {ι κ : Type*} [Fintype κ] (S : ι → κ → ℝ) : Prop :=
  (∀ x y, 0 ≤ S x y) ∧ ∀ x, ∑ y, S x y ≤ 1

/-- Unnormalized output `y ↦ ∑ x, P x * S x y` of the map `S` on `P`. -/
noncomputable def applyMap {ι κ : Type*} [Fintype ι] (S : ι → κ → ℝ) (P : ι → ℝ) : κ → ℝ :=
  fun y => ∑ x, P x * S x y

/-- Success probability of an attempt whose outcomes are conclusions `some c`
or the heralded failure `none`. -/
noncomputable def succ {C : Type*} [Fintype C] (P : Option C → ℝ) : ℝ :=
  ∑ c, P (some c)

/-- Distribution of the conclusion conditional on success. -/
noncomputable def condSucc {C : Type*} [Fintype C] (P : Option C → ℝ) : C → ℝ :=
  fun c => P (some c) / succ P

/-- The last conclusion of a history `g` of `n` conclusions, or the input `c0` if `n = 0`. -/
def lastOr {C : Type*} (c0 : C) {n : ℕ} (g : Fin n → C) : C :=
  if h : n = 0 then c0 else g ⟨n - 1, by omega⟩

/-- Joint distribution of the first `n` conclusions of a computation with input `c0`
whose round `t` draws its conclusion from `K t c` given the premise `c`
(the last conclusion). -/
noncomputable def joint {C : Type*} (c0 : C) (K : ℕ → C → C → ℝ) : (n : ℕ) → (Fin n → C) → ℝ
  | 0, _ => 1
  | n + 1, f => joint c0 K n (Fin.init f) * K n (lastOr c0 (Fin.init f)) (f (Fin.last n))

/-- Conclusion kernel of a round: the outcome kernel conditioned on success. -/
noncomputable def concKernel {C : Type*} [Fintype C] (O : ℕ → C → Option C → ℝ) :
    ℕ → C → C → ℝ :=
  fun t c => condSucc (O t c)

/-- Expected number of attempts of one round, written as the tail sum
`∑_j P(N > j) = ∑_j ∏_{i<j} (1 - s i)`, where `s i` is the success probability of
attempt `i` given that all earlier attempts failed. -/
noncomputable def expectedAttempts (s : ℕ → ℝ) : ℝ :=
  ∑' j : ℕ, ∏ i ∈ Finset.range j, (1 - s i)

/-- The function `φ(x) = e^x (1 - e^{-x})^{-α}` of Proposition 2. -/
noncomputable def phi (al x : ℝ) : ℝ :=
  Real.exp x * (1 - Real.exp (-x)) ^ (-al)

/-- Guaranteed cost `C = ∑_t g_t(η_t)/(q_t - η_t)` for the power-law cost
`g_t(η) = a_t η^{-α}` (Eq. 11). -/
noncomputable def guaranteedCost {T : ℕ} (al : ℝ) (a q η : Fin T → ℝ) : ℝ :=
  ∑ t, a t * η t ^ (-al) / (q t - η t)

/-- Logarithmic share `x_t = -ln(1 - η_t/q_t)` of the error budget (Eq. 12). -/
noncomputable def logShare (q η : ℝ) : ℝ :=
  -Real.log (1 - η / q)

/-- Ideal device of the tightness construction of Theorem 1 (conclusions `true = a`,
`false = b`): from `b` an attempt returns `a` with probability `η t`, `b` with
probability `q t - η t`; from `a` it returns `a` with probability `q t`. -/
def tightIdeal (q η : ℕ → ℝ) : ℕ → Bool → Option Bool → ℝ
  | t, false, some true => η t
  | t, false, some false => q t - η t
  | t, true, some true => q t
  | _, true, some false => 0
  | t, _, none => 1 - q t

/-- Actual device of the tightness construction: every conclusion `a` obtained from the
premise `b` is replaced by a heralded failure. -/
def tightActual (q η : ℕ → ℝ) : ℕ → Bool → Option Bool → ℝ
  | _, false, some true => 0
  | t, false, some false => q t - η t
  | t, false, none => 1 - q t + η t
  | t, true, some true => q t
  | _, true, some false => 0
  | t, true, none => 1 - q t

end GaspariniIacopetta2026


