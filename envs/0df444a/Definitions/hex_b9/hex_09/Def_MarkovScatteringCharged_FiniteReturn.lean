-- Prove2me | Definitions.hex_b9.hex_09.Def_MarkovScatteringCharged_FiniteReturn
-- name    : MarkovScatteringCharged_FiniteReturn
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:49:26.060123+00:00
-- url     : https://prove2.me/theorems/b90917ab-7cb4-4fcc-8585-6626a076c5ac
-- title:
--   Shared-site coefficient context · FiniteReturn
-- statement:
--   Source context from the finite shared-site cubic model and its supporting definitions and checked lemmas.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/FiniteReturn.lean

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-!
# Occupation of a finite Markov excursion

Start at `r` and discard a path when it next enters `r`. At step zero the path is
still alive. Summing the surviving mass at `x` over time counts its expected visits
before return. Stationarity and accessibility of `r` identify this sum exactly,
without a normalization assumption on the stationary weights.
-/

namespace MarkovScattering.FiniteReturn

open Filter Topology

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

noncomputable section

/-- Evolve a row of masses one step, removing the mass that arrives at the root. -/
def killedStep (P : Ω → Ω → ℝ) (r : Ω) (v : Ω → ℝ) (y : Ω) : ℝ :=
  if y = r then 0 else ∑ x, v x * P x y

def evolve (P : Ω → Ω → ℝ) (r : Ω) (initial : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => initial
  | n + 1 => killedStep P r (evolve P r initial n)

/-- Probability of being at `y` after `n` steps without a positive-time return. -/
def beforeReturn (P : Ω → Ω → ℝ) (r : Ω) :=
  evolve P r (fun x => if x = r then 1 else 0)

private theorem evolve_nonneg {P : Ω → Ω → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (r : Ω) {u : Ω → ℝ} (hu : ∀ x, 0 ≤ u x) (n : ℕ) (y : Ω) :
    0 ≤ evolve P r u n y := by
  induction n generalizing y with
  | zero => exact hu y
  | succ n ih =>
    simp only [evolve, killedStep]
    split
    · exact le_rfl
    · exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x) (hP x y)

theorem beforeReturn_nonneg {P : Ω → Ω → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (r : Ω) (n : ℕ) (y : Ω) : 0 ≤ beforeReturn P r n y :=
  evolve_nonneg hP r (by intro x; split <;> norm_num) n y

private theorem evolve_decreases {P : Ω → Ω → ℝ} (r : Ω) (μ : Ω → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hμ : ∀ x, 0 ≤ μ x)
    (hstat : ∀ y, ∑ x, μ x * P x y = μ y) (n : ℕ) (y : Ω) :
    evolve P r μ (n+1) y ≤ evolve P r μ n y := by
  induction n generalizing y with
  | zero =>
    by_cases h : y = r <;> simp [evolve, killedStep, h, hstat, hμ]
  | succ n ih =>
    change killedStep P r (evolve P r μ (n+1)) y ≤ killedStep P r (evolve P r μ n) y
    by_cases h : y = r
    · simp [killedStep, h]
    · simp only [killedStep, if_neg h]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (ih x) (hP x y)

omit [DecidableEq Ω] in
theorem sum_push (P : Ω → Ω → ℝ) (hrow : ∀ x, ∑ y, P x y = 1) (v : Ω → ℝ) :
    (∑ y, ∑ x, v x * P x y) = ∑ x, v x := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hrow, mul_one]

/-- No stationary mass survives indefinitely once the root is made absorbing outside
the live state space. Accessibility suffices even if the chain is periodic. -/
theorem tendsto_killed_stationary {P : Ω → Ω → ℝ} (r : Ω) (μ : Ω → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hrow : ∀ x, ∑ y, P x y = 1)
    (hμ : ∀ x, 0 ≤ μ x) (hstat : ∀ y, ∑ x, μ x * P x y = μ y)
    (hreach : ∀ x, Relation.ReflTransGen (fun a b => 0 < P a b) x r)
    (y : Ω) : Tendsto (fun n => evolve P r μ n y) atTop (𝓝 0) := by
  let L (x : Ω) := ⨅ n, evolve P r μ n x
  have hlim (x) : Tendsto (fun n => evolve P r μ n x) atTop (𝓝 (L x)) := by
    apply tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => evolve_decreases r μ hP hμ hstat n x)
    exact ⟨0, fun _ ⟨n, hn⟩ => hn ▸ evolve_nonneg hP r hμ n x⟩
  have hL (x) : 0 ≤ L x := le_ciInf fun n => evolve_nonneg hP r hμ n x
  have fixed (x) : L x = killedStep P r L x := by
    apply tendsto_nhds_unique ((hlim x).comp (tendsto_add_atTop_nat 1))
    change Tendsto (fun n => killedStep P r (evolve P r μ n) x) atTop (𝓝 (killedStep P r L x))
    by_cases hx : x = r
    · simp [killedStep, hx]
    · simp only [killedStep, if_neg hx]
      exact tendsto_finsetSum _ fun a _ => (hlim a).mul_const _
  have hroot : L r = 0 := by simpa [killedStep] using fixed r
  have deficit (x) : 0 ≤ (∑ a, L a * P a x) - L x := by
    by_cases hx : x = r
    · rw [hx, hroot, sub_zero]
      exact Finset.sum_nonneg fun a _ => mul_nonneg (hL a) (hP a r)
    · rw [show L x = ∑ a, L a * P a x by simpa [killedStep, hx] using fixed x, sub_self]
  have total : (∑ x, ((∑ a, L a * P a x) - L x)) = 0 := by
    rw [Finset.sum_sub_distrib, sum_push P hrow L, sub_self]
  have statL (y) : ∑ a, L a * P a y = L y :=
    sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => deficit i)).mp total y (Finset.mem_univ _))
  have back {x y : Ω} (hxy : 0 < P x y) (hy : L y = 0) : L x = 0 := by
    have hle : L x * P x y ≤ ∑ a, L a * P a y :=
      Finset.single_le_sum (f := fun a => L a * P a y)
        (fun a _ => mul_nonneg (hL a) (hP a y)) (Finset.mem_univ x)
    rw [statL y, hy] at hle
    exact le_antisymm (nonpos_of_mul_nonpos_left hle hxy) (hL x)
  have vanish {x z : Ω} (p : Relation.ReflTransGen (fun a b => 0 < P a b) x z) :
      L z = 0 → L x = 0 := by
    induction p with
    | refl => exact id
    | tail _ h ih => exact fun hz => ih (back h hz)
  simpa only [vanish (hreach y) hroot] using hlim y

private theorem one_step_balance {P : Ω → Ω → ℝ} (r : Ω) (μ : Ω → ℝ)
    (hstat : ∀ y, ∑ x, μ x * P x y = μ y) (n : ℕ) (y : Ω) :
    μ r * beforeReturn P r n y + evolve P r μ (n+1) y = evolve P r μ n y := by
  induction n generalizing y with
  | zero =>
    by_cases hy : y = r <;> simp [beforeReturn, evolve, killedStep, hy, hstat]
  | succ n ih =>
    change μ r * killedStep P r (beforeReturn P r n) y +
      killedStep P r (evolve P r μ (n+1)) y = killedStep P r (evolve P r μ n) y
    by_cases hy : y = r
    · simp [killedStep, hy]
    · simp only [killedStep, if_neg hy, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [← mul_assoc, ← add_mul, ih]

/-- Summing actual surviving visit probabilities gives the stationary weight ratio. -/
theorem hasSum_beforeReturn {P : Ω → Ω → ℝ} (r : Ω) (μ : Ω → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hrow : ∀ x, ∑ y, P x y = 1)
    (hμ : ∀ x, 0 ≤ μ x) (hr : 0 < μ r) (hstat : ∀ y, ∑ x, μ x * P x y = μ y)
    (hreach : ∀ x, Relation.ReflTransGen (fun a b => 0 < P a b) x r)
    (y : Ω) : HasSum (fun n => beforeReturn P r n y) (μ y / μ r) := by
  have finite (N : ℕ) :
      μ r * (∑ n ∈ Finset.range N, beforeReturn P r n y) + evolve P r μ N y = μ y := by
    induction N with
    | zero => simp [evolve]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, add_assoc, one_step_balance r μ hstat, ih]
  have partialSums (N : ℕ) :
      (∑ n ∈ Finset.range N, beforeReturn P r n y) = (μ y - evolve P r μ N y) / μ r := by
    apply (eq_div_iff hr.ne').2
    rw [mul_comm]
    linarith [finite N]
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => beforeReturn_nonneg hP r n y) _).2
  simp_rw [partialSums]
  simpa only [sub_zero] using
    (tendsto_const_nhds.sub (tendsto_killed_stationary r μ hP hrow hμ hstat hreach y)).div_const (μ r)

/-- Expected observations made in `B` during one excursion, counting the starting
root if visible and excluding the next return. -/
def meanVisits (P : Ω → Ω → ℝ) (r : Ω) (B : Finset Ω) : ℝ :=
  ∑' n, ∑ y ∈ B, beforeReturn P r n y

theorem meanVisits_eq {P : Ω → Ω → ℝ} (r : Ω) (μ : Ω → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hrow : ∀ x, ∑ y, P x y = 1)
    (hμ : ∀ x, 0 ≤ μ x) (hr : 0 < μ r) (hstat : ∀ y, ∑ x, μ x * P x y = μ y)
    (hreach : ∀ x, Relation.ReflTransGen (fun a b => 0 < P a b) x r) (B : Finset Ω) :
    meanVisits P r B = (∑ y ∈ B, μ y) / μ r := by
  unfold meanVisits
  have h := hasSum_sum (s := B) (fun y (_ : y ∈ B) =>
    hasSum_beforeReturn r μ hP hrow hμ hr hstat hreach y)
  simpa only [div_eq_mul_inv, Finset.sum_mul] using h.tsum_eq

end
end MarkovScattering.FiniteReturn


