-- Prove2me | Definitions.hex_03.hex_cd.Def_MarkovScatteringJoint_NativeSupport_12
-- name    : MarkovScatteringJoint_NativeSupport_12
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:50:48.593633+00:00
-- url     : https://prove2.me/theorems/03cd5d41-88c4-5235-82f1-cc411328d0d2
-- title:
--   Native electron–photon support from SpacetimeCycle
-- statement:
--   Source context for the measured electron–photon line, carrying these native mathematical modules and their certified helper results: SpacetimeCycle.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeCycle.lean

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic

section

/-!
# The biased cycle and its observer shell

The observer reads the difference of the two normalized edge weights as the mean
signed displacement of one step on the lift. The shell energy is the constant-mode
eigenvalue before stochastic normalization. A change in the exponential edge tilt
induces a Lorentz boost on these data.
-/

namespace MarkovScattering.Spacetime

noncomputable section

open scoped BigOperators

def cycleWeight (n : ℕ) (η : ℝ) (x y : ZMod n) : ℝ :=
  (if y = x + 1 then Real.exp η else 0) +
  (if y = x - 1 then Real.exp (-η) else 0)

def cycleEnergy (η : ℝ) : ℝ := Real.exp η + Real.exp (-η)

theorem cycleEnergy_pos (η : ℝ) : 0 < cycleEnergy η :=
  add_pos (Real.exp_pos _) (Real.exp_pos _)

def cycleKernel (n : ℕ) (η : ℝ) (x y : ZMod n) : ℝ :=
  cycleWeight n η x y / cycleEnergy η

theorem cycleWeight_row_sum (n : ℕ) [NeZero n] (η : ℝ) (x : ZMod n) :
    ∑ y : ZMod n, cycleWeight n η x y = cycleEnergy η := by
  classical
  simp [cycleWeight, cycleEnergy, Finset.sum_add_distrib]

theorem cycleWeight_reverse (n : ℕ) (η : ℝ) (x y : ZMod n) :
    cycleWeight n (-η) x y = cycleWeight n η y x := by
  have hplus : (x = y + 1) = (y = x - 1) := by
    apply propext
    rw [eq_sub_iff_add_eq, eq_comm]
  have hminus : (x = y - 1) = (y = x + 1) := by
    apply propext
    rw [eq_sub_iff_add_eq, eq_comm]
  simp only [cycleWeight, neg_neg, hplus, hminus, add_comm]

theorem cycleKernel_doublyStochastic (n : ℕ) [NeZero n] (η : ℝ) :
    (∀ x y, 0 ≤ cycleKernel n η x y) ∧
    (∀ x, ∑ y : ZMod n, cycleKernel n η x y = 1) ∧
    (∀ y, ∑ x : ZMod n, cycleKernel n η x y = 1) := by
  have hrow (s : ℝ) (x : ZMod n) : ∑ y : ZMod n, cycleKernel n s x y = 1 := by
    rw [← div_self (cycleEnergy_pos s).ne']
    simp only [cycleKernel, div_eq_mul_inv, ← Finset.sum_mul, cycleWeight_row_sum]
  refine ⟨?_, hrow η, ?_⟩
  · intro x y
    apply div_nonneg ?_ (cycleEnergy_pos η).le
    unfold cycleWeight
    exact add_nonneg (by split <;> positivity) (by split <;> positivity)
  · intro y
    have henergy : cycleEnergy (-η) = cycleEnergy η := by
      simp [cycleEnergy, add_comm]
    simpa only [cycleKernel, cycleWeight_reverse, henergy] using hrow (-η) y

/-- The constant function is an eigenvector of the unnormalized circulant operator. -/
theorem cycleWeight_constant_mode (n : ℕ) [NeZero n] (η a : ℝ) (x : ZMod n) :
    ∑ y : ZMod n, cycleWeight n η x y * a = cycleEnergy η * a := by
  rw [← Finset.sum_mul, cycleWeight_row_sum]

/-- Among real eigenvalues, only the energy has a strictly positive eigenfunction. -/
theorem cycleWeight_positive_eigenvalue (n : ℕ) [NeZero n] (η E : ℝ)
    (f : ZMod n → ℝ) (hf : ∀ x, 0 < f x)
    (heigen : ∀ x, ∑ y : ZMod n, cycleWeight n η x y * f y = E * f x) :
    E = cycleEnergy η := by
  classical
  have hcol (y : ZMod n) : ∑ x : ZMod n, cycleWeight n η x y = cycleEnergy η := by
    have he : cycleEnergy (-η) = cycleEnergy η := by simp [cycleEnergy, add_comm]
    simpa only [cycleWeight_reverse, he] using cycleWeight_row_sum n (-η) y
  have hsum : 0 < ∑ x : ZMod n, f x :=
    Finset.sum_pos (fun x _ => hf x) ⟨0, Finset.mem_univ _⟩
  apply mul_right_cancel₀ hsum.ne'
  calc
    E * (∑ x : ZMod n, f x) = ∑ x : ZMod n, ∑ y : ZMod n, cycleWeight n η x y * f y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => (heigen x).symm)
    _ = ∑ y : ZMod n, (∑ x : ZMod n, cycleWeight n η x y) * f y := by
      simp only [Finset.sum_mul]
      exact Finset.sum_comm
    _ = _ := by simp only [hcol, Finset.mul_sum]

/-- The observer measures the signed displacement on the two marked edges. -/
def cycleDrift (n : ℕ) (η : ℝ) (x : ZMod n) : ℝ :=
  cycleKernel n η x (x + 1) - cycleKernel n η x (x - 1)

/-- Energy and the unnormalized first moment of the observer's displacement. -/
def cycleShell (n : ℕ) (η : ℝ) (x : ZMod n) : ℝ × ℝ :=
  (cycleEnergy η, cycleEnergy η * cycleDrift n η x)

theorem cycleNeighbors_ne (n : ℕ) (hn : 3 ≤ n) (x : ZMod n) :
    x + 1 ≠ x - 1 := by
  intro h
  have htwo : (2 : ZMod n) = 0 := by
    have h' := (eq_sub_iff_add_eq.mp h)
    have h'' : x + 2 = x + 0 := by
      have h11 : (1 : ZMod n) + 1 = 2 := by norm_num
      simpa only [add_assoc, h11, add_zero] using h'
    exact add_left_cancel h''
  have hd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by exact_mod_cast htwo)
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

theorem cycleKernel_neighbors (n : ℕ) (hn : 3 ≤ n) (η : ℝ) (x : ZMod n) :
    cycleKernel n η x (x + 1) = Real.exp η / cycleEnergy η ∧
    cycleKernel n η x (x - 1) = Real.exp (-η) / cycleEnergy η := by
  have h := cycleNeighbors_ne n hn x
  simp [cycleKernel, cycleWeight, h, h.symm]

/-- The displacement cocycle on the two edges. Its off-edge value has no effect
on the tilted kernel because those entries vanish. -/
def cycleDisplacement (n : ℕ) (x y : ZMod n) : ℝ :=
  if y = x + 1 then 1 else -1

/-- Adding a rapidity parameter implements entrywise exponential displacement tilt. -/
theorem cycleWeight_add_tilt (n : ℕ) (hn : 3 ≤ n) (η s : ℝ) (x y : ZMod n) :
    cycleWeight n (η + s) x y =
      Real.exp (s * cycleDisplacement n x y) * cycleWeight n η x y := by
  have h := cycleNeighbors_ne n hn x
  by_cases hp : y = x + 1
  · simp [cycleWeight, cycleDisplacement, hp, h, Real.exp_add, mul_comm]
  · by_cases hm : y = x - 1
    · simp [cycleWeight, cycleDisplacement, hm, h.symm, neg_add_rev, Real.exp_add, mul_comm]
    · simp [cycleWeight, cycleDisplacement, hp, hm]

/-- A tilt of any normalized kernel in the family reweights and renormalizes its row
to the kernel with the sum of the two rapidities. -/
theorem cycleKernel_retilt (n : ℕ) [NeZero n] (hn : 3 ≤ n) (η s : ℝ) (x y : ZMod n) :
    cycleKernel n (η + s) x y =
      (Real.exp (s * cycleDisplacement n x y) * cycleKernel n η x y) /
      (∑ z : ZMod n, Real.exp (s * cycleDisplacement n x z) * cycleKernel n η x z) := by
  have hterm (z : ZMod n) :
      Real.exp (s * cycleDisplacement n x z) * cycleKernel n η x z =
      cycleWeight n (η + s) x z / cycleEnergy η := by
    rw [cycleWeight_add_tilt n hn η s x z, cycleKernel, mul_div_assoc]
  simp only [hterm]
  unfold cycleKernel
  simp only [div_eq_mul_inv, ← Finset.sum_mul, cycleWeight_row_sum]
  field_simp [(cycleEnergy_pos η).ne', (cycleEnergy_pos (η + s)).ne']

theorem cycleShell_eq (n : ℕ) (hn : 3 ≤ n) (η : ℝ) (x : ZMod n) :
    cycleShell n η x = (Real.exp η + Real.exp (-η), Real.exp η - Real.exp (-η)) := by
  have h := cycleNeighbors_ne n hn x
  apply Prod.ext
  · rfl
  · change cycleEnergy η * cycleDrift n η x = _
    simp [cycleDrift, cycleKernel, cycleWeight, h, Ne.symm h, ← sub_div,
      mul_div_cancel₀ _ (cycleEnergy_pos η).ne']

def cycleBoost (s : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * Real.cosh s + z.2 * Real.sinh s, z.2 * Real.cosh s + z.1 * Real.sinh s)

def cycleMinkowskiSquare (z : ℝ × ℝ) : ℝ := z.1 ^ 2 - z.2 ^ 2

theorem cycleBoost_preserves_square (s : ℝ) (z : ℝ × ℝ) :
    cycleMinkowskiSquare (cycleBoost s z) = cycleMinkowskiSquare z := by
  change (z.1 * Real.cosh s + z.2 * Real.sinh s) ^ 2 -
    (z.2 * Real.cosh s + z.1 * Real.sinh s) ^ 2 = z.1 ^ 2 - z.2 ^ 2
  calc
    _ = (z.1 ^ 2 - z.2 ^ 2) * (Real.cosh s ^ 2 - Real.sinh s ^ 2) := by ring
    _ = _ := by rw [Real.cosh_sq_sub_sinh_sq, mul_one]

theorem cycleShell_hyperbolic (n : ℕ) (hn : 3 ≤ n) (η : ℝ) (x : ZMod n) :
    cycleShell n η x = (2 * Real.cosh η, 2 * Real.sinh η) := by
  rw [cycleShell_eq n hn, Real.cosh_eq, Real.sinh_eq]
  congr 1 <;> ring

/-- The biased cycle gives the positive-energy mass-two shell. -/
theorem cycleShell_minkowski (n : ℕ) (hn : 3 ≤ n) (η : ℝ) (x : ZMod n) :
    0 < (cycleShell n η x).1 ∧ cycleMinkowskiSquare (cycleShell n η x) = 4 := by
  refine ⟨cycleEnergy_pos η, ?_⟩
  rw [cycleShell_hyperbolic n hn]
  change (2 * Real.cosh η) ^ 2 - (2 * Real.sinh η) ^ 2 = 4
  calc
    _ = 4 * (Real.cosh η ^ 2 - Real.sinh η ^ 2) := by ring
    _ = 4 := by rw [Real.cosh_sq_sub_sinh_sq, mul_one]

/-- Adding the edge tilt is a Lorentz boost of the observer's shell data. -/
theorem cycleShell_add_tilt (n : ℕ) (hn : 3 ≤ n) (η s : ℝ) (x : ZMod n) :
    cycleShell n (η + s) x = cycleBoost s (cycleShell n η x) := by
  rw [cycleShell_hyperbolic n hn, cycleShell_hyperbolic n hn]
  simp only [cycleBoost, Real.cosh_add, Real.sinh_add]
  congr 1 <;> ring

theorem cycleDrift_eq_tanh (n : ℕ) (hn : 3 ≤ n) (η : ℝ) (x : ZMod n) :
    cycleDrift n η x = Real.tanh η := by
  have he := congrArg Prod.fst (cycleShell_hyperbolic n hn η x)
  have hp := congrArg Prod.snd (cycleShell_hyperbolic n hn η x)
  change cycleEnergy η = 2 * Real.cosh η at he
  change cycleEnergy η * cycleDrift n η x = 2 * Real.sinh η at hp
  rw [Real.tanh_eq_sinh_div_cosh, eq_div_iff (Real.cosh_pos η).ne']
  rw [he] at hp
  linarith only [hp]

/-- Two successive tilts give the relativistic composition of the observed drifts. -/
theorem cycleDrift_add (n : ℕ) (hn : 3 ≤ n) (η s : ℝ) (x : ZMod n) :
    cycleDrift n (η + s) x =
      (cycleDrift n η x + cycleDrift n s x) /
        (1 + cycleDrift n η x * cycleDrift n s x) := by
  simp only [cycleDrift_eq_tanh n hn, Real.tanh_eq_sinh_div_cosh, Real.sinh_add, Real.cosh_add]
  have h0 : Real.cosh η * Real.cosh s + Real.sinh η * Real.sinh s ≠ 0 := by
    rw [← Real.cosh_add]
    exact (Real.cosh_pos _).ne'
  field_simp [(Real.cosh_pos η).ne', (Real.cosh_pos s).ne', h0]

theorem cycleBoost_zero (z : ℝ × ℝ) : cycleBoost 0 z = z := by
  simp [cycleBoost]

theorem cycleBoost_add (s t : ℝ) (z : ℝ × ℝ) :
    cycleBoost (s + t) z = cycleBoost t (cycleBoost s z) := by
  simp only [cycleBoost, Real.cosh_add, Real.sinh_add]
  congr 1 <;> ring

/-- Each point of the positive-energy mass-two shell is observed at a unique tilt. -/
theorem cycleShell_parametrizes (n : ℕ) (hn : 3 ≤ n) (x : ZMod n) (z : ℝ × ℝ) :
    (∃! η : ℝ, cycleShell n η x = z) ↔ 0 < z.1 ∧ cycleMinkowskiSquare z = 4 := by
  constructor
  · rintro ⟨η, rfl, _⟩
    exact cycleShell_minkowski n hn η x
  · rintro ⟨hE, hmass⟩
    change z.1 ^ 2 - z.2 ^ 2 = 4 at hmass
    have hplus : 0 < z.1 + z.2 := by
      by_contra! h
      have hp : 0 ≤ -(z.1 + z.2) * (z.1 - z.2) := by
        exact mul_nonneg (by linarith only [h]) (by linarith only [hE, h])
      nlinarith only [hp, hmass]
    have hequiv : Real.exp (Real.log ((z.1 + z.2) / 2)) = (z.1 + z.2) / 2 :=
      Real.exp_log (half_pos hplus)
    have hinv : Real.exp (-Real.log ((z.1 + z.2) / 2)) = (z.1 - z.2) / 2 := by
      rw [Real.exp_neg, hequiv]
      field_simp [hplus.ne']
      nlinarith only [hmass]
    refine ⟨Real.log ((z.1 + z.2) / 2), ?_, ?_⟩
    · change cycleShell n (Real.log ((z.1 + z.2) / 2)) x = z
      rw [cycleShell_eq n hn, hequiv, hinv]
      apply Prod.ext <;> dsimp <;> ring
    · intro η hη
      change cycleShell n η x = z at hη
      rw [cycleShell_eq n hn] at hη
      have h1 := congrArg Prod.fst hη
      have h2 := congrArg Prod.snd hη
      change Real.exp η + Real.exp (-η) = z.1 at h1
      change Real.exp η - Real.exp (-η) = z.2 at h2
      apply Real.exp_injective
      rw [hequiv]
      linarith only [h1, h2]

end

end MarkovScattering.Spacetime

end


