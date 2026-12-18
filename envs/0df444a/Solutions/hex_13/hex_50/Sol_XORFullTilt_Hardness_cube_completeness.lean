-- Prove2me | solution 1 for XORFullTilt.Hardness.cube_completeness
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:45:47.292287+00:00
-- url     : https://prove2.me/submissions/33a6e506-e2da-42b4-a1c0-b3ca222d77a4

import Mathlib
import Definitions.hex_a2.hex_94.Def_XORFullTilt_Hardness_TiltedGame
import Theorems.hex_d2.hex_32.Thm_XORFullTilt_Hardness_quantum_cubes

open Matrix Kronecker

namespace CCaux

open XORFullTilt.Hardness
open scoped MatrixOrder ComplexOrder

variable {d e : ℕ}

/-! ### Born weights -/

lemma born_add_left (ψ : State d e) (P₁ P₂ : Matrix (Fin d) (Fin d) ℂ)
    (Q : Matrix (Fin e) (Fin e) ℂ) : born ψ (P₁ + P₂) Q = born ψ P₁ Q + born ψ P₂ Q := by
  simp only [born, Matrix.add_kronecker, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

lemma born_add_right (ψ : State d e) (P : Matrix (Fin d) (Fin d) ℂ)
    (Q₁ Q₂ : Matrix (Fin e) (Fin e) ℂ) : born ψ P (Q₁ + Q₂) = born ψ P Q₁ + born ψ P Q₂ := by
  simp only [born, Matrix.kronecker_add, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

lemma born_zero_left (ψ : State d e) (Q : Matrix (Fin e) (Fin e) ℂ) : born ψ 0 Q = 0 := by
  simp [born]

lemma born_zero_right (ψ : State d e) (P : Matrix (Fin d) (Fin d) ℂ) : born ψ P 0 = 0 := by
  simp [born]

lemma born_sum_left (ψ : State d e) {ι : Type} (s : Finset ι)
    (A : ι → Matrix (Fin d) (Fin d) ℂ) (Q : Matrix (Fin e) (Fin e) ℂ) :
    born ψ (∑ i ∈ s, A i) Q = ∑ i ∈ s, born ψ (A i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [born_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, born_add_left, Finset.sum_insert ha, ih]

lemma born_ite_left (ψ : State d e) (c : Prop) [Decidable c] (A : Matrix (Fin d) (Fin d) ℂ)
    (Q : Matrix (Fin e) (Fin e) ℂ) :
    born ψ (if c then A else 0) Q = if c then born ψ A Q else 0 := by
  split_ifs <;> simp [born_zero_left]

lemma born_one_one (ψ : State d e) : born ψ 1 1 = 1 := by
  simp only [born, Matrix.one_kronecker_one, Matrix.one_mulVec]
  have h := ψ.unit
  have : star ψ.vec ⬝ᵥ ψ.vec = ((∑ i, Complex.normSq (ψ.vec i) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  rw [this, h]; simp

lemma born_nonneg (ψ : State d e) {P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin e) (Fin e) ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ born ψ P Q := by
  have h := (hP.kronecker hQ).dotProduct_mulVec_nonneg ψ.vec
  exact (Complex.nonneg_iff.mp h).1

lemma born_swap (ψ : State d e) (P : Matrix (Fin e) (Fin e) ℂ) (Q : Matrix (Fin d) (Fin d) ℂ) :
    born ψ.swap P Q = born ψ Q P := by
  unfold born State.swap
  simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Pi.star_apply, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  ring

lemma effect_psd {A : Type} [Fintype A] (P : Measurement A d) (a : A) :
    (effect P a).PosSemidef := by
  have h : (0 : Matrix (Fin d) (Fin d) ℂ) ≤ (P.mats a).val := P.nonneg a
  exact Matrix.nonneg_iff_posSemidef.mp h

lemma effect_sum {A : Type} [Fintype A] (P : Measurement A d) : ∑ a, effect P a = 1 := by
  have h := congrArg Subtype.val P.normalized
  simpa [effect, AddSubgroup.val_finsetSum] using h

lemma effect_sum_bool (P : Measurement Bool d) : effect P true + effect P false = 1 := by
  have h := effect_sum P
  simpa [Fintype.sum_bool] using h

/-- Distinct outcomes of a PVM are orthogonal. -/
lemma pvm_orth {A : Type} [Fintype A] [DecidableEq A] (Pi : Measurement A d) (hPi : IsPVM Pi)
    (s t : A) (hst : t ≠ s) : effect Pi t * effect Pi s = 0 := by
  have hherm : ∀ u, (effect Pi u)ᴴ = effect Pi u := fun u => (effect_psd Pi u).isHermitian.eq
  have hsum := effect_sum Pi
  have h1 : effect Pi s = ∑ u, effect Pi s * effect Pi u * effect Pi s := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, Matrix.mul_one, hPi s]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), hPi s, hPi s] at h1
  have h2 : ∑ u ∈ Finset.univ.erase s, effect Pi s * effect Pi u * effect Pi s = 0 := by
    have := h1; rw [left_eq_add] at this; exact this
  have h3 : ∀ u, effect Pi s * effect Pi u * effect Pi s =
      (effect Pi u * effect Pi s)ᴴ * (effect Pi u * effect Pi s) := by
    intro u
    rw [Matrix.conjTranspose_mul, hherm, hherm]
    rw [show effect Pi s * effect Pi u * (effect Pi u * effect Pi s) =
      effect Pi s * (effect Pi u * effect Pi u) * effect Pi s by simp only [Matrix.mul_assoc],
      hPi u]
  simp only [h3] at h2
  have h4 := congrArg Matrix.trace h2
  rw [Matrix.trace_sum, Matrix.trace_zero] at h4
  have hnn : ∀ u ∈ Finset.univ.erase s,
      (0 : ℂ) ≤ ((effect Pi u * effect Pi s)ᴴ * (effect Pi u * effect Pi s)).trace :=
    fun u _ => (posSemidef_conjTranspose_mul_self _).trace_nonneg
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h4 t
    (Finset.mem_erase.2 ⟨hst, Finset.mem_univ t⟩)
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 h5


/-! ### Bob's measurements built from `Π` -/

/-- Bob's answer at odd vertex `y` after observing the triple `t` of `Π`: for an even triple, the
optimal response to the assignment `(0, t₀, t₁, t₂)` of the even vertices (the constant `1` for
the zero assignment, the assignment itself otherwise); for an odd triple, the bottom-row answer. -/
def hAns (t : Triple) (y : Fin 4) : Bool :=
  if parity t = false then
    (if t 0 = false ∧ t 1 = false ∧ t 2 = false then true else ![false, t 0, t 1, t 2] y)
  else decide ((0 : Fin 4) ≠ y)

/-- `Q^y_b = Σ_{t : h(t,y) = b} Π_t`. -/
noncomputable def Qmeas (Pi : Measurement Triple d) (y : Fin 4) : Measurement Bool d where
  mats b := ∑ t, if hAns t y = b then Pi.mats t else 0
  nonneg b := Finset.sum_nonneg fun t _ => by
    split_ifs
    · exact Pi.nonneg t
    · exact le_rfl
  normalized := by
    rw [Finset.sum_comm]
    have : ∀ t, (∑ b, if hAns t y = b then Pi.mats t else 0) = Pi.mats t := by
      intro t; cases hAns t y <;> simp
    simp only [this]
    exact Pi.normalized

lemma effect_Q (Pi : Measurement Triple d) (y : Fin 4) (b : Bool) :
    effect (Qmeas Pi y) b = ∑ t, if hAns t y = b then effect Pi t else 0 := by
  unfold effect Qmeas
  simp only [AddSubgroup.val_finsetSum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> rfl

lemma Q_pvm (Pi : Measurement Triple d) (hPi : IsPVM Pi) (y : Fin 4) : IsPVM (Qmeas Pi y) := by
  intro b
  rw [effect_Q, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single t]
  · split_ifs
    · exact hPi t
    · simp
  · intro s _ hst
    split_ifs
    · exact pvm_orth Pi hPi s t (Ne.symm hst)
    · simp
    · simp
    · simp
  · simp


/-! ### The value, triple by triple -/

lemma effect_zero (b : Bool) : effect (zeroMeasurement e) b = if b then 0 else 1 := by
  cases b <;> rfl

lemma ext0 (P : Fin 3 → Measurement Bool e) : extendMeasurements P 0 = zeroMeasurement e := by
  simp [extendMeasurements]

lemma ext1 (P : Fin 3 → Measurement Bool e) : extendMeasurements P 1 = P 0 := by
  simp [extendMeasurements]

lemma ext2 (P : Fin 3 → Measurement Bool e) : extendMeasurements P 2 = P 1 := by
  simp [extendMeasurements]

lemma ext3 (P : Fin 3 → Measurement Bool e) : extendMeasurements P 3 = P 2 := by
  simp [extendMeasurements]

lemma triple_eq (t : Triple) : t = ![t 0, t 1, t 2] := by
  funext i; fin_cases i <;> rfl

lemma tD (x y : Fin 4) (a b : Bool) :
    tiltedCube.game.D x y a b = decide ((if x = 0 then b else (a ^^ b)) = decide (x ≠ y)) := rfl

/-- The contribution of the outcome `t` of `Π` (times `16`). -/
lemma per_t (ψ : State d e) (P : Fin 3 → Measurement Bool e) (Pi : Measurement Triple d)
    (t : Triple) :
    ∑ x, ∑ y, ∑ a, (if tiltedCube.game.D x y a (hAns t y) then (1 : ℝ) else 0) *
        born ψ (effect Pi t) (effect (extendMeasurements P x) a) =
      6 * born ψ (effect Pi t) 1 +
        (if parity t = false then
          2 * (born ψ (effect Pi t) (effect (P 0) (t 0)) +
            born ψ (effect Pi t) (effect (P 1) (t 1)) + born ψ (effect Pi t) (effect (P 2) (t 2)))
        else 4 * born ψ (effect Pi t) 1) := by
  have hu : ∀ u, born ψ (effect Pi t) (effect (P u) true) +
      born ψ (effect Pi t) (effect (P u) false) = born ψ (effect Pi t) 1 := by
    intro u; rw [← born_add_right, effect_sum_bool]
  have hu0 := hu 0
  have hu1 := hu 1
  have hu2 := hu 2
  simp only [Fin.sum_univ_four, Fintype.sum_bool, tD, ext0, ext1, ext2, ext3, effect_zero,
    if_true, Bool.false_eq_true, if_false, born_zero_right]
  rw [triple_eq t] at hu0 hu1 hu2 ⊢
  generalize t 0 = t0 at *
  generalize t 1 = t1 at *
  generalize t 2 = t2 at *
  cases t0 <;> cases t1 <;> cases t2 <;>
    simp [hAns, parity] at hu0 hu1 hu2 ⊢ <;> linarith


/-- The value of the assembled strategy, as a sum over the outcomes of `Π`. -/
lemma value_sum (ψ : State d e) (P : Fin 3 → Measurement Bool e) (Pi : Measurement Triple d) :
    strategyValue tiltedCube.game
        { state := ψ.swap, alice := extendMeasurements P, bob := Qmeas Pi } =
      (1 / 16) * ∑ t, ∑ x, ∑ y, ∑ a,
        (if tiltedCube.game.D x y a (hAns t y) then (1 : ℝ) else 0) *
          born ψ (effect Pi t) (effect (extendMeasurements P x) a) := by
  have hμ : ∀ x y, tiltedCube.game.μ x y = 1 / 16 := fun _ _ => rfl
  unfold strategyValue
  simp only [hμ, born_swap, effect_Q, born_sum_left, born_ite_left]
  rw [Finset.mul_sum]
  have hb : ∀ x y a, ∑ b, (1 / 16 : ℝ) * (if tiltedCube.game.D x y a b then 1 else 0) *
      ∑ t, (if hAns t y = b then born ψ (effect Pi t) (effect (extendMeasurements P x) a) else 0) =
      ∑ t, (1 / 16 : ℝ) * ((if tiltedCube.game.D x y a (hAns t y) then 1 else 0) *
        born ψ (effect Pi t) (effect (extendMeasurements P x) a)) := by
    intro x y a
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    split_ifs <;> ring
  simp only [hb]
  set F : Triple → Fin 4 → Fin 4 → Bool → ℝ := fun t x y a =>
    (1 / 16 : ℝ) * ((if tiltedCube.game.D x y a (hAns t y) then 1 else 0) *
      born ψ (effect Pi t) (effect (extendMeasurements P x) a)) with hF
  calc ∑ x, ∑ y, ∑ a, ∑ t, F t x y a = ∑ x, ∑ y, ∑ t, ∑ a, F t x y a :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ x, ∑ t, ∑ y, ∑ a, F t x y a := Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ t, ∑ x, ∑ y, ∑ a, F t x y a := Finset.sum_comm
    _ = ∑ t, (1 / 16 : ℝ) * ∑ x, ∑ y, ∑ a,
          (if tiltedCube.game.D x y a (hAns t y) then 1 else 0) *
            born ψ (effect Pi t) (effect (extendMeasurements P x) a) := by
        simp only [hF, Finset.mul_sum]

end CCaux

open XORFullTilt.Hardness
open scoped MatrixOrder ComplexOrder

open CCaux in
/-- Lemma 4.7, p.27. The tensor swap resolves the source's reversed party labels;
    the input state and all three variable measurements are retained;
    the conclusion is `3ε/8`-optimality against the actual quantum value. -/
theorem solution {d e : ℕ} (ψ : State d e)
    (P : Fin 3 → Measurement Bool e) (Pi : Measurement Triple d)
    (hP : ∀ u, IsPVM (P u)) (hPi : IsPVM Pi) (ε : NNReal)
    (hnear : relationScore ψ Pi P ≥ 1-(ε : ℝ)) :
    ∃ Q : Fin 4 → Measurement Bool d, (∀ y, IsPVM (Q y)) ∧
      strategyValue tiltedCube.game
        { state := ψ.swap, alice := extendMeasurements P, bob := Q } ≥
          quantumValue tiltedCube.game - 3*(ε : ℝ)/8 := by
  refine ⟨Qmeas Pi, fun y => Q_pvm Pi hPi y, ?_⟩
  rw [quantum_cubes.1, value_sum]
  simp only [per_t]
  set B : Triple → ℝ := fun t => born ψ (effect Pi t) 1 with hBdef
  set sc : Triple → ℝ := fun t => born ψ (effect Pi t) (effect (P 0) (t 0)) +
    born ψ (effect Pi t) (effect (P 1) (t 1)) + born ψ (effect Pi t) (effect (P 2) (t 2))
    with hsc
  have hB : ∑ t, B t = 1 := by
    simp only [hBdef]
    rw [← born_sum_left, effect_sum Pi, born_one_one]
  have hBnn : ∀ t, 0 ≤ B t := fun t => born_nonneg ψ (effect_psd Pi t) PosSemidef.one
  have hscore : relationScore ψ Pi P = (1 / 3) * ∑ t, (if parity t = false then sc t else 0) := by
    unfold relationScore
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs
    · simp only [hsc, born_add_right]
    · rfl
  have hle : ∀ t, (if parity t = false then sc t else 0) * 2 ≤
      (if parity t = false then 2 * sc t else 4 * B t) := by
    intro t
    split_ifs
    · linarith
    · linarith [hBnn t]
  have hsum : ∑ t, (6 * B t + (if parity t = false then 2 * sc t else 4 * B t)) ≥
      6 + 2 * ∑ t, (if parity t = false then sc t else 0) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hB]
    have := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hle t
    rw [← Finset.sum_mul] at this
    linarith
  rw [hscore] at hnear
  have hε : (0 : ℝ) ≤ ε := ε.2
  linarith
