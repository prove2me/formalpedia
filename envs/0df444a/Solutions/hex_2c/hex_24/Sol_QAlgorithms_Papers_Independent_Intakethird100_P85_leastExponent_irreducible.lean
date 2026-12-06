-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P85.leastExponent_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:15:02.942659+00:00
-- url     : https://prove2.me/submissions/d85287ec-4ba0-4410-a3e4-7bcc0812439b

import Theorems.hex_d3.hex_74.Thm_QAlgorithms_Papers_Independent_Intakethird100_P85_residue_divisibility
import Definitions.hex_d2.hex_ff.Def_QAlgorithms_Papers_Independent_Intakethird100_P85
noncomputable section

namespace ScalarDenominatorProof

open QAlgorithms.Papers.Independent.Gap48.P10

open scoped Classical BigOperators

local notation "ω" => QAlgorithms.gateT true true

lemma s2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma s2mul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)

lemma omega_eq : Complex.exp (Complex.I * Real.pi / 4) =
    ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ := by
  have : Complex.I * Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  apply Complex.ext <;> simp

lemma om_eq : QAlgorithms.gateT true true = ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ := by
  simp [QAlgorithms.gateT, omega_eq]

lemma om2 : (ω) ^ 2 = Complex.I := by
  rw [om_eq]; apply Complex.ext <;> simp [pow_two, s2mul] <;> ring_nf <;> rw [s2sq] <;> norm_num

lemma om4 : (ω) ^ 4 = -1 := by
  rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, om2, Complex.I_sq]

def mulc (a b : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0,
    a 1 * b 3 + a 2 * b 2 + a 3 * b 1 - a 0 * b 0,
    a 2 * b 3 + a 3 * b 2 - a 0 * b 1 - a 1 * b 0,
    a 3 * b 3 - a 0 * b 2 - a 1 * b 1 - a 2 * b 0]

lemma ocv_mul (a b : Fin 4 → ℤ) :
    omegaCoordinatesValue a * omegaCoordinatesValue b = omegaCoordinatesValue (mulc a b) := by
  simp only [omegaCoordinatesValue, mulc]
  simp
  linear_combination ((a 0 : ℂ) * b 0 * (ω) ^ 2 + ((a 0 : ℂ) * b 1 + a 1 * b 0) * (ω) +
    ((a 0 : ℂ) * b 2 + a 1 * b 1 + a 2 * b 0)) * om4

lemma Zw_mul {x y : ℂ} (hx : InZomega x) (hy : InZomega y) : InZomega (x * y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨mulc a b, (ocv_mul a b).symm⟩

lemma ocv_s2 : omegaCoordinatesValue ![-1, 0, 1, 0] = ((Real.sqrt 2 : ℝ) : ℂ) := by
  simp [omegaCoordinatesValue]
  rw [pow_succ, om2, om_eq]; apply Complex.ext <;> simp <;> ring

lemma Zw_s2 : InZomega ((Real.sqrt 2 : ℝ) : ℂ) := ⟨_, ocv_s2⟩

end ScalarDenominatorProof

end

open ScalarDenominatorProof
noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P85

open scoped Classical BigOperators

open QAlgorithms

open QAlgorithms.Papers.Independent.Gap48.P10
  (InZomega InDomega Residue bits residue residueMultiply Reducible)

open QAlgorithms.Papers.Independent.Support21.P13
  (synthesisRing integralRing coordinateValue HTLetter htWordMatrix EntriesInRing cliffordTLibrary)

local notation "omega" => QAlgorithms.gateT true true

local notation "sqrtTwo" => ((Real.sqrt 2 : ℝ) : ℂ)

/-- Corollary 1, PDF p.3: positive valid k is least iff its residue is irreducible. -/
theorem _root_.solution (t : ℂ) (ring : InDomega t) (k : ℕ)
    (positive : 0 < k) (valid : ScalarExponent t k) :
    LeastScalarExponent t k ↔ ¬ Reducible (kResidue t k) := by
  cases k with
  | zero => omega
  | succ k =>
    have hn : sqrtTwo ≠ 0 := by exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)))
    have he : sqrtTwo ^ (k+1) * t / sqrtTwo = sqrtTwo ^ k * t := by rw [pow_succ]; field_simp
    have div := (residue_divisibility (sqrtTwo^(k+1)*t) valid).2
    rw [he] at div
    have next (i : ℕ) (hi : ScalarExponent t i) : ScalarExponent t (i+1) := by
      unfold ScalarExponent at *
      rw [pow_succ']
      rw [mul_assoc]
      exact Zw_mul Zw_s2 hi
    constructor
    · rintro ⟨_,least⟩ hr
      have h := least k (div.mpr hr)
      omega
    · intro hr
      refine ⟨valid,?_⟩
      intro l hl
      by_contra! h
      have hlk : l ≤ k := by omega
      have hk : ScalarExponent t k := Nat.le_induction (P := fun i _ => ScalarExponent t i) hl (fun i _ hi => next i hi) k hlk
      exact hr (div.mp hk)

end QAlgorithms.Papers.Independent.Intakethird100.P85

end
