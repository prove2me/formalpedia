-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P85.synthesisRings_equal
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:56:20.909129+00:00
-- url     : https://prove2.me/submissions/116cc721-0974-4076-9690-97e660950b19

import Definitions.hex_d2.hex_ff.Def_QAlgorithms_Papers_Independent_Intakethird100_P85
noncomputable section

namespace DyadicCyclotomicProof

open QAlgorithms.Papers.Independent.Gap48.P10

open QAlgorithms.Papers.Independent.Support21.P13

open scoped Classical BigOperators Pointwise

local notation "s2" => ((Real.sqrt 2 : ℝ) : ℂ)

lemma s2inv_syn : s2⁻¹ ∈ synthesisRing := Subring.subset_closure (by simp)
lemma I_syn : Complex.I ∈ synthesisRing := Subring.subset_closure (by simp)

lemma om_syn : QAlgorithms.gateT true true ∈ synthesisRing := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : s2 ≠ 0 := by
    have : Real.sqrt 2 ≠ 0 := by positivity
    exact_mod_cast this
  have h : Complex.I * Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have : QAlgorithms.gateT true true = (1 + Complex.I) * s2⁻¹ := by
    simp only [QAlgorithms.gateT, Matrix.diagonal_apply_eq, if_true]
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    field_simp
    apply Complex.ext <;> simp <;> nlinarith [hs]
  rw [this]; exact mul_mem (add_mem (one_mem _) I_syn) s2inv_syn



def g73p_w : ℂ := QAlgorithms.gateT true true

theorem g73p_w_eq : g73p_w =
    ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  have : g73p_w = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    simp [g73p_w, QAlgorithms.gateT]; ring_nf
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]

theorem g73p_s2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; simp

theorem g73p_w2 : g73p_w ^ 2 = Complex.I := by
  rw [g73p_w_eq]; push_cast
  linear_combination ((1 + 2 * Complex.I + Complex.I ^ 2) / 4) * g73p_s2 + (1/2) * Complex.I_sq

theorem g73p_w4 : g73p_w ^ 4 = -1 := by
  rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, g73p_w2, Complex.I_sq]

theorem g73p_sqrt2 : ((Real.sqrt 2 : ℝ) : ℂ) =
    g73p_w - g73p_w ^ 3 := by
  have h3 : g73p_w ^ 3 = g73p_w * Complex.I := by
    rw [← g73p_w2]; ring
  rw [h3, g73p_w_eq]; push_cast
  linear_combination ((Real.sqrt 2 : ℂ) / 2) * Complex.I_sq

theorem g73p_r : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
    (g73p_w - g73p_w ^ 3) / 2 := by
  rw [← g73p_sqrt2]
  have h : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    have := g73p_s2; intro h0; rw [h0] at this; norm_num at this
  push_cast; field_simp; linear_combination (-1) * g73p_s2

theorem g73p_p4 : g73p_w ^ 4 = -1 := by
  linear_combination ((1) * g73p_w ^ 0) * g73p_w4

theorem g73p_p5 : g73p_w ^ 5 = -g73p_w := by
  linear_combination ((1) * g73p_w ^ 1) * g73p_w4

theorem g73p_p6 : g73p_w ^ 6 = -g73p_w ^ 2 := by
  linear_combination ((1) * g73p_w ^ 2) * g73p_w4

theorem g73p_ocv (a : Fin 4 → ℤ) : omegaCoordinatesValue a =
    (a 0 : ℂ) * g73p_w ^ 3 + (a 1 : ℂ) * g73p_w ^ 2 + (a 2 : ℂ) * g73p_w + (a 3 : ℂ) := rfl

theorem g73p_zadd {x y : ℂ} (hx : InZomega x) (hy : InZomega y) : InZomega (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  refine ⟨a + b, ?_⟩; simp only [g73p_ocv, Pi.add_apply]; push_cast; ring

theorem g73p_zneg {x : ℂ} (hx : InZomega x) : InZomega (-x) := by
  obtain ⟨a, rfl⟩ := hx
  refine ⟨-a, ?_⟩; simp only [g73p_ocv, Pi.neg_apply]; push_cast; ring

theorem g73p_zmul {x y : ℂ} (hx : InZomega x) (hy : InZomega y) : InZomega (x * y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  refine ⟨![a 3 * b 0 + a 2 * b 1 + a 1 * b 2 + a 0 * b 3,
    a 3 * b 1 + a 2 * b 2 + a 1 * b 3 - a 0 * b 0,
    a 3 * b 2 + a 2 * b 3 - (a 1 * b 0 + a 0 * b 1),
    a 3 * b 3 - (a 2 * b 0 + a 1 * b 1 + a 0 * b 2)], ?_⟩
  simp only [g73p_ocv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  ring_nf
  try simp only [g73p_p4, g73p_p5, g73p_p6]
  ring_nf

theorem g73p_zint (n : ℤ) : InZomega (n : ℂ) := ⟨![0, 0, 0, n], by
  simp [g73p_ocv]⟩

theorem g73p_zw : InZomega g73p_w := ⟨![0, 0, 1, 0], by simp [g73p_ocv]⟩

theorem g73p_zI : InZomega Complex.I := ⟨![0, 1, 0, 0], by simp [g73p_ocv, g73p_w2]⟩

theorem g73p_dz {x : ℂ} (hx : InZomega x) : InDomega x := ⟨0, by simpa using hx⟩

theorem g73p_d2 (k : ℕ) : InZomega ((2 : ℂ) ^ k) := by
  have := g73p_zint (2 ^ k); push_cast at this; exact this

theorem g73p_dadd {x y : ℂ} (hx : InDomega x) (hy : InDomega y) : InDomega (x + y) := by
  obtain ⟨k, hk⟩ := hx; obtain ⟨l, hl⟩ := hy
  refine ⟨k + l, ?_⟩
  have : (2 : ℂ) ^ (k + l) * (x + y) = (2 : ℂ) ^ l * ((2 : ℂ) ^ k * x) + (2 : ℂ) ^ k * ((2 : ℂ) ^ l * y) := by
    ring
  rw [this]; exact g73p_zadd (g73p_zmul (g73p_d2 l) hk) (g73p_zmul (g73p_d2 k) hl)

theorem g73p_dmul {x y : ℂ} (hx : InDomega x) (hy : InDomega y) : InDomega (x * y) := by
  obtain ⟨k, hk⟩ := hx; obtain ⟨l, hl⟩ := hy
  refine ⟨k + l, ?_⟩
  have : (2 : ℂ) ^ (k + l) * (x * y) = ((2 : ℂ) ^ k * x) * ((2 : ℂ) ^ l * y) := by ring
  rw [this]; exact g73p_zmul hk hl

theorem g73p_dneg {x : ℂ} (hx : InDomega x) : InDomega (-x) := by
  obtain ⟨k, hk⟩ := hx
  exact ⟨k, by rw [mul_neg]; exact g73p_zneg hk⟩

theorem g73p_dr : InDomega ((g73p_w - g73p_w ^ 3) / 2) := by
  refine ⟨1, ?_⟩
  have : (2 : ℂ) ^ 1 * ((g73p_w - g73p_w ^ 3) / 2) = g73p_w + -(g73p_w ^ 2 * g73p_w) := by ring
  rw [this]
  exact g73p_zadd g73p_zw (g73p_zneg (g73p_zmul (by rw [g73p_w2]; exact g73p_zI) g73p_zw))

theorem g73p_D0 : InDomega 0 := g73p_dz (by simpa using g73p_zint 0)

theorem g73p_D1 : InDomega 1 := g73p_dz (by simpa using g73p_zint 1)

end DyadicCyclotomicProof

end

open DyadicCyclotomicProof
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

/-- Remark 1, PDF p.2: equality of the two synthesis rings, as actual subsets of C. -/
theorem _root_.solution : {z : ℂ | InDomega z} = (synthesisRing : Set ℂ) := by
  ext z
  constructor
  · intro h
    obtain ⟨k, a, ha⟩ := h
    have hw : g73p_w ∈ synthesisRing := om_syn
    have hm : (2 : ℂ) ^ k * z ∈ synthesisRing := by
      rw [← ha, g73p_ocv]
      exact add_mem (add_mem (add_mem (mul_mem (intCast_mem synthesisRing _) (pow_mem hw 3))
        (mul_mem (intCast_mem synthesisRing _) (pow_mem hw 2)))
        (mul_mem (intCast_mem synthesisRing _) hw)) (intCast_mem synthesisRing _)
    have htwo : (2 : ℂ)⁻¹ ∈ synthesisRing := by
      rw [← g73p_s2, ← inv_pow]
      exact pow_mem s2inv_syn 2
    have hc := mul_mem (pow_mem htwo k) hm
    rwa [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k (by norm_num : (2 : ℂ) ≠ 0)), one_mul] at hc
  · intro hz
    change InDomega z
    induction hz using Subring.closure_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · rw [← Complex.ofReal_inv, g73p_r]
        exact g73p_dr
      · simp only [Set.mem_singleton_iff] at hx
        subst x
        exact g73p_dz g73p_zI
    | zero => exact g73p_D0
    | one => exact g73p_D1
    | add x y _ _ hx hy => exact g73p_dadd hx hy
    | mul x y _ _ hx hy => exact g73p_dmul hx hy
    | neg x _ hx => exact g73p_dneg hx

end QAlgorithms.Papers.Independent.Intakethird100.P85

end
