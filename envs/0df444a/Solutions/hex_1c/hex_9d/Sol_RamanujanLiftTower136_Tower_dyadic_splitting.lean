-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.dyadic_splitting
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:09:28.59482+00:00
-- url     : https://prove2.me/submissions/87df8e2f-1ef1-4bd6-bf57-d22af6e4cd72

import Mathlib
import Definitions.hex_00.hex_90.Def_RamanujanLiftTower136_Tower_Graphs
import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra

lemma F_inv_nat (k : ℕ) (hk : k ≠ 0) : ((k : F))⁻¹ = ⟨1/k, 0⟩ := by
  apply inv_eq_of_mul_eq_one_right
  ext <;> simp; field_simp

lemma omega_eq : omega = ⟨1/2, 1/2⟩ := by
  unfold omega r; rw [div_eq_mul_inv]
  have := F_inv_nat 2 (by norm_num); push_cast at this; rw [this]
  ext <;> simp

lemma fc_eq (m : Fin 8 → ℤ) : fromCoordinates m =
   ⟨⟨m 0 + m 1/2 + 5*m 4/4 + 11*m 5/4 - 17*m 7/4, m 1/2 + m 4/4 + 3*m 5/4 - m 6/2 - m 7/4⟩,
    ⟨5*m 2/2 + 11*m 3/2 + m 6/2 + m 7/4, m 2/2 + 3*m 3/2 + m 7/4⟩,
    ⟨5*m 4/4 + 11*m 5/4 + 17*m 7/12, m 4/4 + 3*m 5/4 + m 6/6 + m 7/12⟩,
    ⟨m 6/6 + m 7/12, m 7/12⟩⟩ := by
  have h6 : (1/6 : F) = ⟨1/6, 0⟩ := by
    have := F_inv_nat 6 (by norm_num); push_cast at this; rw [one_div, this]
  have h2 : (1/2 : F) = ⟨1/2, 0⟩ := by
    have := F_inv_nat 2 (by norm_num); push_cast at this; rw [one_div, this]
  simp only [fromCoordinates, Fin.sum_univ_eight, integerBasis, eta, omega_eq, qu, qv, h6, h2,
    scalar, r, qi, qj, qk]
  ext <;> simp <;> ring


end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical Polynomial

lemma selectedRoot_spec {P : ℤ_[2] → Prop} (h : ∃ x, P x) : P (selectedRoot P) := by
  unfold selectedRoot; rw [dif_pos h]; exact h.choose_spec

lemma norm_odd_Zp (k : ℤ) (hk : ¬ (2:ℤ) ∣ k) : ‖(k : ℤ_[2])‖ = 1 := by
  apply le_antisymm (PadicInt.norm_le_one _)
  apply not_lt.1; rw [PadicInt.norm_int_lt_one_iff_dvd]; exact_mod_cast hk

lemma norm_two_Zp : ‖(2 : ℤ_[2])‖ = 1/2 := by
  have := PadicInt.norm_p (p := 2); push_cast at this; rw [this]; norm_num

lemma mem_span_two_of_norm {z : ℤ_[2]} (h : ‖z‖ < 1) : z ∈ Ideal.span {(2 : ℤ_[2])} := by
  rw [Ideal.mem_span_singleton]; have := (PadicInt.norm_lt_one_iff_dvd z).1 h; exact_mod_cast this

lemma alpha_spec : alpha^2 + 3*alpha - 2 = 0 ∧ alpha ∈ Ideal.span {(2 : ℤ_[2])} := by
  unfold alpha
  apply selectedRoot_spec (P := fun x => x^2 + 3*x - 2 = 0 ∧ x ∈ Ideal.span {(2 : ℤ_[2])})
  have h3 : ‖(3 : ℤ_[2])‖ = 1 := by exact_mod_cast norm_odd_Zp 3 (by decide)
  have hn : ‖(X^2 + C 3 * X - C 2 : ℤ_[2][X]).aeval (0:ℤ_[2])‖ <
      ‖(Polynomial.derivative (X^2 + C 3 * X - C 2 : ℤ_[2][X])).aeval (0:ℤ_[2])‖ ^ 2 := by
    simp [h3, norm_two_Zp]; norm_num
  obtain ⟨z, hz, hz2, -⟩ := hensels_lemma hn
  refine ⟨z, ?_, ?_⟩
  · simpa using hz
  · apply mem_span_two_of_norm; simpa [h3] using hz2

lemma zeta_spec : zeta^2 + zeta + 2 = 0 ∧ zeta ∈ Ideal.span {(2 : ℤ_[2])} := by
  unfold zeta
  apply selectedRoot_spec (P := fun x => x^2 + x + 2 = 0 ∧ x ∈ Ideal.span {(2 : ℤ_[2])})
  have hn : ‖(X^2 + X + C 2 : ℤ_[2][X]).aeval (0:ℤ_[2])‖ <
      ‖(Polynomial.derivative (X^2 + X + C 2 : ℤ_[2][X])).aeval (0:ℤ_[2])‖ ^ 2 := by
    simp [norm_two_Zp]; norm_num
  obtain ⟨z, hz, hz2, -⟩ := hensels_lemma hn
  refine ⟨z, ?_, ?_⟩
  · simpa using hz
  · apply mem_span_two_of_norm; simpa using hz2

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical

/-- Matrices with integral entries, even upper-right entry and unit determinant. -/
def GoodMat (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) (A B C E : ℤ_[2]) : Prop :=
  g 0 0 = A ∧ g 0 1 = 2*B ∧ g 1 0 = C ∧ g 1 1 = E ∧ IsUnit (A*E - 2*B*C)

lemma two_nonunit : ¬ IsUnit (2 : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff]
  have := PadicInt.norm_p (p := 2); push_cast at this; rw [this]; norm_num

lemma isUnit_of_sub_two_mul {x y : ℤ_[2]} (h : IsUnit (x - 2*y)) : IsUnit x := by
  by_contra hx
  have h1 : x ∈ IsLocalRing.maximalIdeal ℤ_[2] := hx
  have h2 : 2*y ∈ IsLocalRing.maximalIdeal ℤ_[2] :=
    Ideal.mul_mem_right _ _ (show (2:ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] from two_nonunit)
  exact (IsLocalRing.maximalIdeal ℤ_[2]).ne_top_iff_one.1 (Ideal.IsMaximal.ne_top inferInstance)
    (by have := Ideal.sub_mem _ h1 h2; exact (IsLocalRing.mem_maximalIdeal _).1 this h |>.elim)

lemma GoodMat.unitE {g A B C E} (h : GoodMat g A B C E) : IsUnit E := by
  have := isUnit_of_sub_two_mul (y := B*C) (by rw [← mul_assoc]; exact h.2.2.2.2)
  exact isUnit_of_mul_isUnit_right this

lemma GoodMat.unitA {g A B C E} (h : GoodMat g A B C E) : IsUnit A := by
  have := isUnit_of_sub_two_mul (y := B*C) (by rw [← mul_assoc]; exact h.2.2.2.2)
  exact isUnit_of_mul_isUnit_left this

lemma den_unit {C E : ℤ_[2]} (hE : IsUnit E) (t : ℤ_[2]) : IsUnit (2*C*t + E) := by
  have : IsUnit (2*C*t + E - 2*(C*t)) := by ring_nf; exact hE
  apply isUnit_of_sub_two_mul this

lemma coe_two_Zp : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by
  have := PadicInt.coe_natCast (p := 2) 2; exact_mod_cast this

lemma toPadicInt_of_norm (y : ℚ_[2]) (h : ‖y‖ ≤ 1) : ((toPadicInt y : ℤ_[2]) : ℚ_[2]) = y := by
  unfold toPadicInt; erw [dif_pos h]

lemma toPadicInt_coe (x : ℤ_[2]) : toPadicInt (x : ℚ_[2]) = x :=
  PadicInt.ext (toPadicInt_of_norm _ x.2)

/-- The fractional-linear value in `ℤ_[2]`. -/
lemma phi_spec {g A B C E} (h : GoodMat g A B C E) (t : ℤ_[2]) :
    phi g t * (2*C*t + E) = A*t + B := by
  obtain ⟨u, hu⟩ := den_unit h.unitE (C := C) t
  have key : ((g 0 0 * (t : ℚ_[2]) + g 0 1 / 2) / (2*g 1 0*(t : ℚ_[2]) + g 1 1)) =
      (((A*t + B) * (u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) := by
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1]
    have hu' : ((2*C*t+E : ℤ_[2]) : ℚ_[2]) = ((u : ℤ_[2]) : ℚ_[2]) := by rw [hu]
    have hne : ((u : ℤ_[2]) : ℚ_[2]) ≠ 0 := by
      intro h0; exact u.ne_zero (PadicInt.ext h0)
    have hinv : (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) = ((u : ℤ_[2]) : ℚ_[2])⁻¹ := by
      have h1 : ((u : ℤ_[2]) : ℚ_[2]) * (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) = 1 := by
        rw [← PadicInt.coe_mul, Units.mul_inv, PadicInt.coe_one]
      exact eq_inv_of_mul_eq_one_right h1
    push_cast [coe_two_Zp] at hu' ⊢
    rw [hinv, ← hu']
    field_simp
  unfold phi; rw [key, toPadicInt_coe, ← hu, mul_assoc, Units.inv_mul, mul_one]

lemma phi_sub {g A B C E} (h : GoodMat g A B C E) (t u : ℤ_[2]) :
    (phi g t - phi g u) * ((2*C*t + E) * (2*C*u + E)) = (A*E - 2*B*C) * (t - u) := by
  have h1 := phi_spec h t; have h2 := phi_spec h u
  linear_combination (2*C*u+E) * h1 - (2*C*t+E) * h2

lemma valuation_unit {u : ℤ_[2]} (hu : IsUnit u) : u.valuation = 0 := by
  obtain ⟨v, rfl⟩ := hu
  have h := PadicInt.valuation_mul (x := (v : ℤ_[2])) (y := ((v⁻¹ : ℤ_[2]ˣ) : ℤ_[2]))
    v.ne_zero (v⁻¹).ne_zero
  rw [Units.mul_inv, PadicInt.valuation_one] at h; omega

lemma phi_isometry {g A B C E} (h : GoodMat g A B C E) (t u : ℤ_[2]) (htu : t ≠ u) :
    phi g t ≠ phi g u ∧ (phi g t - phi g u).valuation = (t - u).valuation := by
  have hs := phi_sub h t u
  have hd : IsUnit ((2*C*t + E) * (2*C*u + E)) := (den_unit h.unitE t).mul (den_unit h.unitE u)
  have hdet := h.2.2.2.2
  have htu' : t - u ≠ 0 := sub_ne_zero.2 htu
  have hne : phi g t - phi g u ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hs
    exact (mul_ne_zero hdet.ne_zero htu') hs.symm
  refine ⟨sub_ne_zero.1 hne, ?_⟩
  have := congrArg PadicInt.valuation hs
  rw [PadicInt.valuation_mul hne hd.ne_zero, PadicInt.valuation_mul hdet.ne_zero htu',
    valuation_unit hd, valuation_unit hdet] at this
  omega

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical

lemma exists_half_alpha : ∃ a : ℤ_[2], alpha = 2*a := by
  have := alpha_spec.2; rw [Ideal.mem_span_singleton] at this; exact this
lemma exists_half_zeta : ∃ c : ℤ_[2], zeta = 2*c := by
  have := zeta_spec.2; rw [Ideal.mem_span_singleton] at this; exact this
noncomputable def aH : ℤ_[2] := exists_half_alpha.choose
noncomputable def cH : ℤ_[2] := exists_half_zeta.choose
lemma alpha_eq : alpha = 2*aH := exists_half_alpha.choose_spec
lemma zeta_eq : zeta = 2*cH := exists_half_zeta.choose_spec
lemma three_unit : IsUnit (3 : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff]; exact_mod_cast norm_odd_Zp 3 (by decide)
noncomputable def u3 : ℤ_[2] := ((three_unit.unit⁻¹ : ℤ_[2]ˣ) : ℤ_[2])
lemma u3_mul : 3 * u3 = 1 := by
  unfold u3; have := three_unit.unit.mul_inv; simpa using this
@[simp] lemma coe_ofNat_Zp (n : ℕ) [n.AtLeastTwo] :
    ((ofNat(n) : ℤ_[2]) : ℚ_[2]) = ofNat(n) := by
  rw [← Nat.cast_ofNat (R := ℤ_[2]), PadicInt.coe_natCast, Nat.cast_ofNat]
lemma coe_u3 : ((u3 : ℤ_[2]) : ℚ_[2]) = 1/3 := by
  have h := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) u3_mul
  simp at h
  rw [eq_div_iff (by norm_num)]; linear_combination h

lemma coe_alpha : ((alpha : ℤ_[2]) : ℚ_[2]) = 2 * (aH : ℚ_[2]) := by
  rw [alpha_eq]; push_cast [coe_two_Zp]; ring
lemma coe_zeta : ((zeta : ℤ_[2]) : ℚ_[2]) = 2 * (cH : ℚ_[2]) := by
  rw [zeta_eq]; push_cast [coe_two_Zp]; ring

section
variable (m : Fin 8 → ℤ)
noncomputable def G00 : ℤ_[2] := -(4*aH*cH*m 7 - 6*aH*m 1 + 6*aH*m 2 + 18*aH*m 3 - 6*aH*m 4 - 18*aH*m 5 + 4*aH*m 6 + 6*aH*m 7 + 2*cH*m 6 + 4*cH*m 7 - 3*m 0 - 6*m 1 + 12*m 2 + 30*m 3 - 12*m 4 - 30*m 5 + 5*m 6 + 14*m 7)*u3
noncomputable def G01h : ℤ_[2] := -(6*aH*cH*m 2 + 18*aH*cH*m 3 + 4*aH*cH*m 7 + 3*aH*m 2 + 9*aH*m 3 - 3*aH*m 4 - 9*aH*m 5 - 2*aH*m 6 + 12*cH*m 2 + 30*cH*m 3 + 2*cH*m 6 + 4*cH*m 7 + 6*m 2 + 15*m 3 - 6*m 4 - 15*m 5 - m 6 - 4*m 7)*u3
noncomputable def G10 : ℤ_[2] := -2*(6*aH*cH*m 2 + 18*aH*cH*m 3 + 2*aH*cH*m 7 + 3*aH*m 4 + 9*aH*m 5 + 2*aH*m 6 + 12*cH*m 2 + 30*cH*m 3 + cH*m 6 + 2*cH*m 7 + 6*m 4 + 15*m 5 + m 6 + 4*m 7)*u3
noncomputable def G11 : ℤ_[2] := (4*aH*cH*m 7 + 6*aH*m 1 + 6*aH*m 2 + 18*aH*m 3 - 8*aH*m 6 + 2*cH*m 6 + 4*cH*m 7 + 3*m 0 + 6*m 1 + 12*m 2 + 30*m 3 - 4*m 6 - 16*m 7)*u3
end

lemma psi_conj_fc (m : Fin 8 → ℤ) :
    psi (conjugate (fromCoordinates m)) 0 0 = G00 m ∧
    psi (conjugate (fromCoordinates m)) 0 1 = 2 * G01h m ∧
    psi (conjugate (fromCoordinates m)) 1 0 = G10 m ∧
    psi (conjugate (fromCoordinates m)) 1 1 = G11 m := by
  rw [fc_eq]
  simp only [psi, conjugate, embedDyadic, matI, matJ, G00, G01h, G10, G11]
  simp [Matrix.mul_apply, Fin.sum_univ_two, coe_alpha, coe_zeta, coe_u3, coe_two_Zp]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra

lemma r_dyadic_sq : (2*(alpha : ℚ_[2]) + 3)^2 = 17 := by
  have h := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) alpha_spec.1
  simp at h; linear_combination 4*h

lemma embed_add (x y : F) : embedDyadic (x + y) = embedDyadic x + embedDyadic y := by
  simp [embedDyadic]; ring
lemma embed_neg (x : F) : embedDyadic (-x) = -embedDyadic x := by
  simp [embedDyadic]; ring
lemma embed_mul (x y : F) : embedDyadic (x * y) = embedDyadic x * embedDyadic y := by
  simp [embedDyadic]; linear_combination (-(x.im : ℚ_[2])*(y.im : ℚ_[2])) * r_dyadic_sq
lemma embed_ofNat (n : ℕ) [n.AtLeastTwo] : embedDyadic (ofNat(n) : F) = ofNat(n) := by
  simp [embedDyadic, re_ofNat, im_ofNat]

lemma zeta_rel : (zeta : ℚ_[2])^2 + zeta + 2 = 0 := by
  have h := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) zeta_spec.1
  simpa using h

lemma det_psi (y : D) : Matrix.det (psi y) = embedDyadic (nrd y) := by
  have hn : embedDyadic (nrd y) = embedDyadic y.re ^ 2 + embedDyadic y.imI ^ 2 +
      3 * embedDyadic y.imJ ^ 2 + 3 * embedDyadic y.imK ^ 2 := by
    simp only [nrd, embed_add, embed_mul, pow_two, embed_ofNat]
  rw [hn, Matrix.det_fin_two]
  simp [psi, matI, matJ, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (-(embedDyadic y.imI)^2 - 3*(embedDyadic y.imK)^2) * zeta_rel

lemma psi_mul_conj (y : D) : psi y * psi (conjugate y) = embedDyadic (nrd y) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) := by
  have hn : embedDyadic (nrd y) = embedDyadic y.re ^ 2 + embedDyadic y.imI ^ 2 +
      3 * embedDyadic y.imJ ^ 2 + 3 * embedDyadic y.imK ^ 2 := by
    simp only [nrd, embed_add, embed_mul, pow_two, embed_ofNat]
  rw [hn]
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [psi, conjugate, embed_neg, matI, matJ, Matrix.mul_apply, Fin.sum_univ_two]
    first | ring1 | linear_combination (-(embedDyadic y.imI)^2 - 3*(embedDyadic y.imK)^2) * zeta_rel

lemma psi_neg (y : D) : psi (-y) = - psi y := by
  ext i j; simp [psi, embed_neg]; ring

lemma conj_conj (y : D) : conjugate (conjugate y) = y := by
  simp [conjugate]
lemma nrd_conj (y : D) : nrd (conjugate y) = nrd y := by
  simp [nrd, conjugate]

end RamanujanLiftTower136.Tower


namespace RamanujanLiftTower136.Tower
lemma norm_cover (s t : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ a b : ℤ, |(s - a)^2 + (s - a)*(t - b) - 4*(t - b)^2| < 1 := by
  rcases le_total s (1/2:ℚ) with hx0a | hx0b <;> rcases le_total t (1/2:ℚ) with hy0a | hy0b
  · rcases le_total s (1/4:ℚ) with hx1a | hx1b <;> rcases le_total t (1/4:ℚ) with hy1a | hy1b
    · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hs0), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hx1a), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy1a), mul_nonneg (sub_nonneg.2 hx1a) (sub_nonneg.2 hx1a), mul_nonneg (sub_nonneg.2 hx1a) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hx1a) (sub_nonneg.2 hy1a), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 hy1a), mul_nonneg (sub_nonneg.2 hy1a) (sub_nonneg.2 hy1a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · exact ⟨1, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hs0), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hx1a), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy1b), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hx1a) (sub_nonneg.2 hx1a), mul_nonneg (sub_nonneg.2 hx1a) (sub_nonneg.2 hy1b), mul_nonneg (sub_nonneg.2 hx1a) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy1b) (sub_nonneg.2 hy1b), mul_nonneg (sub_nonneg.2 hy1b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy0a) (sub_nonneg.2 hy0a), sq_nonneg (s - (1:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hx1b), mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hy1a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hy1a), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 hy1a), mul_nonneg (sub_nonneg.2 hy1a) (sub_nonneg.2 hy1a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hx1b), mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hy1b), mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hy1b), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy1b) (sub_nonneg.2 hy1b), mul_nonneg (sub_nonneg.2 hy1b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy0a) (sub_nonneg.2 hy0a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
  · rcases le_total s (1/4:ℚ) with hx2a | hx2b <;> rcases le_total t (3/4:ℚ) with hy2a | hy2b
    · rcases le_total s (1/8:ℚ) with hx3a | hx3b <;> rcases le_total t (5/8:ℚ) with hy3a | hy3b
      · exact ⟨-1, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hs0), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hx3a), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy3a), mul_nonneg (sub_nonneg.2 hx3a) (sub_nonneg.2 hx3a), mul_nonneg (sub_nonneg.2 hx3a) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx3a) (sub_nonneg.2 hy3a), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy3a), mul_nonneg (sub_nonneg.2 hy3a) (sub_nonneg.2 hy3a), sq_nonneg (s - (-1:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
      · exact ⟨-1, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hs0), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hx3a), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy3b), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hx3a) (sub_nonneg.2 hx3a), mul_nonneg (sub_nonneg.2 hx3a) (sub_nonneg.2 hy3b), mul_nonneg (sub_nonneg.2 hx3a) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hy3b) (sub_nonneg.2 hy3b), mul_nonneg (sub_nonneg.2 hy3b) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hy2a) (sub_nonneg.2 hy2a), sq_nonneg (s - (-1:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
      · exact ⟨-1, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hx3b), mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hx2a), mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hy3a), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hx2a), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hy3a), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy3a), mul_nonneg (sub_nonneg.2 hy3a) (sub_nonneg.2 hy3a), sq_nonneg (s - (-1:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
      · exact ⟨-1, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hx3b), mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hx2a), mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hy3b), mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hx2a), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hy3b), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hy3b) (sub_nonneg.2 hy3b), mul_nonneg (sub_nonneg.2 hy3b) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hy2a) (sub_nonneg.2 hy2a), sq_nonneg (s - (-1:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · exact ⟨0, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hs0), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hx2a), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy2b), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hx2a), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hy2b), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hy2b) (sub_nonneg.2 hy2b), mul_nonneg (sub_nonneg.2 hy2b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 ht1), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
    · exact ⟨1, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hx2b), mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hy2a) (sub_nonneg.2 hy2a), sq_nonneg (s - (1:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
    · exact ⟨0, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hx2b), mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hy2b), mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hy2b), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hy2b) (sub_nonneg.2 hy2b), mul_nonneg (sub_nonneg.2 hy2b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 ht1), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
  · rcases le_total s (3/4:ℚ) with hx4a | hx4b <;> rcases le_total t (1/4:ℚ) with hy4a | hy4b
    · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx0b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx4a), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hy4a), mul_nonneg (sub_nonneg.2 hx4a) (sub_nonneg.2 hx4a), mul_nonneg (sub_nonneg.2 hx4a) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hx4a) (sub_nonneg.2 hy4a), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 hy4a), mul_nonneg (sub_nonneg.2 hy4a) (sub_nonneg.2 hy4a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx0b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx4a), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hx4a) (sub_nonneg.2 hx4a), mul_nonneg (sub_nonneg.2 hx4a) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hx4a) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy4b) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hy4b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy0a) (sub_nonneg.2 hy0a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · exact ⟨1, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hx4b), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hy4a), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy4a), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 hy4a), mul_nonneg (sub_nonneg.2 hy4a) (sub_nonneg.2 hy4a), sq_nonneg (s - (1:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · rcases le_total s (7/8:ℚ) with hx5a | hx5b <;> rcases le_total t (3/8:ℚ) with hy5a | hy5b
      · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hx4b), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hx5a), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hy5a), mul_nonneg (sub_nonneg.2 hx5a) (sub_nonneg.2 hx5a), mul_nonneg (sub_nonneg.2 hx5a) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hx5a) (sub_nonneg.2 hy5a), mul_nonneg (sub_nonneg.2 hy4b) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hy4b) (sub_nonneg.2 hy5a), mul_nonneg (sub_nonneg.2 hy5a) (sub_nonneg.2 hy5a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
      · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hx4b), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hx5a), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hy5b), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hx5a) (sub_nonneg.2 hx5a), mul_nonneg (sub_nonneg.2 hx5a) (sub_nonneg.2 hy5b), mul_nonneg (sub_nonneg.2 hx5a) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy5b) (sub_nonneg.2 hy5b), mul_nonneg (sub_nonneg.2 hy5b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy0a) (sub_nonneg.2 hy0a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
      · exact ⟨1, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hx5b), mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hy5a), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy5a), mul_nonneg (sub_nonneg.2 hy4b) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hy4b) (sub_nonneg.2 hy5a), mul_nonneg (sub_nonneg.2 hy5a) (sub_nonneg.2 hy5a), sq_nonneg (s - (1:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
      · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hx5b), mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hy5b), mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy5b), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy5b) (sub_nonneg.2 hy5b), mul_nonneg (sub_nonneg.2 hy5b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy0a) (sub_nonneg.2 hy0a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
  · rcases le_total s (3/4:ℚ) with hx6a | hx6b <;> rcases le_total t (3/4:ℚ) with hy6a | hy6b
    · exact ⟨1, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx0b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx6a), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hy6a), mul_nonneg (sub_nonneg.2 hx6a) (sub_nonneg.2 hx6a), mul_nonneg (sub_nonneg.2 hx6a) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx6a) (sub_nonneg.2 hy6a), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy6a), mul_nonneg (sub_nonneg.2 hy6a) (sub_nonneg.2 hy6a), sq_nonneg (s - (1:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
    · exact ⟨0, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx0b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx6a), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hy6b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hx6a) (sub_nonneg.2 hx6a), mul_nonneg (sub_nonneg.2 hx6a) (sub_nonneg.2 hy6b), mul_nonneg (sub_nonneg.2 hx6a) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hy6b) (sub_nonneg.2 hy6b), mul_nonneg (sub_nonneg.2 hy6b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 ht1), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
    · exact ⟨0, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hx6b), mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hy6a), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy6a), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy6a), mul_nonneg (sub_nonneg.2 hy6a) (sub_nonneg.2 hy6a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
    · exact ⟨1, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hx6b), mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hy6b), mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy6b), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hy6b) (sub_nonneg.2 hy6b), mul_nonneg (sub_nonneg.2 hy6b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 ht1), sq_nonneg (s - (1:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra Polynomial

lemma F_inv_nat' (k : ℕ) (hk : k ≠ 0) : ((k : F))⁻¹ = ⟨1/k, 0⟩ := by
  apply inv_eq_of_mul_eq_one_right
  ext <;> simp; field_simp

lemma omega_eq' : omega = ⟨1/2, 1/2⟩ := by
  unfold omega r; rw [div_eq_mul_inv]
  have := F_inv_nat' 2 (by norm_num); push_cast at this; rw [this]
  ext <;> simp

lemma omega_integral : IsIntegral ℤ omega := by
  refine ⟨X^2 - X - C 4, ?_, ?_⟩
  · monicity!
  · simp [omega_eq']
    ext <;> simp [pow_two] <;> norm_num

def omegaO : OF := ⟨omega, omega_integral⟩

lemma coe_omegaO : ((omegaO : OF) : F) = ⟨1/2, 1/2⟩ := omega_eq'

lemma norm_isInt (z : OF) : ∃ n : ℤ, ((n : ℚ)) = QuadraticAlgebra.norm (z : F) := by
  have h1 : IsIntegral ℤ (star (z : F)) :=
    z.2.map (RingHom.toIntAlgHom (starRingEnd F))
  have h2 : IsIntegral ℤ ((z : F) * star (z : F)) := z.2.mul h1
  rw [← algebraMap_norm_eq_mul_star] at h2
  have h3 : IsIntegral ℤ (QuadraticAlgebra.norm (z : F)) := by
    have hinj : Function.Injective (RingHom.toIntAlgHom (algebraMap ℚ F)) :=
      (algebraMap ℚ F).injective
    exact (isIntegral_algHom_iff _ hinj).mp h2
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h3
  exact ⟨n, by simpa using hn⟩

lemma norm_ne_zero' (x : F) (hx : x ≠ 0) : QuadraticAlgebra.norm x ≠ 0 := by
  intro h
  have := algebraMap_norm_eq_mul_star x
  rw [h, map_zero] at this
  have hs : star x ≠ 0 := by
    intro h'; apply hx; simpa using congrArg star h'
  exact mul_ne_zero hx hs this.symm


lemma norm_mk (p q : ℚ) : QuadraticAlgebra.norm (⟨p, q⟩ : F) = p^2 - 17*q^2 := by
  rw [norm_def]; simp; ring

lemma coe_lin (A B : ℤ) : (((A : OF) + (B : OF) * omegaO : OF) : F) = ⟨A + B/2, B/2⟩ := by
  push_cast [coe_omegaO]
  ext <;> simp <;> ring

lemma euclid_step (q : F) : ∃ w : OF, |QuadraticAlgebra.norm (q - (w : F))| < 1 := by
  obtain ⟨p, qq⟩ := q
  set s' : ℚ := p - qq
  set t' : ℚ := 2*qq
  obtain ⟨a, b, hab⟩ := norm_cover (s' - ⌊s'⌋) (t' - ⌊t'⌋) (by linarith [Int.floor_le s'])
    (by linarith [Int.lt_floor_add_one s']) (by linarith [Int.floor_le t'])
    (by linarith [Int.lt_floor_add_one t'])
  refine ⟨((⌊s'⌋ + a : ℤ) : OF) + ((⌊t'⌋ + b : ℤ) : OF) * omegaO, ?_⟩
  rw [coe_lin]
  have : (⟨p, qq⟩ - ⟨((⌊s'⌋ + a : ℤ) : ℚ) + ((⌊t'⌋ + b : ℤ) : ℚ)/2, ((⌊t'⌋ + b : ℤ) : ℚ)/2⟩ : F)
      = ⟨p - (((⌊s'⌋ + a : ℤ) : ℚ) + ((⌊t'⌋ + b : ℤ) : ℚ)/2), qq - ((⌊t'⌋ + b : ℤ) : ℚ)/2⟩ := by
    ext <;> simp
  rw [this, norm_mk]
  convert hab using 2
  simp only [s', t']; push_cast; ring

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra Polynomial

noncomputable def intNorm (z : OF) : ℤ := (norm_isInt z).choose
lemma intNorm_spec (z : OF) : ((intNorm z : ℤ) : ℚ) = QuadraticAlgebra.norm (z : F) :=
  (norm_isInt z).choose_spec

lemma natAbs_intNorm (z : OF) : (((intNorm z).natAbs : ℕ) : ℚ) = |QuadraticAlgebra.norm (z : F)| := by
  rw [Nat.cast_natAbs, Int.cast_abs, intNorm_spec]

lemma principal_of_ne_bot (I : Ideal OF) (hI : I ≠ ⊥) : ∃ y : OF, y ≠ 0 ∧ I = Ideal.span {y} := by
  have hex : ∃ n : ℕ, ∃ y ∈ I, y ≠ 0 ∧ (intNorm y).natAbs = n := by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    exact ⟨_, y, hy, hy0, rfl⟩
  obtain ⟨y, hyI, hy0, hyn⟩ := Nat.find_spec hex
  refine ⟨y, hy0, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).2 hyI)⟩
  intro x hx
  have hyF : (y : F) ≠ 0 := by
    intro h; apply hy0; exact_mod_cast h
  obtain ⟨w, hw⟩ := euclid_step ((x : F) / (y : F))
  have hz : x - w * y ∈ I := I.sub_mem hx (I.mul_mem_left w hyI)
  by_cases hz0 : x - w * y = 0
  · rw [Ideal.mem_span_singleton']; exact ⟨w, by linear_combination -hz0⟩
  · exfalso
    have hlt : (intNorm (x - w * y)).natAbs < Nat.find hex := by
      rw [← hyn]
      have hzF : ((x - w * y : OF) : F) = (y : F) * ((x : F) / (y : F) - (w : F)) := by
        push_cast; field_simp
      have : (((intNorm (x - w * y)).natAbs : ℕ) : ℚ) < (((intNorm y).natAbs : ℕ) : ℚ) := by
        rw [natAbs_intNorm, natAbs_intNorm, hzF, map_mul, abs_mul]
        have hpos : 0 < |QuadraticAlgebra.norm (y : F)| := abs_pos.2 (norm_ne_zero' _ hyF)
        calc |QuadraticAlgebra.norm (y : F)| * |QuadraticAlgebra.norm ((x : F) / (y : F) - (w : F))|
            < |QuadraticAlgebra.norm (y : F)| * 1 := by gcongr
          _ = _ := mul_one _
      exact_mod_cast this
    exact Nat.find_min hex hlt ⟨_, hz, hz0, rfl⟩


lemma sqrt17_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)

lemma tauPlus_mul (x y : F) : tauPlus (x * y) = tauPlus x * tauPlus y := by
  unfold tauPlus; simp only [re_mul, im_mul]; push_cast
  linear_combination (-((x.im : ℝ) * y.im)) * sqrt17_sq

lemma tauMinus_mul (x y : F) : tauMinus (x * y) = tauMinus x * tauMinus y := by
  unfold tauMinus; simp only [re_mul, im_mul]; push_cast
  linear_combination (-((x.im : ℝ) * y.im)) * sqrt17_sq

lemma tau_prod (x : F) : tauPlus x * tauMinus x = ((QuadraticAlgebra.norm x : ℚ) : ℝ) := by
  unfold tauPlus tauMinus; rw [norm_def]; push_cast
  linear_combination (-((x.im : ℝ) * x.im)) * sqrt17_sq

lemma tau_mk (a b : ℚ) : tauPlus (⟨a, b⟩ : F) = a + b * Real.sqrt 17 ∧
    tauMinus (⟨a, b⟩ : F) = a - b * Real.sqrt 17 := ⟨rfl, rfl⟩

lemma four_lt_sqrt17 : (4 : ℝ) < Real.sqrt 17 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

noncomputable def epsO : OF := ((3 : ℤ) : OF) + ((2 : ℤ) : OF) * omegaO
noncomputable def epsInv : OF := ((-5 : ℤ) : OF) + ((2 : ℤ) : OF) * omegaO

lemma coe_epsO : ((epsO : OF) : F) = ⟨4, 1⟩ := by
  unfold epsO; rw [coe_lin]; ext <;> norm_num

lemma coe_epsInv : ((epsInv : OF) : F) = ⟨-4, 1⟩ := by
  unfold epsInv; rw [coe_lin]; ext <;> norm_num

lemma epsO_unit : IsUnit epsO := by
  have h : epsO * epsInv = 1 := by
    apply NumberField.RingOfIntegers.ext
    push_cast [coe_epsO, coe_epsInv]
    ext <;> simp <;> norm_num
  exact ⟨⟨epsO, epsInv, h, by rw [mul_comm]; exact h⟩, rfl⟩

lemma idealAsModule_span (y u : OF) (hu : IsUnit u) :
    idealAsModule (Ideal.span {y}) = principalIdeal ((u : F) * (y : F)) := by
  unfold idealAsModule principalIdeal
  have h1 : (algebraMap OF F '' (Ideal.span {y} : Set OF)) =
      (Algebra.linearMap OF F) '' (Submodule.span OF {y} : Set OF) := rfl
  rw [h1, Submodule.span_image, Submodule.span_eq, Submodule.map_span, Set.image_singleton]
  have h2 : (u : F) * (y : F) = u • (Algebra.linearMap OF F y) := by
    rw [Algebra.smul_def]; rfl
  rw [h2, Submodule.span_singleton_smul_eq hu]

theorem ncn_one : narrowClassOne := by
  intro I hI
  obtain ⟨y, hy0, rfl⟩ := principal_of_ne_bot I hI
  have hyF : (y : F) ≠ 0 := by
    intro h; apply hy0; exact_mod_cast h
  have hN : tauPlus (y : F) * tauMinus (y : F) ≠ 0 := by
    rw [tau_prod]; exact_mod_cast norm_ne_zero' _ hyF
  have hp : tauPlus (y : F) ≠ 0 := left_ne_zero_of_mul hN
  have hm : tauMinus (y : F) ≠ 0 := right_ne_zero_of_mul hN
  have hs := four_lt_sqrt17
  rcases hp.lt_or_gt with hp | hp <;> rcases hm.lt_or_gt with hm | hm
  · refine ⟨((-1 : OF) : F) * (y : F), ?_, idealAsModule_span y (-1) isUnit_one.neg⟩
    have e : ((-1 : OF) : F) = ⟨-1, 0⟩ := by push_cast; ext <;> simp
    rw [e]; constructor
    · rw [tauPlus_mul, (tau_mk _ _).1]; push_cast; nlinarith
    · rw [tauMinus_mul, (tau_mk _ _).2]; push_cast; nlinarith
  · refine ⟨((-epsO : OF) : F) * (y : F), ?_, idealAsModule_span y (-epsO) epsO_unit.neg⟩
    have e : ((-epsO : OF) : F) = ⟨-4, -1⟩ := by push_cast [coe_epsO]; ext <;> simp
    rw [e]; constructor
    · rw [tauPlus_mul, (tau_mk _ _).1]; push_cast; nlinarith
    · rw [tauMinus_mul, (tau_mk _ _).2]; push_cast; nlinarith
  · refine ⟨((epsO : OF) : F) * (y : F), ?_, idealAsModule_span y epsO epsO_unit⟩
    rw [coe_epsO]; constructor
    · rw [tauPlus_mul, (tau_mk _ _).1]; push_cast; nlinarith
    · rw [tauMinus_mul, (tau_mk _ _).2]; push_cast; nlinarith
  · refine ⟨((1 : OF) : F) * (y : F), ?_, idealAsModule_span y 1 isUnit_one⟩
    rw [show ((1 : OF) : F) = 1 from rfl, one_mul]; exact ⟨hp, hm⟩

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra Polynomial

lemma int_of_17sq (q : ℚ) (K : ℤ) (h : 17 * q^2 = K) : ∃ k : ℤ, (k : ℚ) = q := by
  have hI : IsIntegral ℤ (17 * q) := by
    have e : (17 * q)^2 = algebraMap ℤ ℚ (17 * K) := by
      simp; linear_combination 17 * h
    exact IsIntegral.of_pow (n := 2) two_pos (by rw [e]; exact isIntegral_algebraMap)
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hI
  simp at hk
  have hk2 : k^2 = 17 * K := by
    have : ((k^2 : ℤ) : ℚ) = ((17 * K : ℤ) : ℚ) := by push_cast; rw [hk, ← h]; ring
    exact_mod_cast this
  have hd : (17 : ℤ) ∣ k := by
    have hp : Prime (17 : ℤ) := Int.prime_iff_natAbs_prime.2 (by norm_num)
    exact hp.dvd_of_dvd_pow (n := 2) ⟨K, hk2⟩
  obtain ⟨j, rfl⟩ := hd
  exact ⟨j, by push_cast at hk; linarith⟩

lemma trace_isInt (z : OF) : ∃ m : ℤ, (m : ℚ) = 2 * (z : F).re := by
  have h1 : IsIntegral ℤ (star (z : F)) :=
    z.2.map (RingHom.toIntAlgHom (starRingEnd F))
  have h2 : IsIntegral ℤ ((z : F) + star (z : F)) := z.2.add h1
  have he : (z : F) + star (z : F) = algebraMap ℚ F (2 * (z : F).re) := by
    ext <;> simp <;> ring
  rw [he] at h2
  have h3 : IsIntegral ℤ (2 * (z : F).re) := by
    have hinj : Function.Injective (RingHom.toIntAlgHom (algebraMap ℚ F)) :=
      (algebraMap ℚ F).injective
    exact (isIntegral_algHom_iff _ hinj).mp h2
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h3
  exact ⟨n, by simpa using hn⟩

lemma OF_coords (z : OF) : ∃ u v : ℤ, (z : F) = ⟨u + v/2, v/2⟩ := by
  obtain ⟨m, hm⟩ := trace_isInt z
  obtain ⟨n, hn⟩ := norm_isInt z
  rw [norm_def] at hn; simp at hn
  obtain ⟨k, hk⟩ := int_of_17sq (2 * (z : F).im) (m^2 - 4*n) (by push_cast; rw [hm, hn]; ring)
  have hrel : m^2 - 17 * k^2 = 4 * n := by
    have : ((m^2 - 17*k^2 : ℤ) : ℚ) = ((4*n : ℤ) : ℚ) := by push_cast; rw [hm, hk, hn]; ring
    exact_mod_cast this
  obtain ⟨j, hj⟩ : ∃ j, m - k = 2 * j := by
    rcases Int.emod_two_eq_zero_or_one (m - k) with h | h
    · exact ⟨(m - k) / 2, by omega⟩
    · exfalso
      obtain ⟨j, hj⟩ : ∃ j, m - k = 2 * j + 1 := ⟨(m - k) / 2, by omega⟩
      have hm' : m = k + 2*j + 1 := by omega
      subst hm'
      have h' : 4*(j*k + j^2 + j - 4*k^2) + 2*k + 1 = 4*n := by linear_combination hrel
      generalize j*k + j^2 + j - 4*k^2 = A at h'
      omega
  refine ⟨j, k, ?_⟩
  ext
  · simp; have : (m : ℚ) - k = 2 * j := by exact_mod_cast hj
    linarith
  · simp; linarith


noncomputable def cu (z : OF) : ℤ := (OF_coords z).choose
noncomputable def cv (z : OF) : ℤ := (OF_coords z).choose_spec.choose
lemma c_spec (z : OF) : (z : F) = ⟨cu z + cv z / 2, cv z / 2⟩ :=
  (OF_coords z).choose_spec.choose_spec

lemma coords_eq (z : OF) (u v : ℤ) (h : (z : F) = ⟨u + v/2, v/2⟩) : cu z = u ∧ cv z = v := by
  have h' := (c_spec z).symm.trans h
  rw [QuadraticAlgebra.mk.injEq] at h'
  obtain ⟨h1, h2⟩ := h'
  have e2 : (cv z : ℚ) = v := by linarith
  have e1 : (cu z : ℚ) = u := by linarith
  exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩

lemma coe_mk_OF (u v : ℤ) : (((u : OF) + (v : OF) * omegaO : OF) : F) = ⟨u + v/2, v/2⟩ := by
  rw [coe_lin]

lemma OF_eq_lin (z : OF) : z = (cu z : OF) + (cv z : OF) * omegaO := by
  apply NumberField.RingOfIntegers.ext; rw [coe_lin, c_spec]

lemma cu_add (z w : OF) : cu (z + w) = cu z + cu w ∧ cv (z + w) = cv z + cv w := by
  apply coords_eq; rw [show ((z + w : OF) : F) = (z : F) + (w : F) from rfl, c_spec z, c_spec w]
  ext <;> simp <;> ring

lemma cu_mul (z w : OF) : cu (z * w) = cu z * cu w + 4 * cv z * cv w ∧
    cv (z * w) = cu z * cv w + cv z * cu w + cv z * cv w := by
  apply coords_eq; rw [show ((z * w : OF) : F) = (z : F) * (w : F) from rfl, c_spec z, c_spec w]
  ext <;> simp <;> ring

lemma cu_one : cu 1 = 1 ∧ cv 1 = 0 := by
  apply coords_eq; ext <;> simp

lemma cu_zero : cu 0 = 0 ∧ cv 0 = 0 := by
  apply coords_eq; ext <;> simp

noncomputable def toZMod (p : ℕ) (s : ZMod p) (hs : s^2 - s - 4 = 0) : OF →+* ZMod p where
  toFun z := (cu z : ZMod p) + (cv z : ZMod p) * s
  map_one' := by simp [cu_one.1, cu_one.2]
  map_zero' := by simp [cu_zero.1, cu_zero.2]
  map_add' z w := by simp [(cu_add z w).1, (cu_add z w).2]; ring
  map_mul' z w := by
    simp [(cu_mul z w).1, (cu_mul z w).2]
    linear_combination (-(cv z : ZMod p) * cv w) * hs

lemma toZMod_apply (p : ℕ) (s : ZMod p) (hs : s^2 - s - 4 = 0) (z : OF) :
    toZMod p s hs z = (cu z : ZMod p) + (cv z : ZMod p) * s := rfl

lemma norm_coords (z : OF) : QuadraticAlgebra.norm (z : F) = (cu z)^2 + cu z * cv z - 4 * (cv z)^2 := by
  rw [c_spec z, norm_mk]; ring

lemma isUnit_of_mul_one (z w : OF) (h : z * w = 1) : IsUnit z :=
  ⟨⟨z, w, h, by rw [mul_comm]; exact h⟩, rfl⟩

lemma isUnit_of_norm (z : OF) (h : QuadraticAlgebra.norm (z : F) = 1 ∨ QuadraticAlgebra.norm (z : F) = -1) :
    IsUnit z := by
  let w : OF := ((cu z + cv z : ℤ) : OF) + ((-cv z : ℤ) : OF) * omegaO
  have hw : (z : F) * (w : F) = ⟨QuadraticAlgebra.norm (z : F), 0⟩ := by
    rw [norm_coords, coe_lin, c_spec z]; ext <;> simp <;> ring
  rcases h with h | h
  · refine isUnit_of_mul_one z w ?_
    apply NumberField.RingOfIntegers.ext; rw [show ((z * w : OF) : F) = (z : F) * (w : F) from rfl, hw, h]; rfl
  · refine isUnit_of_mul_one z (-w) ?_
    apply NumberField.RingOfIntegers.ext
    rw [show ((z * -w : OF) : F) = -((z : F) * (w : F)) by push_cast; ring, hw, h]
    ext <;> simp

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical IsDedekindDomain WithZero QuadraticAlgebra

noncomputable def cu4 : OF →+* ZMod 4 where
  toFun z := (cu z : ZMod 4)
  map_one' := by simp [cu_one.1]
  map_mul' z w := by
    rw [(cu_mul z w).1]; push_cast
    rw [show (4 : ZMod 4) = 0 from rfl]; ring
  map_zero' := by simp [cu_zero.1]
  map_add' z w := by rw [(cu_add z w).1]; push_cast; ring

noncomputable def cu2 : OF →+* ZMod 2 := (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).comp cu4

lemma cu2_apply (z : OF) : cu2 z = (cu z : ZMod 2) := by
  simp [cu2, cu4]

lemma cu_of_coe (z : OF) (u v : ℤ) (h : (z : F) = ⟨u + v/2, v/2⟩) : cu z = u := (coords_eq z u v h).1

lemma coe_two_OF : ((2 : OF) : F) = 2 := by
  rw [show ((2:OF):F) = algebraMap OF F 2 from rfl, map_ofNat]
lemma coe_alg (x : OF) : algebraMap OF F x = (x : F) := rfl
lemma cu_two : cu (2 : OF) = 2 := cu_of_coe _ 2 0 (by rw [coe_two_OF]; ext <;> simp [re_ofNat, im_ofNat])
lemma cu_omegaO : cu omegaO = 0 := cu_of_coe _ 0 1 (by rw [coe_omegaO]; ext <;> simp)

noncomputable def etaQ : OF := 2 - omegaO

lemma coe_etaQ : ((etaQ : OF) : F) = ⟨3/2, -1/2⟩ := by
  unfold etaQ; push_cast [coe_omegaO, coe_two_OF]; ext <;> norm_num [re_ofNat, im_ofNat]

lemma cu_etaQ : cu etaQ = 2 := cu_of_coe _ 2 (-1) (by rw [coe_etaQ]; ext <;> norm_num)

lemma two_mem_Q : (2 : OF) ∈ Q := Ideal.subset_span (Or.inl (by rw [coe_alg, coe_two_OF]))
lemma omegaO_mem_Q : omegaO ∈ Q := Ideal.subset_span (Or.inr (by rw [coe_alg, coe_omegaO, omega_eq']))

lemma mem_Q_iff (z : OF) : z ∈ Q ↔ cu2 z = 0 := by
  constructor
  · intro hz
    have hle : Q ≤ RingHom.ker cu2 := by
      unfold Q; rw [Ideal.span_le]
      rintro x (hx | hx) <;> simp only [SetLike.mem_coe, RingHom.mem_ker, cu2_apply]
      · rw [cu_of_coe x 2 0 (by rw [← coe_alg, hx]; ext <;> simp [re_ofNat, im_ofNat])]; rfl
      · rw [cu_of_coe x 0 1 (by rw [← coe_alg, hx, omega_eq']; ext <;> simp)]; rfl
    exact hle hz
  · intro hz
    rw [cu2_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    obtain ⟨k, hk⟩ := hz
    rw [OF_eq_lin z, hk]; push_cast
    exact Q.add_mem (Q.mul_mem_right _ two_mem_Q) (Q.mul_mem_left _ omegaO_mem_Q)

lemma Q_eq_span : Q = Ideal.span {etaQ} := by
  apply le_antisymm
  · unfold Q; rw [Ideal.span_le]
    rintro x (hx | hx) <;> rw [SetLike.mem_coe, Ideal.mem_span_singleton']
    · refine ⟨-(1 + omegaO), ?_⟩
      apply NumberField.RingOfIntegers.ext
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.RingOfIntegers.coe_eq_algebraMap, hx,
        map_mul, map_neg, map_add, map_one, coe_alg, coe_alg, coe_etaQ, coe_omegaO]
      ext <;> norm_num [re_ofNat, im_ofNat]
    · refine ⟨-(2 + omegaO), ?_⟩
      apply NumberField.RingOfIntegers.ext
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.RingOfIntegers.coe_eq_algebraMap, hx,
        omega_eq', map_mul, map_neg, map_add, coe_alg, coe_alg, coe_alg, coe_etaQ, coe_omegaO, coe_two_OF]
      ext <;> norm_num [re_ofNat, im_ofNat]
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_Q_iff, cu2_apply, cu_etaQ]; rfl

lemma two_not_mem_Q2 : (2 : OF) ∉ Q ^ 2 := by
  rw [Q_eq_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  rintro ⟨a, ha⟩
  have h := congrArg cu4 ha
  rw [map_mul, map_pow] at h
  have e1 : cu4 etaQ = 2 := by simp [cu4, cu_etaQ]
  have e2 : cu4 2 = 2 := by simp [cu4, cu_two]
  rw [e1, e2] at h
  revert h; generalize cu4 a = A; revert A; decide

/-- Discreteness of `ℤᵐ⁰`. -/
lemma le_exp_neg_one {x : ℤᵐ⁰} (h : x < 1) : x ≤ exp (-1) := by
  have hne : (exp (-1 : ℤ) : ℤᵐ⁰) ≠ 0 := exp_ne_zero
  rw [← lt_mul_exp_iff_le hne, ← exp_add]; simpa using h

section
variable (R : Place)

lemma v_coe (k : F) : Valued.v (algebraMap F (LocalField R) k) = R.valuation F k := by
  rw [HeightOneSpectrum.algebraMap_adicCompletion]
  exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' R k

lemma v_two : Valued.v (2 : LocalField R) = R.intValuation (2 : OF) := by
  rw [show (2 : LocalField R) = algebraMap F (LocalField R) (algebraMap OF F 2) by
    rw [map_ofNat, map_ofNat], v_coe,
    HeightOneSpectrum.valuation_of_algebraMap]

lemma intVal_eq_exp (z : OF) (hz : z ≠ 0) : ∃ n : ℕ, R.intValuation z = exp (-(n : ℤ)) := by
  have h0 := R.intValuation_ne_zero z hz
  have h1 := R.intValuation_le_one z
  have hl : log (R.intValuation z) ≤ 0 := by
    rw [log_le_iff_le_exp h0]; simpa using h1
  refine ⟨(-(log (R.intValuation z))).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (by omega), neg_neg, exp_log h0]

variable {R}

lemma descend (hR : R.asIdeal = Q) (z : OF) (n : ℕ) (hz : R.intValuation z = exp (-(n : ℤ))) :
    ∃ z', z = etaQ ^ n * z' ∧ z' ∉ Q := by
  have hmem : z ∈ Q ^ n := by
    rw [← hR]; exact (R.intValuation_le_pow_iff_mem z n).1 (le_of_eq hz)
  rw [Q_eq_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hmem
  obtain ⟨z', hz'⟩ := hmem
  refine ⟨z', by rw [← hz', mul_comm], fun hq => ?_⟩
  have : z ∈ R.asIdeal ^ (n + 1) := by
    rw [hR, pow_succ, ← hz', mul_comm z']
    exact Ideal.mul_mem_mul (by rw [Q_eq_span, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _) hq
  have h2 := (R.intValuation_le_pow_iff_mem z (n + 1)).2 this
  rw [hz, exp_le_exp] at h2; push_cast at h2; omega

lemma res_F (hR : R.asIdeal = Q) (k : F) (hk : R.valuation F k = 1) : R.valuation F (k - 1) < 1 := by
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := OF) k
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hyF : algebraMap OF F y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective OF F)).2 hy0
  have hyv := R.intValuation_ne_zero y hy0
  rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    div_eq_one_iff_eq hyv] at hk
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [map_zero] at hk; exact hyv hk.symm
  obtain ⟨n, hn⟩ := intVal_eq_exp R y hy0
  obtain ⟨x', rfl, hx'⟩ := descend hR x n (hk.trans hn)
  obtain ⟨y', rfl, hy'⟩ := descend hR y n hn
  have hdiff : x' - y' ∈ Q := by
    rw [mem_Q_iff] at hx' hy' ⊢
    rw [map_sub]
    revert hx' hy'; generalize cu2 x' = A; generalize cu2 y' = B; revert A B; decide
  have hmem : etaQ ^ n * x' - etaQ ^ n * y' ∈ R.asIdeal ^ (n + 1) := by
    rw [hR, ← mul_sub, pow_succ]
    exact Ideal.mul_mem_mul (by rw [Q_eq_span, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _) hdiff
  have hle := (R.intValuation_le_pow_iff_mem _ (n + 1)).2 hmem
  rw [show algebraMap OF F (etaQ ^ n * x') / algebraMap OF F (etaQ ^ n * y') - 1 =
      algebraMap OF F (etaQ ^ n * x' - etaQ ^ n * y') / algebraMap OF F (etaQ ^ n * y') by
    rw [map_sub]; field_simp]
  rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    div_lt_one₀ (zero_lt_iff.2 hyv), hn]
  exact lt_of_le_of_lt hle (by rw [exp_lt_exp]; push_cast; omega)

lemma res_C (hR : R.asIdeal = Q) (a : LocalField R) (ha : Valued.v a = 1) :
    Valued.v (a - 1) < 1 := by
  set S : Set (LocalField R) := {y | Valued.v (y - a) < 1}
  have hopen : IsOpen S := by
    have h1 : IsOpen {x : LocalField R | Valued.v x < 1} := by
      have := @Valued.isOpen_ball (LocalField R) _ ℤᵐ⁰ _ _ 1
      convert this using 2
      funext x; exact propext (Valuation.restrict_lt_one_iff (Valued.v : Valuation (LocalField R) ℤᵐ⁰)).symm
    exact h1.preimage (continuous_id.sub continuous_const)
  have hne : S.Nonempty := ⟨a, by simp [S]⟩
  obtain ⟨k, hk⟩ := (HeightOneSpectrum.denseRange_algebraMap (K := F) (v := R)).exists_mem_open hopen hne
  have hk1 : Valued.v (algebraMap F (LocalField R) k) = 1 := by
    rw [← ha]; exact Valuation.map_eq_of_sub_lt _ (by rw [ha]; exact hk)
  rw [v_coe] at hk1
  have h2 := res_F hR k hk1
  rw [← v_coe, map_sub, map_one] at h2
  have : a - 1 = (a - algebraMap F (LocalField R) k) + (algebraMap F (LocalField R) k - 1) := by ring
  rw [this]
  refine Valuation.map_add_lt _ ?_ h2
  rw [Valuation.map_sub_swap]; exact hk
end

lemma v2_facts (R : Place) (hR : R.asIdeal = Q) :
    Valued.v (2 : LocalField R) ≤ exp (-1) ∧ ¬ Valued.v (2 : LocalField R) ≤ exp (-2) := by
  rw [v_two]
  constructor
  · have := (R.intValuation_le_pow_iff_mem (2 : OF) 1).2 (by rw [hR, pow_one]; exact two_mem_Q)
    simpa using this
  · intro h
    have := (R.intValuation_le_pow_iff_mem (2 : OF) 2).1 (by simpa using h)
    rw [hR] at this; exact two_not_mem_Q2 this

lemma sq_lt_one' {x : ℤᵐ⁰} (h : x < 1) : x * x < 1 :=
  calc x * x ≤ x * 1 := mul_le_mul' le_rfl h.le
    _ = x := mul_one x
    _ < 1 := h
lemma mul_le_self' {x y : ℤᵐ⁰} (h : y ≤ 1) : x * y ≤ x :=
  calc x * y ≤ x * 1 := mul_le_mul' le_rfl h
    _ = x := mul_one x

lemma unit_case1 (R : Place) (hR : R.asIdeal = Q) (x s : LocalField R) (hx : Valued.v x = 1)
    (hs : Valued.v s < 1) (h : x * (1 - x) = 1 + s) : False := by
  have hu := res_C hR x hx
  set u := x - 1
  have e : 1 + (u + u * u) = -s := by simp only [u]; linear_combination -h
  have h1 : Valued.v (1 + (u + u * u)) = 1 :=
    Valuation.map_one_add_of_lt _ (Valuation.map_add_lt _ hu (by rw [map_mul]; exact sq_lt_one' hu))
  rw [e, Valuation.map_neg] at h1
  exact (lt_irrefl (1 : ℤᵐ⁰)) (h1 ▸ hs)

theorem dyadic_obstruction (R : Place) (hR : R.asIdeal = Q) (m : ℕ) (hm : 2 ≤ m)
    (M : Matrix (Fin 2) (Fin 2) (LocalField R)) (hM : M ∈ localStandard R m)
    (t : ℤ) (ht : t = -1 ∨ t = 0 ∨ t = 1)
    (htr : M 0 0 + M 1 1 = (t : LocalField R)) (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1) : False := by
  obtain ⟨hent, c, hc⟩ := hM
  obtain ⟨h2le, h2not⟩ := v2_facts R hR
  have hv2 : Valued.v (2 : LocalField R) < 1 :=
    lt_of_le_of_lt h2le (by rw [← exp_zero, exp_lt_exp]; norm_num)
  have hvle : ∀ i j, Valued.v (M i j) ≤ 1 := fun i j => hent i j
  set a := M 0 0
  set d := M 1 1
  set s' : LocalField R := M 0 1 * 2 ^ (m - 2) * (c : LocalField R)
  have hs'1 : Valued.v s' ≤ 1 := by
    simp only [s', map_mul, map_pow]
    exact mul_le_one' (mul_le_one' (hvle 0 1) (pow_le_one' hv2.le _)) c.2
  have hdet' : a * d = 1 + 4 * s' := by
    have h4 : (2 : LocalField R) ^ m = 4 * 2 ^ (m - 2) := by
      rw [show m = (m - 2) + 2 by omega, pow_add]; norm_num [mul_comm]
    rw [hc, h4] at hdet; simp only [s']; linear_combination hdet
  have hv4 : Valued.v (4 * s') < 1 := by
    rw [map_mul, show (4 : LocalField R) = 2 * 2 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_self' hs'1) (sq_lt_one' hv2)
  have hva : Valued.v a = 1 := by
    have h1 : Valued.v a * Valued.v d = 1 := by
      rw [← map_mul, hdet']; exact Valuation.map_one_add_of_lt _ hv4
    apply le_antisymm (hvle 0 0)
    rw [← h1]; exact mul_le_self' (hvle 1 1)
  rcases ht with rfl | rfl | rfl
  · -- t = -1
    apply unit_case1 R hR (-a) (4 * s') (by rw [Valuation.map_neg]; exact hva) hv4
    have : d = -1 - a := by push_cast at htr; linear_combination htr
    rw [← hdet', this]; ring
  · -- t = 0
    have hd : d = -a := by push_cast at htr; linear_combination htr
    have hu := res_C hR a hva
    set u := a - 1
    have e : u * u = 2 * (-(1 + (u + 2 * s'))) := by
      simp only [u]; rw [hd] at hdet'; linear_combination -hdet'
    have hw : Valued.v (-(1 + (u + 2 * s'))) = 1 := by
      rw [Valuation.map_neg]
      apply Valuation.map_one_add_of_lt
      apply Valuation.map_add_lt _ hu
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_self' hs'1) hv2
    have h3 : Valued.v u * Valued.v u = Valued.v (2 : LocalField R) := by
      rw [← map_mul, e, map_mul, hw, mul_one]
    apply h2not
    rw [← h3]
    have hu1 := le_exp_neg_one hu
    calc Valued.v u * Valued.v u ≤ exp (-1) * exp (-1) := mul_le_mul' hu1 hu1
      _ = exp (-2) := by rw [← exp_add]; norm_num
  · -- t = 1
    apply unit_case1 R hR a (4 * s') hva hv4
    have : d = 1 - a := by push_cast at htr; linear_combination htr
    rw [← hdet', this]

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical IsDedekindDomain WithZero QuadraticAlgebra

noncomputable def edHom : F →+* ℚ_[2] where
  toFun := embedDyadic
  map_one' := by simp [embedDyadic]
  map_mul' := embed_mul
  map_zero' := by simp [embedDyadic]
  map_add' := embed_add

lemma edHom_apply (x : F) : edHom x = embedDyadic x := rfl

lemma ed_OF (z : OF) : embedDyadic (z : F) =
    (((cu z : ℤ_[2]) + 2 * ((cv z : ℤ_[2]) * (aH + 1)) : ℤ_[2]) : ℚ_[2]) := by
  rw [c_spec z]; simp [embedDyadic, coe_alpha]; ring

lemma norm_ed_le (z : OF) : ‖embedDyadic (z : F)‖ ≤ 1 := by
  rw [ed_OF, PadicInt.norm_def.symm]; exact PadicInt.norm_le_one _

lemma norm_ed_unit (z : OF) (hz : z ∉ Q) : ‖embedDyadic (z : F)‖ = 1 := by
  rw [ed_OF, PadicInt.norm_def.symm, ← PadicInt.isUnit_iff]
  apply isUnit_of_sub_two_mul (y := (cv z : ℤ_[2]) * (aH + 1))
  rw [add_sub_cancel_right, PadicInt.isUnit_iff]
  apply norm_odd_Zp
  rw [mem_Q_iff, cu2_apply] at hz
  intro h; apply hz
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast h

lemma norm_alpha : ‖(alpha : ℚ_[2])‖ = 1/2 := by
  have h := alpha_spec.1
  have h3 : IsUnit (alpha + 3) := by
    apply isUnit_of_sub_two_mul (y := aH)
    rw [alpha_eq, show 2 * aH + 3 - 2 * aH = (3 : ℤ_[2]) by ring]; exact three_unit
  have hprod : alpha * (alpha + 3) = 2 := by linear_combination h
  have hn := congrArg (fun x : ℤ_[2] => ‖x‖) hprod
  simp only [norm_mul, PadicInt.isUnit_iff.1 h3, mul_one, norm_two_Zp] at hn
  rw [PadicInt.norm_def.symm]; exact hn

lemma norm_ed_eta : ‖embedDyadic ((etaQ : OF) : F)‖ = 1/2 := by
  rw [coe_etaQ]
  have : embedDyadic (⟨3/2, -1/2⟩ : F) = -(alpha : ℚ_[2]) := by
    simp [embedDyadic]; ring
  rw [this, _root_.norm_neg, norm_alpha]

lemma norm_ed_OF {R : Place} (hR : R.asIdeal = Q) (z : OF) (n : ℕ)
    (hn : R.intValuation z = exp (-(n:ℤ))) : ‖embedDyadic (z : F)‖ = (1/2 : ℝ)^n := by
  obtain ⟨z', rfl, hz'⟩ := descend hR z n hn
  rw [show ((etaQ ^ n * z' : OF) : F) = ((etaQ : OF) : F)^n * (z' : F) by push_cast; rfl,
    embed_mul, norm_mul, ← edHom_apply, map_pow, norm_pow, edHom_apply, norm_ed_eta,
    norm_ed_unit z' hz', mul_one]

lemma norm_ed {R : Place} (hR : R.asIdeal = Q) (x : F) (hx : x ≠ 0) :
    ‖embedDyadic x‖ = (2:ℝ) ^ (log (R.valuation F x)) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := OF) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx
  obtain ⟨m, hm⟩ := intVal_eq_exp R a ha0
  obtain ⟨l, hl⟩ := intVal_eq_exp R b hb0
  rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    hm, hl, ← exp_sub, log_exp, ← edHom_apply, map_div₀, norm_div, edHom_apply, edHom_apply]
  rw [show algebraMap OF F a = (a : F) from rfl, show algebraMap OF F b = (b : F) from rfl,
    norm_ed_OF hR a m hm, norm_ed_OF hR b l hl]
  rw [show -(m:ℤ) - -(l:ℤ) = (l:ℤ) - m by ring, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast,
    one_div, inv_pow, inv_pow]
  field_simp

lemma val_le_iff_norm {R : Place} (hR : R.asIdeal = Q) (x : F) (n : ℤ) :
    R.valuation F x ≤ exp (-n) ↔ ‖embedDyadic x‖ ≤ (2:ℝ) ^ (-n) := by
  by_cases hx : x = 0
  · subst hx; simp [embedDyadic]; positivity
  have h0 : R.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [norm_ed hR x hx, zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)]
  conv_lhs => rw [← exp_log h0]
  rw [exp_le_exp]

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical IsDedekindDomain WithZero UniformSpace Filter Topology

noncomputable def edW (R : Place) : WithVal (R.valuation F) →+* ℚ_[2] :=
  edHom.comp (WithVal.equiv (R.valuation F)).toRingHom

lemma edW_apply (R : Place) (x : WithVal (R.valuation F)) :
    edW R x = embedDyadic (WithVal.equiv (R.valuation F) x) := rfl

lemma ed_two_pow (n : ℕ) : ‖embedDyadic ((2:F)^n)‖ = (2:ℝ)^(-(n:ℤ)) := by
  have h2 : ‖(2:ℚ_[2])‖ = 2⁻¹ := by
    rw [← coe_two_Zp, ← PadicInt.norm_def, norm_two_Zp]; norm_num
  rw [← edHom_apply, map_pow, map_ofNat, norm_pow, h2, zpow_neg, zpow_natCast, inv_pow]

lemma v_two_pow {R : Place} (hR : R.asIdeal = Q) (n : ℕ) : R.valuation F ((2:F)^n) = exp (-(n:ℤ)) := by
  have h0 : ((2:F)^n) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h := norm_ed hR _ h0
  rw [ed_two_pow, zpow_right_injective₀ (by norm_num : (0:ℝ) < 2) (by norm_num) |>.eq_iff] at h
  conv_lhs => rw [← exp_log ((Valuation.ne_zero_iff (R.valuation F)).2 h0)]
  rw [← h]

open MonoidWithZeroHom.ValueGroup₀ in
lemma isUniformInducing_edW {R : Place} (hR : R.asIdeal = Q) : IsUniformInducing (edW R) := by
  rw [Filter.HasBasis.isUniformInducing_iff (Valued.hasBasis_uniformity _ _)
    (Metric.uniformity_basis_dist_le_pow (by norm_num : (0:ℝ) < 2⁻¹) (by norm_num : (2:ℝ)⁻¹ < 1))]
  simp only [dist_eq_norm_sub, true_and, forall_const, Set.mem_ofPred_eq]
  constructor
  · intro n
    have h0 : (2:F)^n ≠ 0 := pow_ne_zero _ two_ne_zero
    refine ⟨Units.mk0 (Valued.v.restrict ((WithVal.equiv (R.valuation F)).symm ((2:F)^n))) (by
      simp [Valuation.restrict_def]), ?_⟩
    intro x y h
    rw [Units.val_mk0, Valuation.restrict_lt_iff] at h
    change R.valuation F (WithVal.equiv _ (y - x)) < R.valuation F ((2:F)^n) at h
    rw [v_two_pow hR] at h
    have h' := (val_le_iff_norm hR _ n).1 h.le
    rw [norm_sub_rev, ← map_sub, edW_apply]
    convert h' using 1
    rw [zpow_neg, zpow_natCast, inv_pow]
  · intro γ
    have hε := embedding_unit_ne_zero γ
    refine ⟨((log (embedding γ.val)).natAbs + 1), fun x y h => ?_⟩
    rw [Valuation.restrict_lt_iff_lt_embedding]
    change R.valuation F (WithVal.equiv _ (y - x)) < _
    have h' : ‖embedDyadic (WithVal.equiv (R.valuation F) (y - x))‖ ≤
        (2:ℝ) ^ (-(((log (embedding γ.val)).natAbs + 1 : ℕ) : ℤ)) := by
      rw [← edW_apply, map_sub, norm_sub_rev, zpow_neg, zpow_natCast, ← inv_pow]; exact h
    refine lt_of_le_of_lt ((val_le_iff_norm hR _ _).2 h') ?_
    conv_rhs => rw [← exp_log hε]
    rw [exp_lt_exp]; push_cast; have := neg_abs_le (log (embedding γ.val)); linarith


lemma ed_rat (q : ℚ) : embedDyadic ((q : F)) = (q : ℚ_[2]) := by
  simp [embedDyadic]

lemma denseRange_edW (R : Place) : DenseRange (edW R) := by
  apply (Padic.denseRange_ratCast 2).mono
  rintro _ ⟨q, rfl⟩
  exact ⟨(WithVal.equiv _).symm (q : F), by rw [edW_apply, RingEquiv.apply_symm_apply, ed_rat]⟩

lemma isDenseInducing_edW {R : Place} (hR : R.asIdeal = Q) : IsDenseInducing (edW R) :=
  (isUniformInducing_edW hR).isDenseInducing (denseRange_edW R)

open Completion in
noncomputable def sigmaC {R : Place} (hR : R.asIdeal = Q) : (R.valuation F).Completion ≃+* ℚ_[2] where
  toFun := extensionHom (edW R) (isUniformInducing_edW hR).uniformContinuous.continuous
  invFun := (isDenseInducing_edW hR).extend coe'
  left_inv y := by
    induction y using induction_on
    · generalize_proofs _ _ _ H
      refine isClosed_eq ?_ continuous_id
      exact (uniformContinuous_uniformly_extend (isUniformInducing_edW hR)
        (isDenseInducing_edW hR).dense (uniformContinuous_coe _)).continuous.comp
        (continuous_extension)
    · rw [extensionHom_coe]
      apply IsDenseInducing.extend_eq
      exact continuous_coe _
  right_inv y := by
    induction y using isClosed_property (denseRange_edW R)
    · refine isClosed_eq ?_ continuous_id
      refine continuous_extension.comp ?_
      exact (uniformContinuous_uniformly_extend (isUniformInducing_edW hR)
        (isDenseInducing_edW hR).dense (uniformContinuous_coe _)).continuous
    · rename_i a
      rw [IsDenseInducing.extend_eq _ (continuous_coe _), extensionHom_coe]
  map_mul' := map_mul _
  map_add' := map_add _

lemma sigmaC_coe {R : Place} (hR : R.asIdeal = Q) (x : WithVal (R.valuation F)) :
    sigmaC hR (x : (R.valuation F).Completion) = edW R x :=
  Completion.extensionHom_coe _ (isUniformInducing_edW hR).uniformContinuous.continuous _

lemma continuous_sigmaC {R : Place} (hR : R.asIdeal = Q) : Continuous (sigmaC hR) :=
  Completion.continuous_extension

lemma continuous_sigmaC_symm {R : Place} (hR : R.asIdeal = Q) : Continuous (sigmaC hR).symm :=
  (uniformContinuous_uniformly_extend (isUniformInducing_edW hR)
        (isDenseInducing_edW hR).dense (Completion.uniformContinuous_coe _)).continuous

/-- The field isomorphism `F_Q ≅ ℚ_2` extending `embedDyadic`. -/
noncomputable def sigma1 {R : Place} (hR : R.asIdeal = Q) : LocalField R ≃+* ℚ_[2] :=
  (HeightOneSpectrum.adicCompletion.equiv F R).trans (sigmaC hR)

lemma sigma1_alg {R : Place} (hR : R.asIdeal = Q) (k : F) :
    sigma1 hR (algebraMap F (LocalField R) k) = embedDyadic k := by
  simp only [sigma1, RingEquiv.trans_apply, HeightOneSpectrum.adicCompletion.equiv_apply,
    HeightOneSpectrum.algebraMap_adicCompletion_toCompletion]
  exact sigmaC_coe hR ((WithVal.equiv _).symm k)

lemma continuous_sigma1 {R : Place} (hR : R.asIdeal = Q) : Continuous (sigma1 hR) :=
  (continuous_sigmaC hR).comp (HeightOneSpectrum.adicCompletion.continuous_toCompletion F R)

lemma continuous_sigma1_symm {R : Place} (hR : R.asIdeal = Q) : Continuous (sigma1 hR).symm :=
  (HeightOneSpectrum.adicCompletion.continuous_ofCompletion F R).comp (continuous_sigmaC_symm hR)

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical IsDedekindDomain
open scoped Quaternion

local notation "ζ" => (zeta : ℚ_[2])

lemma matI_sq : matI * matI = (-1 : ℚ_[2]) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) + (0:ℚ_[2]) • matI := by
  have h := zeta_rel
  ext i j; fin_cases i <;> fin_cases j <;> simp [matI, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination h

lemma matJ_sq : matJ * matJ = (-3 : ℚ_[2]) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matJ, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma matJI : matJ * matI = (0:ℚ_[2]) • matJ - matI * matJ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matI, matJ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

noncomputable def basisQ2 : QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) ℚ_[2]) (-1 : ℚ_[2]) 0 (-3) where
  i := matI
  j := matJ
  k := matI * matJ
  i_mul_i := matI_sq
  j_mul_j := matJ_sq
  i_mul_j := rfl
  j_mul_i := matJI

lemma basisQ2_injective : Function.Injective basisQ2.liftHom := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  have e : ∀ i j, basisQ2.liftHom q i j = 0 := fun i j => by rw [hq]; rfl
  have e00 := e 0 0; have e01 := e 0 1; have e10 := e 1 0; have e11 := e 1 1
  simp [QuaternionAlgebra.Basis.lift, basisQ2, matI, matJ, Matrix.mul_apply, Fin.sum_univ_two,
    Algebra.algebraMap_eq_smul_one] at e00 e01 e10 e11
  have h := zeta_rel
  have hr : q.re = 0 := by
    have : 2 * q.re = 0 := by linear_combination e00 + e11
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have hi : q.imI = 0 := by
    have : 2 * q.imI = 0 := by
      linear_combination -(e00 + ζ*e01 + (1+ζ)*e10 - e11) + 2*q.imI*h
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have hj : q.imJ = 0 := by
    have : 6 * q.imJ = 0 := by
      linear_combination -(-e00 + 2*e01 - 2*e10 + e11)
    exact (mul_eq_zero.1 this).resolve_left (by norm_num)
  have hk : q.imK = 0 := by
    have : 6 * q.imK = 0 := by
      linear_combination -((2*ζ+1)*e00 + (-ζ-2)*e01 + (ζ-1)*e10 + (-2*ζ-1)*e11) + 6*q.imK*h
    exact (mul_eq_zero.1 this).resolve_left (by norm_num)
  exact QuaternionAlgebra.ext hr hi hj hk

lemma basisQ2_bijective : Function.Bijective basisQ2.liftHom := by
  refine ⟨basisQ2_injective, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := basisQ2.liftHom.toLinearMap) (by
        rw [QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix]; simp)).1 basisQ2_injective

/-- Coefficientwise transport of quaternions along a ring hom fixing `-1, -3`. -/
def qmap {K L : Type*} [Field K] [Field L] (σ : K →+* L) : ℍ[K, -1, -3] →+* ℍ[L, -1, -3] where
  toFun q := ⟨σ q.re, σ q.imI, σ q.imJ, σ q.imK⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [map_ofNat] <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

lemma qmap_bijective {K L : Type*} [Field K] [Field L] (σ : K ≃+* L) :
    Function.Bijective (qmap (σ : K →+* L)) := by
  constructor
  · intro x y h
    have h1 := congrArg QuaternionAlgebra.re h; have h2 := congrArg QuaternionAlgebra.imI h
    have h3 := congrArg QuaternionAlgebra.imJ h; have h4 := congrArg QuaternionAlgebra.imK h
    simp [qmap] at h1 h2 h3 h4
    exact QuaternionAlgebra.ext h1 h2 h3 h4
  · intro y
    refine ⟨⟨σ.symm y.re, σ.symm y.imI, σ.symm y.imJ, σ.symm y.imK⟩, ?_⟩
    ext <;> simp [qmap]

variable {R : Place} (hR : R.asIdeal = Q)

/-- The explicit splitting `D_Q ≅ M₂(ℚ₂)`. -/
noncomputable def e1 : LocalD R ≃+* Matrix (Fin 2) (Fin 2) ℚ_[2] :=
  RingEquiv.ofBijective ((basisQ2.liftHom : ℍ[ℚ_[2], -1, -3] →ₐ[ℚ_[2]] _).toRingHom.comp
    (qmap (sigma1 hR : LocalField R →+* ℚ_[2])))
    (basisQ2_bijective.comp (qmap_bijective (sigma1 hR)))

lemma e1_apply (q : LocalD R) : e1 hR q =
    sigma1 hR q.re • (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) + sigma1 hR q.imI • matI +
      sigma1 hR q.imJ • matJ + sigma1 hR q.imK • (matI * matJ) := by
  simp [e1, qmap, QuaternionAlgebra.Basis.lift, basisQ2, Algebra.algebraMap_eq_smul_one]

lemma e1_localize (x : D) : e1 hR (localize R x) = psi x := by
  rw [e1_apply]; simp only [localize, sigma1_alg]; rfl

lemma e1_alg (t : LocalField R) : e1 hR (algebraMap (LocalField R) (LocalD R) t) =
    sigma1 hR t • (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) := by
  rw [e1_apply]; simp

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open WithZero Filter Topology

section Hensel
variable {K : Type*} [Field K] [Valued K ℤᵐ⁰]

lemma vK_two_le_one : Valued.v (2 : K) ≤ 1 := by
  rw [show (2:K) = 1 + 1 by norm_num]
  exact (Valuation.map_add _ _ _).trans (by simp)

lemma zm_eventually_lt (C ε : ℤᵐ⁰) (hε : ε ≠ 0) : ∃ N : ℕ, ∀ n ≥ N, C * exp (-(n:ℤ)) < ε := by
  by_cases hC : C = 0
  · exact ⟨0, fun n _ => by simpa [hC] using zero_lt_iff.2 hε⟩
  refine ⟨(log C - log ε + 1).toNat, fun n hn => ?_⟩
  rw [← exp_log hC, ← exp_log hε, ← exp_add, exp_lt_exp]
  have := Int.self_le_toNat (log C - log ε + 1)
  omega

noncomputable def newton (c a : K) : ℕ → K
  | 0 => a
  | n+1 => newton c a n - (newton c a n ^ 2 - c) / (2 * newton c a n)

lemma newton_inv (c a : K) (ha : a ≠ 0) (h2 : (2:K) ≠ 0)
    (h : Valued.v (a^2 - c) < Valued.v (2*a) ^ 2) (n : ℕ) :
    Valued.v (newton c a n) = Valued.v a ∧
    Valued.v (newton c a n ^ 2 - c) ≤ Valued.v (2*a)^2 * exp (-((n:ℤ)+1)) := by
  have hρ : Valued.v (2*a)^2 ≠ 0 :=
    pow_ne_zero _ (by rw [map_mul]; exact mul_ne_zero ((map_ne_zero _).2 h2) ((map_ne_zero _).2 ha))
  induction n with
  | zero =>
    refine ⟨rfl, ?_⟩
    simp only [newton, Nat.cast_zero, zero_add]
    rw [← lt_mul_exp_iff_le (mul_ne_zero hρ exp_ne_zero), mul_assoc, ← exp_add]; simpa using h
  | succ n ih =>
    obtain ⟨hv, he⟩ := ih
    set x := newton c a n with hx
    set e := x ^ 2 - c with he_def
    have hx0 : x ≠ 0 := by
      intro h0; rw [h0, map_zero] at hv; exact ha ((map_eq_zero _).1 hv.symm)
    have h2x : Valued.v (2*x) = Valued.v (2*a) := by rw [map_mul, map_mul, hv]
    have hstep : newton c a (n+1) = x - e / (2*x) := rfl
    have hsq : newton c a (n+1) ^ 2 - c = e^2 / (2*x)^2 := by
      rw [hstep]; field_simp; ring
    have hv2 : Valued.v (2:K) ≤ 1 := vK_two_le_one
    have hcorr : Valued.v (e / (2*x)) < Valued.v x := by
      rw [map_div₀, h2x, hv]
      have hpos : 0 < Valued.v (2*a) := zero_lt_iff.2 (by
        rw [map_mul]; exact mul_ne_zero ((map_ne_zero _).2 h2) ((map_ne_zero _).2 ha))
      rw [div_lt_iff₀ hpos]
      calc Valued.v e ≤ Valued.v (2*a)^2 * exp (-((n:ℤ)+1)) := he
        _ < Valued.v (2*a)^2 := by
          conv_rhs => rw [← mul_one (Valued.v (2*a)^2)]
          exact mul_lt_mul_of_pos_left (by rw [← exp_zero, exp_lt_exp]; omega) (zero_lt_iff.2 hρ)
        _ = Valued.v (2*a) * Valued.v (2*a) := sq _
        _ ≤ Valued.v a * Valued.v (2*a) := by
          refine mul_le_mul' ?_ le_rfl
          rw [map_mul]; exact (mul_le_mul' hv2 le_rfl).trans (by rw [one_mul])
    refine ⟨?_, ?_⟩
    · rw [hstep, sub_eq_add_neg, Valuation.map_add_eq_of_lt_left, hv]
      rw [Valuation.map_neg]; exact hcorr
    · rw [hsq, map_div₀, map_pow, map_pow, h2x]
      rw [div_le_iff₀ (zero_lt_iff.2 hρ)]
      calc Valued.v e ^ 2 ≤ (Valued.v (2*a)^2 * exp (-((n:ℤ)+1)))^2 := pow_le_pow_left₀ zero_le he 2
        _ = Valued.v (2*a)^2 * exp (-((n:ℤ)+1+1)) * Valued.v (2*a)^2 * exp (-(n:ℤ)) := by
          rw [mul_pow, ← exp_nsmul, mul_assoc (Valued.v (2*a)^2 * exp _), mul_mul_mul_comm, ← exp_add]
          congr 1
          · exact pow_two _
          · congr 1; rw [nsmul_eq_mul]; push_cast; ring
        _ ≤ Valued.v (2*a)^2 * exp (-((n:ℤ)+1+1)) * Valued.v (2*a)^2 := by
          conv_rhs => rw [← mul_one (Valued.v (2*a)^2 * exp (-((n:ℤ)+1+1)) * Valued.v (2*a)^2)]
          exact mul_le_mul' le_rfl (by rw [← exp_zero, exp_le_exp]; omega)
        _ = _ := by push_cast; ring_nf

lemma newton_step (c a : K) (ha : a ≠ 0) (h2 : (2:K) ≠ 0)
    (h : Valued.v (a^2 - c) < Valued.v (2*a) ^ 2) (n : ℕ) :
    Valued.v (newton c a (n+1) - newton c a n) ≤ Valued.v (2*a) * exp (-((n:ℤ)+1)) := by
  obtain ⟨hv, he⟩ := newton_inv c a ha h2 h n
  have hpos : 0 < Valued.v (2*a) := zero_lt_iff.2 (by
    rw [map_mul]; exact mul_ne_zero ((map_ne_zero _).2 h2) ((map_ne_zero _).2 ha))
  have : newton c a (n+1) - newton c a n =
      -((newton c a n ^ 2 - c) / (2 * newton c a n)) := by
    rw [show newton c a (n+1) = newton c a n - (newton c a n ^ 2 - c) / (2 * newton c a n) from rfl]
    ring
  rw [this, Valuation.map_neg, map_div₀, map_mul, hv, ← map_mul, div_le_iff₀ hpos]
  calc _ ≤ _ := he
    _ = _ := by rw [pow_two, mul_right_comm]

lemma newton_tail (c a : K) (ha : a ≠ 0) (h2 : (2:K) ≠ 0)
    (h : Valued.v (a^2 - c) < Valued.v (2*a) ^ 2) (N m : ℕ) :
    Valued.v (newton c a (N+m) - newton c a N) ≤ Valued.v (2*a) * exp (-((N:ℤ)+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show newton c a (N + (m+1)) - newton c a N =
      (newton c a (N+m+1) - newton c a (N+m)) + (newton c a (N+m) - newton c a N) by
        rw [← add_assoc]; ring]
    refine Valuation.map_add_le _ ((newton_step c a ha h2 h (N+m)).trans ?_) ih
    exact mul_le_mul' le_rfl (by rw [exp_le_exp]; push_cast; omega)

open MonoidWithZeroHom.ValueGroup₀ in
lemma emb_unit_ne_zero_H (γ : (MonoidWithZeroHom.ValueGroup₀
    (.ofClass (Valued.v : Valuation K ℤᵐ⁰)))ˣ) : embedding γ.1 ≠ 0 := by
  intro h0
  exact γ.ne_zero (embedding_strictMono.injective (h0.trans (map_zero _).symm))

lemma newton_cauchy (c a : K) (ha : a ≠ 0) (h2 : (2:K) ≠ 0)
    (h : Valued.v (a^2 - c) < Valued.v (2*a) ^ 2) : CauchySeq (newton c a) := by
  rw [CauchySeq, Valued.cauchy_iff]
  refine ⟨inferInstance, fun γ => ?_⟩
  obtain ⟨N, hN⟩ := zm_eventually_lt (Valued.v (2*a) * exp (-1)) _ (emb_unit_ne_zero_H γ)
  refine ⟨newton c a '' Set.Ici N, Filter.image_mem_map (Filter.Ici_mem_atTop N), ?_⟩
  rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩
  rw [Valuation.restrict_lt_iff_lt_embedding]
  have hb : ∀ k ≥ N, Valued.v (newton c a k - newton c a N) ≤ Valued.v (2*a) * exp (-((N:ℤ)+1)) := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact newton_tail c a ha h2 h N j
  have hlt : Valued.v (2*a) * exp (-((N:ℤ)+1)) < MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
    have := hN N le_rfl
    rwa [mul_assoc, ← exp_add, show (-1 : ℤ) + -(N:ℤ) = -((N:ℤ)+1) by ring] at this
  rw [show newton c a n - newton c a m = (newton c a n - newton c a N) - (newton c a m - newton c a N) by ring]
  exact lt_of_le_of_lt (Valuation.map_sub_le _ (hb n hn) (hb m hm)) hlt

theorem exists_sqrt_of_approx [CompleteSpace K] (c a : K) (ha : a ≠ 0) (h2 : (2:K) ≠ 0)
    (h : Valued.v (a^2 - c) < Valued.v (2*a) ^ 2) : ∃ x : K, x ^ 2 = c := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (newton_cauchy c a ha h2 h)
  refine ⟨L, ?_⟩
  have h1 : Tendsto (fun n => newton c a n ^ 2 - c) atTop (𝓝 (L^2 - c)) :=
    (hL.pow 2).sub tendsto_const_nhds
  have h0 : Tendsto (fun n => newton c a n ^ 2 - c) atTop (𝓝 0) := by
    rw [(Valued.hasBasis_nhds_zero K ℤᵐ⁰).tendsto_right_iff]
    intro γ _
    obtain ⟨N, hN⟩ := zm_eventually_lt (Valued.v (2*a)^2 * exp (-1)) _ (emb_unit_ne_zero_H γ)
    filter_upwards [Filter.Ici_mem_atTop N] with n hn
    show _ < _
    rw [Valuation.restrict_lt_iff_lt_embedding]
    refine lt_of_le_of_lt (newton_inv c a ha h2 h n).2 ?_
    have := hN n hn
    rwa [mul_assoc, ← exp_add, show (-1 : ℤ) + -(n:ℤ) = -((n:ℤ)+1) by ring] at this
  exact sub_eq_zero.1 (tendsto_nhds_unique h1 h0)

end Hensel
end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical IsDedekindDomain WithZero Filter Topology
open scoped Quaternion

lemma not_sq_mod8 (y w : ℤ_[2]) (h : y^2 = w^2 + 2) : False := by
  have := congrArg (PadicInt.toZModPow 3) h
  simp only [map_pow, map_add, map_ofNat] at this
  revert this
  generalize PadicInt.toZModPow 3 y = a
  generalize PadicInt.toZModPow 3 w = b
  revert a b; decide

lemma norm_le_one_of_sq (u s : ℚ_[2]) (h : s^2 = 1 + 8*u^2) : ‖u‖ ≤ 1 := by
  by_contra hu; push Not at hu
  have hu0 : u ≠ 0 := by rintro rfl; norm_num at hu
  have hw : ‖u⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hu
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1
    (mem_span_two_of_norm (z := (⟨u⁻¹, hw.le⟩ : ℤ_[2])) (by exact hw))
  have hw' : u⁻¹ = 2 * (c : ℚ_[2]) := by
    have := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) hc
    simp at this; rw [← this]; ring
  have hy : (s * u⁻¹ / 2)^2 = (c : ℚ_[2])^2 + 2 := by
    have h1 : (s * u⁻¹)^2 = u⁻¹^2 + 8 := by
      rw [mul_pow, h]; field_simp
    rw [div_pow, h1, hw']; ring
  have hyn : ‖s * u⁻¹ / 2‖ ≤ 1 := by
    have h2 : ‖s * u⁻¹ / 2‖^2 ≤ 1 := by
      rw [← norm_pow, hy, show (c : ℚ_[2])^2 + 2 = ((c^2 + 2 : ℤ_[2]) : ℚ_[2]) by push_cast; rfl,
        ← PadicInt.norm_def]
      exact PadicInt.norm_le_one _
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h2
  apply not_sq_mod8 ⟨_, hyn⟩ c
  apply PadicInt.ext
  push_cast
  exact hy

lemma scalar_of_comm (M : Matrix (Fin 2) (Fin 2) ℚ_[2]) (h : ∀ X, M * X = X * M) :
    M = M 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) := by
  have h1 := h !![0, 1; 0, 0]; have h2 := h !![0, 0; 1, 0]
  have a1 := congrFun (congrFun h1 0) 0; have a2 := congrFun (congrFun h1 0) 1
  have a3 := congrFun (congrFun h2 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a1 a2 a3
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, ← a1, a2, a3]

variable {R : Place}

lemma local_sq (hR : R.asIdeal = Q) (t : LocalField R) (ht : Valued.v t ≤ 1) : ∃ s, s^2 = 1 + 8*t^2 := by
  have h2 : (2 : LocalField R) ≠ 0 := by
    rw [← map_ofNat (algebraMap F (LocalField R)) 2]
    exact (map_ne_zero _).2 two_ne_zero
  have hv2 : Valued.v (2 : LocalField R) < 1 := lt_of_le_of_lt (v2_facts R hR).1
    (by rw [← exp_zero, exp_lt_exp]; norm_num)
  have hv0 : Valued.v (2 : LocalField R) ≠ 0 := (map_ne_zero _).2 h2
  apply exists_sqrt_of_approx _ 1 one_ne_zero h2
  rw [show (1 : LocalField R)^2 - (1 + 8*t^2) = -(2^3 * t^2) by ring, Valuation.map_neg, map_mul,
    map_pow, map_pow, mul_one]
  calc Valued.v (2 : LocalField R)^3 * Valued.v t^2 ≤ Valued.v (2 : LocalField R)^3 * 1 :=
        mul_le_mul' le_rfl (pow_le_one₀ zero_le ht)
    _ = Valued.v (2 : LocalField R)^2 * Valued.v (2 : LocalField R) := by rw [mul_one, pow_succ]
    _ < Valued.v (2 : LocalField R)^2 * 1 :=
        mul_lt_mul_of_pos_left hv2 (zero_lt_iff.2 (pow_ne_zero _ hv0))
    _ = _ := mul_one _

lemma ringHom_bounded (hR : R.asIdeal = Q) (τ : LocalField R →+* ℚ_[2]) (t : LocalField R) (ht : Valued.v t ≤ 1) :
    ‖τ t‖ ≤ 1 := by
  obtain ⟨s, hs⟩ := local_sq hR t ht
  apply norm_le_one_of_sq (τ t) (τ s)
  rw [← map_pow, hs]; simp [map_ofNat]

lemma ringHom_continuous (hR : R.asIdeal = Q) (τ : LocalField R →+* ℚ_[2]) : Continuous τ := by
  have h2 : (2 : LocalField R) ≠ 0 := by
    rw [← map_ofNat (algebraMap F (LocalField R)) 2]
    exact (map_ne_zero _).2 two_ne_zero
  apply continuous_of_continuousAt_zero τ.toAddMonoidHom
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2:ℝ)⁻¹ < 1)
  have hopen : IsOpen {t : LocalField R | Valued.v (t * ((2:LocalField R)^n)⁻¹) < 1} := by
    have h1 : IsOpen {x : LocalField R | Valued.v x < 1} := by
      have := @Valued.isOpen_ball (LocalField R) _ ℤᵐ⁰ _ _ 1
      convert this using 2
      funext x; exact propext (Valuation.restrict_lt_one_iff (Valued.v : Valuation (LocalField R) ℤᵐ⁰)).symm
    exact h1.preimage (continuous_id.mul continuous_const)
  filter_upwards [hopen.mem_nhds (by simp)] with t ht
  have hb := ringHom_bounded hR τ _ ht.le
  rw [map_mul, map_inv₀, map_pow, map_ofNat, norm_mul, norm_inv, norm_pow] at hb
  have h2n : ‖(2:ℚ_[2])‖ = 2⁻¹ := by
    rw [← coe_two_Zp, ← PadicInt.norm_def, norm_two_Zp]; norm_num
  rw [h2n, inv_pow, inv_inv] at hb
  show dist (τ t) 0 < ε
  rw [dist_zero_right]
  calc ‖τ t‖ ≤ 2⁻¹ ^ n := by
        rw [inv_pow]; have := mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ (2^n)⁻¹)
        rwa [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one, one_mul] at this
    _ < ε := hn

lemma alg_eq_localize (k : F) : algebraMap (LocalField R) (LocalD R) (algebraMap F (LocalField R) k) =
    localize R (algebraMap F D k) := by
  ext <;> simp [localize]

lemma psi_alg (k : F) : psi (algebraMap F D k) = embedDyadic k • (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) := by
  simp [psi, embedDyadic]

lemma psi_qi : psi qi = matI := by simp [psi, qi, embedDyadic, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
lemma psi_qj : psi qj = matJ := by simp [psi, qj, embedDyadic, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
lemma psi_qk : psi qk = matI * matJ := by simp [psi, qk, embedDyadic, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

lemma decomp_local (q : LocalD R) : q = algebraMap _ (LocalD R) q.re +
    algebraMap _ (LocalD R) q.imI * localize R qi + algebraMap _ (LocalD R) q.imJ * localize R qj +
    algebraMap _ (LocalD R) q.imK * localize R qk := by
  ext <;> simp [localize, qi, qj, qk]

theorem splitting_unique (hR : R.asIdeal = Q) (e' : LocalD R ≃+* Matrix (Fin 2) (Fin 2) ℚ_[2])
    (he : ∀ x, e' (localize R x) = psi x) : ∀ q, e' q = e1 hR q := by
  have hsc : ∀ t, e' (algebraMap (LocalField R) (LocalD R) t) =
      (e' (algebraMap _ (LocalD R) t) 0 0) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) := fun t =>
    scalar_of_comm _ (fun X => by
      obtain ⟨y, rfl⟩ := e'.surjective X
      rw [← map_mul, ← map_mul, Algebra.commutes])
  let τ : LocalField R →+* ℚ_[2] :=
    { toFun := fun t => e' (algebraMap _ (LocalD R) t) 0 0
      map_one' := by simp
      map_mul' := fun s t => by
        simp only [map_mul]; rw [hsc s, hsc t]; simp [mul_comm]
      map_zero' := by simp
      map_add' := fun s t => by simp [map_add] }
  have hτ : ∀ t, e' (algebraMap _ (LocalD R) t) = τ t • (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) := hsc
  have hτF : ∀ k, τ (algebraMap F _ k) = sigma1 hR (algebraMap F _ k) := fun k => by
    show e' _ 0 0 = _
    rw [alg_eq_localize, he, psi_alg, sigma1_alg]; simp
  have hτσ : (τ : LocalField R → ℚ_[2]) = sigma1 hR :=
    (HeightOneSpectrum.denseRange_algebraMap (K := F) (v := R)).equalizer
      (ringHom_continuous hR τ) (continuous_sigma1 hR) (funext hτF)
  intro q
  conv_lhs => rw [decomp_local q]
  simp only [map_add, map_mul, hτ, he, psi_qi, psi_qj, psi_qk]
  rw [e1_apply]
  have h' : ∀ t, τ t = sigma1 hR t := fun t => congrFun hτσ t
  simp only [h', Matrix.smul_mul, one_mul]

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical IsDedekindDomain
open scoped Quaternion

local notation "α" => (alpha : ℚ_[2])
local notation "ζ" => (zeta : ℚ_[2])

lemma alpha_rel : α^2 + 3*α - 2 = 0 := by
  have h := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) alpha_spec.1
  simpa using h

noncomputable def psiB : Fin 4 → Matrix (Fin 2) (Fin 2) ℚ_[2] :=
  ![1, matI, !![0, -1; 1, 1],
    !![(-4*α + ζ - 4)/3, (-2*α + 2*ζ - 2)/3; (2*α + ζ + 2)/3, (-2*α - ζ - 5)/3]]

lemma psi_add (x y : D) : psi (x + y) = psi x + psi y := by
  simp only [psi, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
    QuaternionAlgebra.imK_add, embed_add, add_smul]; abel

lemma psi_smul (c : F) (x : D) : psi (c • x) = embedDyadic c • psi x := by
  simp only [psi, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
    QuaternionAlgebra.imK_smul, smul_eq_mul, embed_mul, mul_smul, smul_add]

lemma ed_half : embedDyadic (1/2 : F) = 1/2 := by
  rw [show (1/2 : F) = ((1/2 : ℚ) : F) by push_cast; rfl, ed_rat]; push_cast; rfl
lemma ed_sixth : embedDyadic (1/6 : F) = 1/6 := by
  rw [show (1/6 : F) = ((1/6 : ℚ) : F) by push_cast; rfl, ed_rat]; push_cast; rfl
lemma ed_r : embedDyadic r = 2*α + 3 := by
  simp [embedDyadic, r]
lemma ed_one : embedDyadic 1 = 1 := by
  simp [embedDyadic, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

lemma psi_orderBasis (k : Fin 4) : psi (orderBasis k) = psiB k := by
  have ha := alpha_rel
  fin_cases k
  · simp [psi, orderBasis, psiB, embedDyadic, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  · exact psi_qi
  · show psi ((1 / 2 : F) • (1 + qj)) = !![0, -1; 1, 1]
    rw [psi_smul, psi_add, psi_qj, ed_half, show (1 : D) = algebraMap F D 1 by simp, psi_alg, ed_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [matJ] <;> norm_num
  · show psi ((1 / 2 : F) • (qi - scalar r) + (1 / 6 : F) • (qk + r • qj)) =
      !![(-4*α + ζ - 4)/3, (-2*α + 2*ζ - 2)/3; (2*α + ζ + 2)/3, (-2*α - ζ - 5)/3]
    rw [psi_add, psi_smul, psi_smul, sub_eq_add_neg, psi_add, psi_add, psi_smul, psi_qi, psi_qk, psi_qj,
      ed_half, ed_sixth, ed_r, show -scalar r = algebraMap F D (-r) by simp [scalar], psi_alg,
      embed_neg, ed_r]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matI, matJ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

local notation "αZ" => (alpha : ℤ_[2])
local notation "ζZ" => (zeta : ℤ_[2])

/-- `ℤ₂`-coordinates of a matrix in the basis `psiB`. -/
noncomputable def Ck (m : Matrix (Fin 2) (Fin 2) ℤ_[2]) : Fin 4 → ℤ_[2] :=
  ![(m 0 0 * (-8*αZ*ζZ - 4*αZ - 12*ζZ - 5) + m 0 1 * (4*αZ*ζZ + 8*αZ + 6*ζZ + 13) +
      m 1 0 * (-4*αZ*ζZ + 4*αZ - 6*ζZ + 5) + m 1 1 * (8*αZ*ζZ + 4*αZ + 12*ζZ + 8)) * u3,
    (m 0 0 * (3*ζZ) + m 0 1 * (-3*ζZ - 3) + m 1 0 * (-3) + m 1 1 * (-3*ζZ)) * u3,
    (m 0 0 * (4*αZ*ζZ + 2*αZ + 6*ζZ + 4) + m 0 1 * (-2*αZ*ζZ - 4*αZ - 3*ζZ - 8) +
      m 1 0 * (2*αZ*ζZ - 2*αZ + 3*ζZ - 1) + m 1 1 * (-4*αZ*ζZ - 2*αZ - 6*ζZ - 4)) * u3,
    (m 0 0 * (-6*ζZ - 3) + m 0 1 * (3*ζZ + 6) + m 1 0 * (3 - 3*ζZ) + m 1 1 * (6*ζZ + 3)) * u3]

lemma decomp_Z2 (m : Matrix (Fin 2) (Fin 2) ℤ_[2]) :
    (fun i j => ((m i j : ℤ_[2]) : ℚ_[2])) = ∑ k, ((Ck m k : ℤ_[2]) : ℚ_[2]) • psiB k := by
  have hz := zeta_rel
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, psiB, matI, Ck, coe_u3]
  · linear_combination -(-2*((m 0 0 : ℤ_[2]) : ℚ_[2])/3 + ((m 0 1 : ℤ_[2]) : ℚ_[2])/3 - ((m 1 0 : ℤ_[2]) : ℚ_[2])/3 + 2*((m 1 1 : ℤ_[2]) : ℚ_[2])/3) * hz
  · linear_combination -(-((m 0 0 : ℤ_[2]) : ℚ_[2])/3 - ((m 0 1 : ℤ_[2]) : ℚ_[2])/3 - 2*((m 1 0 : ℤ_[2]) : ℚ_[2])/3 + ((m 1 1 : ℤ_[2]) : ℚ_[2])/3) * hz
  · linear_combination -(((m 0 0 : ℤ_[2]) : ℚ_[2])/3 - 2*((m 0 1 : ℤ_[2]) : ℚ_[2])/3 - ((m 1 0 : ℤ_[2]) : ℚ_[2])/3 - ((m 1 1 : ℤ_[2]) : ℚ_[2])/3) * hz
  · linear_combination -(2*((m 0 0 : ℤ_[2]) : ℚ_[2])/3 - ((m 0 1 : ℤ_[2]) : ℚ_[2])/3 + ((m 1 0 : ℤ_[2]) : ℚ_[2])/3 - 2*((m 1 1 : ℤ_[2]) : ℚ_[2])/3) * hz

lemma norm_le_of_eq {x : ℚ_[2]} (z : ℤ_[2]) (h : x = z) : ‖x‖ ≤ 1 := by
  rw [h]; exact PadicInt.norm_le_one z

lemma psiB_int (k : Fin 4) (i j : Fin 2) : ‖psiB k i j‖ ≤ 1 := by
  fin_cases k
  · fin_cases i <;> fin_cases j <;> simp [psiB, Matrix.one_apply]
  · fin_cases i <;> fin_cases j <;> simp [psiB, matI]
    · exact norm_le_of_eq (1 + zeta) (by push_cast; rfl)
    · exact norm_le_of_eq zeta rfl
  · fin_cases i <;> fin_cases j <;> simp [psiB]
  · fin_cases i <;> fin_cases j <;> simp only [psiB]
    · exact norm_le_of_eq ((-4*alpha + zeta - 4) * u3) (by push_cast [coe_u3]; simp; ring)
    · exact norm_le_of_eq ((-2*alpha + 2*zeta - 2) * u3) (by push_cast [coe_u3]; simp; ring)
    · exact norm_le_of_eq ((2*alpha + zeta + 2) * u3) (by push_cast [coe_u3]; simp; ring)
    · exact norm_le_of_eq ((-2*alpha - zeta - 5) * u3) (by push_cast [coe_u3]; simp; ring)

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical IsDedekindDomain Topology
open scoped Quaternion

variable {R : Place}

lemma localize_add_H (x y : D) : localize R (x + y) = localize R x + localize R y := by
  ext <;> simp [localize]

lemma localize_smul_H (c : F) (x : D) :
    localize R (c • x) = algebraMap F (LocalField R) c • localize R x := by
  ext <;> simp [localize, Algebra.smul_def]

lemma continuous_tuple_local :
    Continuous (QuaternionAlgebra.equivTuple (-1 : LocalField R) 0 (-3)) :=
  continuous_induced_dom

lemma continuous_re_local : Continuous (fun q : LocalD R => q.re) :=
  (continuous_apply 0).comp continuous_tuple_local
lemma continuous_imI_local : Continuous (fun q : LocalD R => q.imI) :=
  (continuous_apply 1).comp continuous_tuple_local
lemma continuous_imJ_local : Continuous (fun q : LocalD R => q.imJ) :=
  (continuous_apply 2).comp continuous_tuple_local
lemma continuous_imK_local : Continuous (fun q : LocalD R => q.imK) :=
  (continuous_apply 3).comp continuous_tuple_local

lemma continuous_e1 (hR : R.asIdeal = Q) : Continuous (e1 hR) := by
  have : (e1 hR : LocalD R → Matrix (Fin 2) (Fin 2) ℚ_[2]) = fun q =>
      sigma1 hR q.re • (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) + sigma1 hR q.imI • matI +
      sigma1 hR q.imJ • matJ + sigma1 hR q.imK • (matI * matJ) := funext (e1_apply hR)
  rw [this]
  have hs := continuous_sigma1 hR
  exact ((((hs.comp continuous_re_local).smul continuous_const).add
    ((hs.comp continuous_imI_local).smul continuous_const)).add
    ((hs.comp continuous_imJ_local).smul continuous_const)).add
    ((hs.comp continuous_imK_local).smul continuous_const)

/-- Local quaternion with prescribed `ℤ₂`-coordinates in the order basis. -/
noncomputable def fLoc (hR : R.asIdeal = Q) (c : Fin 4 → ℤ_[2]) : LocalD R :=
  ∑ k, (sigma1 hR).symm (c k : ℚ_[2]) • localize R (orderBasis k)

lemma continuous_fLoc (hR : R.asIdeal = Q) : Continuous (fLoc hR) := by
  apply continuous_induced_rng.2
  have : (fun c => (QuaternionAlgebra.equivTuple (-1 : LocalField R) 0 (-3)).toFun (fLoc hR c)) =
      fun c => ∑ k, (sigma1 hR).symm (c k : ℚ_[2]) •
        QuaternionAlgebra.equivTuple (-1 : LocalField R) 0 (-3) (localize R (orderBasis k)) := by
    funext c
    show QuaternionAlgebra.linearEquivTuple (-1 : LocalField R) 0 (-3) (fLoc hR c) = _
    simp only [fLoc, map_sum, map_smul]; rfl
  rw [Function.comp_def, this]
  refine continuous_finsetSum _ (fun k _ => ?_)
  exact (((continuous_sigma1_symm hR).comp
    (continuous_subtype_val.comp (continuous_apply k)))).smul continuous_const

lemma e1_smul (hR : R.asIdeal = Q) (t : LocalField R) (q : LocalD R) :
    e1 hR (t • q) = sigma1 hR t • e1 hR q := by
  rw [Algebra.smul_def, map_mul, e1_alg, Matrix.smul_mul, one_mul]

lemma e1_fLoc (hR : R.asIdeal = Q) (c : Fin 4 → ℤ_[2]) :
    e1 hR (fLoc hR c) = ∑ k, (c k : ℚ_[2]) • psiB k := by
  simp only [fLoc, map_sum, e1_smul, RingEquiv.apply_symm_apply, e1_localize, psi_orderBasis]

lemma fLoc_int (hR : R.asIdeal = Q) (n : Fin 4 → ℤ) :
    fLoc hR (fun k => (n k : ℤ_[2])) ∈ localize R '' (orderLattice : Set D) := by
  refine ⟨∑ k, (n k : F) • orderBasis k, ?_, ?_⟩
  · refine Submodule.sum_mem _ (fun k _ => ?_)
    rw [show (n k : F) • orderBasis k = (n k : OF) • orderBasis k by
      rw [← algebraMap_smul F (n k : OF) (orderBasis k)]; simp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · have hk : ∀ k, (sigma1 hR).symm (((n k : ℤ_[2]) : ℚ_[2])) = algebraMap F (LocalField R) (n k : F) := by
      intro k; push_cast; rw [map_intCast, map_intCast]
    simp only [fLoc, Fin.sum_univ_four, localize_add_H, localize_smul_H, hk]

lemma norm_sum_mul_le {ι : Type*} (s : Finset ι) (a b : ι → ℚ_[2]) (ha : ∀ k, ‖a k‖ ≤ 1)
    (hb : ∀ k, ‖b k‖ ≤ 1) : ‖∑ k ∈ s, a k * b k‖ ≤ 1 := by
  apply Finset.sum_induction _ (fun x : ℚ_[2] => ‖x‖ ≤ 1)
  · intro x y hx hy; exact (Padic.nonarchimedean x y).trans (max_le hx hy)
  · simp
  · intro k _; rw [norm_mul]; exact mul_le_one₀ (ha k) (norm_nonneg _) (hb k)

theorem e1_image (hR : R.asIdeal = Q) :
    e1 hR '' completed (orderLattice : Set D) R = {a | ∀ i j, ‖a i j‖ ≤ 1} := by
  have hclosed : IsClosed {a : Matrix (Fin 2) (Fin 2) ℚ_[2] | ∀ i j, ‖a i j‖ ≤ 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le ((continuous_apply j).comp (continuous_apply i)).norm continuous_const
  apply Set.Subset.antisymm
  · rintro _ ⟨q, hq, rfl⟩
    have h1 := image_closure_subset_closure_image (continuous_e1 hR) ⟨q, hq, rfl⟩
    refine closure_minimal ?_ hclosed h1
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun OF).1 hx
    intro i j
    rw [e1_localize]
    have hpsi : psi (∑ k, c k • orderBasis k) = ∑ k, embedDyadic (c k : F) • psiB k := by
      have hk : ∀ k, psi (c k • orderBasis k) = embedDyadic (c k : F) • psiB k := by
        intro k; rw [← algebraMap_smul F (c k) (orderBasis k), psi_smul, psi_orderBasis]
      simp only [Fin.sum_univ_four, psi_add, hk]
    rw [hpsi, Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact norm_sum_mul_le _ _ _ (fun k => norm_ed_le (c k)) (fun k => psiB_int k i j)
  · intro a ha
    let m : Matrix (Fin 2) (Fin 2) ℤ_[2] := fun i j => ⟨a i j, ha i j⟩
    have hdec := decomp_Z2 m
    refine ⟨fLoc hR (Ck m), ?_, ?_⟩
    · have hd : DenseRange (Pi.map (fun (_ : Fin 4) (n : ℤ) => (n : ℤ_[2]))) :=
        DenseRange.piMap (fun _ => PadicInt.denseRange_intCast)
      have h1 := image_closure_subset_closure_image (continuous_fLoc hR) ⟨Ck m, hd (Ck m), rfl⟩
      refine closure_mono ?_ h1
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact fLoc_int hR n
    · rw [e1_fLoc, ← hdec]

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical IsDedekindDomain
open scoped Quaternion

lemma det_formula (a b c d : ℚ_[2]) :
    Matrix.det (a • (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) + b • matI + c • matJ + d • (matI * matJ)) =
      a^2 + b^2 + 3*c^2 + 3*d^2 := by
  have hz := zeta_rel
  rw [Matrix.det_fin_two]
  simp [matI, matJ, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (-(b^2) - 3*d^2) * hz

lemma trace_formula (a b c d : ℚ_[2]) :
    Matrix.trace (a • (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) + b • matI + c • matJ + d • (matI * matJ)) =
      2 * a := by
  simp [Matrix.trace_fin_two, matI, matJ, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem dyadic_splitting_H :
  ∀ R : Place, R.asIdeal = Q →
    ∃ e : LocalD R ≃+* Matrix (Fin 2) (Fin 2) ℚ_[2],
      (∀ x, e (localize R x) = psi x) ∧
      (∀ x, localSplitting R x = e x) ∧
      e '' completed (orderLattice : Set D) R = {a | ∀ i j, ‖a i j‖ ≤ 1} ∧
      (∀ x, Matrix.det (e x) = (e (algebraMap (LocalField R) (LocalD R) (localNrd R x))) 0 0) ∧
      (∀ x, Matrix.trace (e x) = (e (algebraMap (LocalField R) (LocalD R) (localTrd R x))) 0 0) := by
  intro R hR
  refine ⟨e1 hR, e1_localize hR, ?_, e1_image hR, ?_, ?_⟩
  · intro x
    have h : ∃ e : LocalD R ≃+* Matrix (Fin 2) (Fin 2) ℚ_[2], ∀ x, e (localize R x) = psi x :=
      ⟨e1 hR, e1_localize hR⟩
    unfold localSplitting
    rw [dif_pos h]
    exact splitting_unique hR h.choose h.choose_spec x
  · intro x
    rw [e1_alg, e1_apply, det_formula]
    simp [localNrd, map_ofNat]
  · intro x
    rw [e1_alg, e1_apply, trace_formula]
    simp [localTrd, map_ofNat]

end RamanujanLiftTower136.Tower

open RamanujanLiftTower136.Tower in
theorem solution :
  ∀ R : Place, R.asIdeal = Q →
    ∃ e : LocalD R ≃+* Matrix (Fin 2) (Fin 2) ℚ_[2],
      (∀ x, e (localize R x) = psi x) ∧
      (∀ x, localSplitting R x = e x) ∧
      e '' completed (orderLattice : Set D) R = {a | ∀ i j, ‖a i j‖ ≤ 1} ∧
      (∀ x, Matrix.det (e x) = (e (algebraMap (LocalField R) (LocalD R) (localNrd R x))) 0 0) ∧
      (∀ x, Matrix.trace (e x) = (e (algebraMap (LocalField R) (LocalD R) (localTrd R x))) 0 0) :=
  dyadic_splitting_H
