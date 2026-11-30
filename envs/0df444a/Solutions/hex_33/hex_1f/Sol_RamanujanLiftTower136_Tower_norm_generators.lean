-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.norm_generators
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:50:58.515422+00:00
-- url     : https://prove2.me/submissions/b1edcfd5-b862-4779-ad2c-4d55cc8d0d1f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_00.hex_90.Def_RamanujanLiftTower136_Tower_Graphs
import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals
import Theorems.hex_5a.hex_e5.Thm_RamanujanLiftTower136_Tower_norm_generators_count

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
open Classical QuadraticAlgebra Polynomial

lemma exists_root (p : ℕ) (hp : admissible p) : ∃ s : ℕ, s < p ∧ (((s : ℤ))^2 - s - 4) % (p : ℤ) = 0 := by
  obtain ⟨hpr, hp17⟩ := hp
  have := Fact.mk hpr
  have hp2 : p ≠ 2 := by intro h; subst h; norm_num at hp17
  have h17 : IsSquare ((17 : ℕ) : ZMod p) := by
    have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 17) (q := p) (by norm_num) hp2]
    have : ((p : ℕ) : ZMod 17) = 1 := by
      rw [← ZMod.natCast_mod, hp17]; simp
    rw [this]; exact ⟨1, by simp⟩
  obtain ⟨t, ht⟩ := h17
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    have := hpr.two_le
    interval_cases p <;> simp_all
  set s0 : ZMod p := (1 + t) / 2
  have hs0 : s0^2 - s0 - 4 = 0 := by
    simp only [s0]; field_simp; push_cast at ht; linear_combination -ht
  refine ⟨s0.val, ZMod.val_lt s0, ?_⟩
  apply Int.emod_eq_zero_of_dvd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast; rw [ZMod.natCast_zmod_val]; exact hs0

lemma smallerRoot_spec (p : ℕ) (hp : admissible p) :
    smallerRoot p < p ∧ (((smallerRoot p : ℤ))^2 - smallerRoot p - 4) % (p : ℤ) = 0 := by
  obtain ⟨s, hs, hroot⟩ := exists_root p hp
  set S := (Finset.range p).filter (fun (s : ℕ) => ((s : ℤ)^2 - (s : ℤ) - 4) % (p : ℤ) = 0)
  have hne : S.Nonempty := ⟨s, by simp only [S, Finset.mem_filter, Finset.mem_range]; exact ⟨hs, hroot⟩⟩
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have hmS : m ∈ S := Finset.mem_of_min hm
  have : smallerRoot p = m := by
    unfold smallerRoot; rw [show ((Finset.range p).filter _).min = (m : WithTop ℕ) from hm]; rfl
  rw [this]; simp only [S, Finset.mem_filter, Finset.mem_range] at hmS; exact hmS


lemma root_zmod (p : ℕ) (hp : admissible p) :
    ((smallerRoot p : ZMod p))^2 - (smallerRoot p : ZMod p) - 4 = 0 := by
  have h := (smallerRoot_spec p hp).2
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (Int.dvd_of_emod_eq_zero h)
  push_cast at this; exact this

noncomputable def redP (p : ℕ) (hp : admissible p) : OF →+* ZMod p :=
  toZMod p (smallerRoot p) (root_zmod p hp)

lemma coe_natOF (n : ℕ) : ((n : OF) : F) = (n : F) := by push_cast; rfl

lemma p_mem_P (p : ℕ) : (p : OF) ∈ P p :=
  Ideal.subset_span (Or.inl (by simp))

lemma omega_sub_mem_P (p : ℕ) : omegaO - (smallerRoot p : OF) ∈ P p :=
  Ideal.subset_span (Or.inr (by
    rw [map_sub, map_natCast]; rfl))

lemma cu_nat (n : ℕ) : cu (n : OF) = n ∧ cv (n : OF) = 0 := by
  apply coords_eq; rw [coe_natOF]; ext <;> simp

lemma cu_omega_sub (s : ℕ) : cu (omegaO - (s : OF)) = -s ∧ cv (omegaO - (s : OF)) = 1 := by
  apply coords_eq
  rw [show ((omegaO - (s : OF) : OF) : F) = (omegaO : F) - ((s : OF) : F) from rfl, coe_natOF, coe_omegaO]
  ext <;> simp; ring

lemma P_le_ker (p : ℕ) (hp : admissible p) : P p ≤ RingHom.ker (redP p hp) := by
  unfold P; rw [Ideal.span_le]
  rintro x (hx | hx)
  · have : x = (p : OF) := by
      apply NumberField.RingOfIntegers.ext; rw [coe_natOF]; exact hx
    subst this
    show toZMod p _ _ (p : OF) = 0
    rw [toZMod_apply, (cu_nat p).1, (cu_nat p).2]; simp
  · have : x = omegaO - (smallerRoot p : OF) := by
      apply NumberField.RingOfIntegers.ext
      rw [show ((omegaO - (smallerRoot p : OF) : OF) : F) = (omegaO : F) - ((smallerRoot p : OF) : F) from rfl,
        coe_natOF]; exact hx
    subst this
    show toZMod p _ _ _ = 0
    rw [toZMod_apply, (cu_omega_sub _).1, (cu_omega_sub _).2]; simp

lemma mem_P_of (p : ℕ) (hp : admissible p) (x : OF) (hx : redP p hp x = 0) : x ∈ P p := by
  have hx' : ((cu x + cv x * smallerRoot p : ℤ) : ZMod p) = 0 := by
    push_cast; exact hx
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hx'
  have e : x = (k : OF) * (p : OF) + (cv x : OF) * (omegaO - (smallerRoot p : OF)) := by
    conv_lhs => rw [OF_eq_lin x]
    have : (cu x : OF) = (p : OF) * k - (cv x : OF) * (smallerRoot p : OF) := by
      have : cu x = p * k - cv x * smallerRoot p := by linarith
      rw [this]; push_cast; ring
    rw [this]; ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (p_mem_P p)) (Ideal.mul_mem_left _ _ (omega_sub_mem_P p))

lemma one_not_mem_P (p : ℕ) (hp : admissible p) : (1 : OF) ∉ P p := by
  intro h
  have := P_le_ker p hp h
  rw [RingHom.mem_ker, map_one] at this
  have : Fact (1 < p) := ⟨hp.1.one_lt⟩
  exact one_ne_zero (by assumption : (1 : ZMod p) = 0)

lemma P_ne_bot (p : ℕ) (hp : admissible p) : P p ≠ ⊥ := by
  intro h
  have := p_mem_P p
  rw [h, Ideal.mem_bot] at this
  have h0 : ((p : OF) : F) = 0 := by rw [this]; rfl
  rw [coe_natOF] at h0
  have : (p : F) ≠ 0 := by exact_mod_cast hp.1.ne_zero
  exact this h0


noncomputable def Nz (z : OF) : ℤ := (cu z)^2 + cu z * cv z - 4 * (cv z)^2

lemma Nz_cast (z : OF) : ((Nz z : ℤ) : ℚ) = QuadraticAlgebra.norm (z : F) := by
  rw [norm_coords, Nz]; push_cast; ring

lemma Nz_mul (z w : OF) : Nz (z * w) = Nz z * Nz w := by
  have : ((Nz (z * w) : ℤ) : ℚ) = ((Nz z * Nz w : ℤ) : ℚ) := by
    push_cast; rw [Nz_cast, Nz_cast, Nz_cast, show ((z * w : OF) : F) = (z : F) * (w : F) from rfl, map_mul]
  exact_mod_cast this

lemma tp_assoc (y : OF) (hy0 : y ≠ 0) : ∃ u : OF, IsUnit u ∧ totallyPositive ((u * y : OF) : F) := by
  have hyF : (y : F) ≠ 0 := by
    intro h; apply hy0; exact_mod_cast h
  have hN : tauPlus (y : F) * tauMinus (y : F) ≠ 0 := by
    rw [tau_prod]; exact_mod_cast norm_ne_zero' _ hyF
  have hp : tauPlus (y : F) ≠ 0 := left_ne_zero_of_mul hN
  have hm : tauMinus (y : F) ≠ 0 := right_ne_zero_of_mul hN
  have hs := four_lt_sqrt17
  have cm : ∀ u : OF, ((u * y : OF) : F) = (u : F) * (y : F) := fun u => rfl
  rcases hp.lt_or_gt with hp | hp <;> rcases hm.lt_or_gt with hm | hm
  · refine ⟨-1, isUnit_one.neg, ?_⟩
    have e : ((-1 : OF) : F) = ⟨-1, 0⟩ := by push_cast; ext <;> simp
    rw [cm, e]; constructor
    · rw [tauPlus_mul, (tau_mk _ _).1]; push_cast; nlinarith
    · rw [tauMinus_mul, (tau_mk _ _).2]; push_cast; nlinarith
  · refine ⟨-epsO, epsO_unit.neg, ?_⟩
    have e : ((-epsO : OF) : F) = ⟨-4, -1⟩ := by push_cast [coe_epsO]; ext <;> simp
    rw [cm, e]; constructor
    · rw [tauPlus_mul, (tau_mk _ _).1]; push_cast; nlinarith
    · rw [tauMinus_mul, (tau_mk _ _).2]; push_cast; nlinarith
  · refine ⟨epsO, epsO_unit, ?_⟩
    rw [cm, coe_epsO]; constructor
    · rw [tauPlus_mul, (tau_mk _ _).1]; push_cast; nlinarith
    · rw [tauMinus_mul, (tau_mk _ _).2]; push_cast; nlinarith
  · refine ⟨1, isUnit_one, ?_⟩
    rw [one_mul]; exact ⟨hp, hm⟩

lemma tp_norm_pos (z : OF) (hz : totallyPositive (z : F)) : 0 < Nz z := by
  have h := tau_prod (z : F)
  rw [← Nz_cast] at h
  have : (0 : ℝ) < ((Nz z : ℚ) : ℝ) := by rw [← h]; exact mul_pos hz.1 hz.2
  exact_mod_cast this

lemma isUnit_of_Nz_one (z : OF) (h : Nz z = 1) : IsUnit z := by
  apply isUnit_of_norm; left; rw [← Nz_cast, h]; simp

lemma prime_gen (p : ℕ) (hp : admissible p) :
    ∃ π : OF, totallyPositive (π : F) ∧ P p = Ideal.span {π} ∧ Nz π = p := by
  obtain ⟨y, hy0, hy⟩ := principal_of_ne_bot (P p) (P_ne_bot p hp)
  obtain ⟨u, hu, htp⟩ := tp_assoc y hy0
  refine ⟨u * y, htp, by rw [hy, Ideal.span_singleton_mul_left_unit hu], ?_⟩
  set π := u * y
  have hPπ : P p = Ideal.span {π} := by rw [hy, Ideal.span_singleton_mul_left_unit hu]
  have hpos := tp_norm_pos π htp
  obtain ⟨γ, hγ⟩ := Ideal.mem_span_singleton'.1 (hPπ ▸ p_mem_P p)
  have hNp : Nz γ * Nz π = (p : ℤ)^2 := by
    rw [← Nz_mul, hγ]; unfold Nz; rw [(cu_nat p).1, (cu_nat p).2]; ring
  have hγpos : 0 < Nz γ := by
    by_contra hneg; push Not at hneg
    have : Nz γ * Nz π ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hpos.le
    nlinarith [hp.1.pos]
  have hdvd : (Nz π).natAbs ∣ p^2 := by
    have : (Nz π) ∣ (p : ℤ)^2 := ⟨Nz γ, by rw [← hNp]; ring⟩
    have := Int.natAbs_dvd_natAbs.2 this
    simpa using this
  obtain ⟨i, hi, hieq⟩ := (Nat.dvd_prime_pow hp.1).1 hdvd
  have hNπ : Nz π = (p : ℤ)^i := by
    have : ((Nz π).natAbs : ℤ) = Nz π := Int.natAbs_of_nonneg hpos.le
    rw [← this, hieq]; push_cast; ring
  interval_cases i
  · exfalso
    apply one_not_mem_P p hp
    rw [hPπ, Ideal.span_singleton_eq_top.2 (isUnit_of_Nz_one π (by simpa using hNπ))]; trivial
  · simpa using hNπ
  · exfalso
    have hγ1 : Nz γ = 1 := by
      have hp0 : (p : ℤ)^2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.1.ne_zero)
      rw [hNπ] at hNp
      have := mul_right_cancel₀ hp0 (hNp.trans (one_mul _).symm)
      exact this
    have hγu := isUnit_of_Nz_one γ hγ1
    -- then P = span {p}
    have hPp : P p = Ideal.span {(p : OF)} := by
      rw [hPπ, ← hγ, Ideal.span_singleton_mul_left_unit hγu]
    have hm := omega_sub_mem_P p
    rw [hPp, Ideal.mem_span_singleton'] at hm
    obtain ⟨δ, hδ⟩ := hm
    have h1 := (cu_mul δ (p : OF)).2
    rw [hδ, (cu_omega_sub _).2, (cu_nat p).1, (cu_nat p).2] at h1
    have : (p : ℤ) ∣ 1 := ⟨cv δ, by linarith⟩
    have := Int.eq_one_of_dvd_one (by positivity) this
    have := hp.1.one_lt
    omega

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra Polynomial

lemma coe_mulOF (a b : OF) : ((a * b : OF) : F) = (a : F) * (b : F) := rfl

lemma epsO_mul_inv : epsO * epsInv = 1 := by
  apply NumberField.RingOfIntegers.ext
  rw [show ((epsO * epsInv : OF) : F) = (epsO : F) * (epsInv : F) from rfl, coe_epsO, coe_epsInv]
  ext <;> simp <;> norm_num

noncomputable def epsU : OFˣ :=
  ⟨epsO * epsO, epsInv * epsInv,
    by rw [show epsO * epsO * (epsInv * epsInv) = (epsO * epsInv) * (epsO * epsInv) by ring, epsO_mul_inv, one_mul],
    by rw [show epsInv * epsInv * (epsO * epsO) = (epsO * epsInv) * (epsO * epsInv) by ring, epsO_mul_inv, one_mul]⟩

noncomputable def EE : ℝ := 33 + 8 * Real.sqrt 17
noncomputable def EE' : ℝ := 33 - 8 * Real.sqrt 17

lemma EE_mul : EE * EE' = 1 := by
  unfold EE EE'; nlinarith [sqrt17_sq]
lemma EE_pos : 0 < EE := by unfold EE; positivity
lemma EE'_pos : 0 < EE' := by
  have := EE_mul; have := EE_pos; nlinarith
lemma EE'_eq : EE' = EE⁻¹ := by
  exact eq_inv_of_mul_eq_one_right EE_mul

lemma tau_epsU : tauPlus ((epsU : OF) : F) = EE ∧ tauMinus ((epsU : OF) : F) = EE' := by
  show tauPlus ((epsO * epsO : OF) : F) = EE ∧ tauMinus ((epsO * epsO : OF) : F) = EE'
  rw [show ((epsO * epsO : OF) : F) = (epsO : F) * (epsO : F) from rfl, tauPlus_mul, tauMinus_mul,
    coe_epsO, (tau_mk _ _).1, (tau_mk _ _).2]
  unfold EE EE'; push_cast; constructor <;> nlinarith [sqrt17_sq]

lemma tau_epsU_inv : tauPlus (((epsU⁻¹ : OFˣ) : OF) : F) = EE' ∧ tauMinus (((epsU⁻¹ : OFˣ) : OF) : F) = EE := by
  show tauPlus ((epsInv * epsInv : OF) : F) = EE' ∧ tauMinus ((epsInv * epsInv : OF) : F) = EE
  rw [show ((epsInv * epsInv : OF) : F) = (epsInv : F) * (epsInv : F) from rfl, tauPlus_mul, tauMinus_mul,
    coe_epsInv, (tau_mk _ _).1, (tau_mk _ _).2]
  unfold EE EE'; push_cast; constructor <;> nlinarith [sqrt17_sq]

lemma tau_epsU_zpow (k : ℤ) : tauPlus (((epsU ^ k : OFˣ) : OF) : F) = EE ^ k ∧
    tauMinus (((epsU ^ k : OFˣ) : OF) : F) = EE ^ (-k) := by
  induction k using Int.induction_on with
  | zero => simp [tauPlus, tauMinus]
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, coe_mulOF, tauPlus_mul, tauMinus_mul,
      ih.1, ih.2, tau_epsU.1, tau_epsU.2, EE'_eq]
    constructor
    · rw [zpow_add_one₀ EE_pos.ne']
    · rw [show -((i : ℤ) + 1) = -(i : ℤ) - 1 by ring, zpow_sub_one₀ EE_pos.ne']
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, coe_mulOF, tauPlus_mul, tauMinus_mul,
      ih.1, ih.2, tau_epsU_inv.1, tau_epsU_inv.2, EE'_eq]
    constructor
    · rw [zpow_sub_one₀ EE_pos.ne']
    · rw [show -(-(i : ℤ) - 1) = -(-(i : ℤ)) + 1 by ring, zpow_add_one₀ EE_pos.ne']


lemma one_lt_EE : 1 < EE := by unfold EE; have : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg _; linarith

lemma balanced_exists (p : ℕ) (hp : admissible p) : ∃ x : OF, x ∈ P p ∧ Nz x = p ∧
    0 < tauPlus (x : F) ∧ 0 < tauMinus (x : F) ∧ EE' * p ≤ tauPlus (x : F) ^ 2 ∧
    tauPlus (x : F) ^ 2 ≤ EE * p := by
  obtain ⟨π, htp, hP, hN⟩ := prime_gen p hp
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
  have hAB : tauPlus (π : F) * tauMinus (π : F) = p := by
    rw [tau_prod, ← Nz_cast, hN]; push_cast; ring
  set A0 := tauPlus (π : F)
  set B0 := tauMinus (π : F)
  have hA0 := htp.1
  have hB0 := htp.2
  set r := A0^2 * EE / p with hr
  have hrpos : 0 < r := by have := EE_pos; positivity
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hrpos (one_lt_pow₀ one_lt_EE two_ne_zero)
  set u := EE ^ n with hu
  have hupos : 0 < u := zpow_pos EE_pos n
  have e1 : (EE^2)^n = u^2 := by
    rw [hu, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have e2 : (EE^2)^(n+1) = u^2 * EE^2 := by
    rw [zpow_add_one₀ (pow_pos EE_pos 2).ne', e1]
  rw [e1] at hn1; rw [e2] at hn2
  let x : OF := ((epsU ^ (-n) : OFˣ) : OF) * π
  have hxP : x ∈ P p := Ideal.mul_mem_left _ _ (hP ▸ Ideal.mem_span_singleton_self π)
  have htx : tauPlus (x : F) = u⁻¹ * A0 ∧ tauMinus (x : F) = u * B0 := by
    rw [coe_mulOF, tauPlus_mul, tauMinus_mul, (tau_epsU_zpow (-n)).1, (tau_epsU_zpow (-n)).2,
      neg_neg, zpow_neg]
    exact ⟨rfl, rfl⟩
  refine ⟨x, hxP, ?_, ?_, ?_, ?_, ?_⟩
  · have h := tau_prod (x : F)
    rw [← Nz_cast, htx.1, htx.2] at h
    have : ((Nz x : ℚ) : ℝ) = (p : ℝ) := by
      rw [← h, ← hAB]; field_simp
    exact_mod_cast this
  · rw [htx.1]; positivity
  · rw [htx.2]; positivity
  · rw [htx.1]
    have hE := EE_mul
    have key : (u⁻¹ * A0)^2 * u^2 = A0^2 := by field_simp
    have hr' : A0^2 = r * p * EE' := by
      rw [hr]; field_simp; linear_combination (-A0^2) * hE
    have : EE' * p * u^2 ≤ (u⁻¹ * A0)^2 * u^2 := by
      rw [key, hr']; nlinarith [EE'_pos]
    exact le_of_mul_le_mul_right this (by positivity)
  · rw [htx.1]
    have hE := EE_mul
    have key : (u⁻¹ * A0)^2 * u^2 = A0^2 := by field_simp
    have hr' : A0^2 = r * p * EE' := by
      rw [hr]; field_simp; linear_combination (-A0^2) * hE
    have : (u⁻¹ * A0)^2 * u^2 ≤ EE * p * u^2 := by
      rw [key, hr']
      have : r * EE' ≤ u^2 * EE := by
        have := mul_le_mul_of_nonneg_right hn2.le EE'_pos.le
        calc r * EE' ≤ u^2 * EE^2 * EE' := this
          _ = u^2 * EE * (EE * EE') := by ring
          _ = u^2 * EE := by rw [hE, mul_one]
      nlinarith
    exact le_of_mul_le_mul_right this (by positivity)


lemma tau_coords (z : OF) : tauPlus (z : F) = (cu z + cv z / 2 : ℝ) + (cv z / 2 : ℝ) * Real.sqrt 17 ∧
    tauMinus (z : F) = (cu z + cv z / 2 : ℝ) - (cv z / 2 : ℝ) * Real.sqrt 17 := by
  rw [c_spec z, (tau_mk _ _).1, (tau_mk _ _).2]; push_cast; exact ⟨rfl, rfl⟩

lemma redP_apply (p : ℕ) (hp : admissible p) (z : OF) :
    redP p hp z = (cu z : ZMod p) + (cv z : ZMod p) * (smallerRoot p : ZMod p) := rfl

lemma test_of_balanced (p : ℕ) (hp : admissible p) (x : OF) (hxP : x ∈ P p) (hN : Nz x = p)
    (hA : 0 < tauPlus (x : F)) (hB : 0 < tauMinus (x : F)) (h1 : EE' * p ≤ tauPlus (x : F) ^ 2)
    (h2 : tauPlus (x : F) ^ 2 ≤ EE * p) : generatorTest p (smallerRoot p) (cu x, cv x) := by
  have hAB : tauPlus (x : F) * tauMinus (x : F) = p := by
    rw [tau_prod, ← Nz_cast, hN]; push_cast; ring
  obtain ⟨tA, tB⟩ := tau_coords x
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Nz] using hN
  · have : (0 : ℝ) < 2 * cu x + cv x := by linarith
    exact_mod_cast this
  · have hsum : ((2 * cu x + cv x : ℤ) : ℝ) = tauPlus (x : F) + tauMinus (x : F) := by
      rw [tA, tB]; push_cast; ring
    have : ((2 * cu x + cv x : ℤ) : ℝ)^2 ≤ ((68 * p : ℤ) : ℝ) := by
      rw [hsum]; push_cast
      set A := tauPlus (x : F); set B := tauMinus (x : F)
      have hEsum : EE + EE' = 66 := by unfold EE EE'; ring
      have hE := EE_mul
      have q1 : (A^2 - EE * p) * (A^2 - EE' * p) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have q2 : A^2 * (A^2 + B^2 - 66 * (A * B)) ≤ 0 := by
        have : (A^2 - EE * p) * (A^2 - EE' * p) = A^4 - (EE + EE') * p * A^2 + (EE * EE') * p^2 := by ring
        rw [this, hEsum, hE, ← hAB] at q1
        nlinarith [q1]
      have q3 : A^2 + B^2 - 66 * (A * B) ≤ 0 := by
        by_contra hc; push Not at hc
        have : 0 < A^2 * (A^2 + B^2 - 66 * (A * B)) := mul_pos (by positivity) hc
        linarith
      nlinarith [q3, hAB]
    exact_mod_cast this
  · have hz : redP p hp x = 0 := P_le_ker p hp hxP
    rw [redP_apply] at hz
    have hz' : ((cu x + cv x * smallerRoot p : ℤ) : ZMod p) = 0 := by push_cast; exact hz
    exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hz')

lemma box_of_test (p s : ℕ) (a b : ℤ) (h : generatorTest p s (a, b)) :
    a ∈ Finset.Icc (-(20 * ⌈Real.sqrt p⌉)) (20 * ⌈Real.sqrt p⌉) ∧
    b ∈ Finset.Icc (-(20 * ⌈Real.sqrt p⌉)) (20 * ⌈Real.sqrt p⌉) := by
  obtain ⟨hN, hpos, hsq, -⟩ := h
  simp only at hN hpos hsq
  set c : ℤ := ⌈Real.sqrt p⌉
  have hc : (p : ℤ) ≤ c^2 := by
    have h1 : Real.sqrt p ≤ (c : ℝ) := Int.le_ceil _
    have h2 : (p : ℝ) ≤ (c : ℝ)^2 := by
      calc (p : ℝ) = Real.sqrt p ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (c : ℝ)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    exact_mod_cast h2
  have hc0 : 0 ≤ c := Int.ceil_nonneg (Real.sqrt_nonneg _)
  have hb : b^2 ≤ (2*c)^2 := by nlinarith
  have hs : (2*a+b)^2 ≤ (9*c)^2 := by nlinarith
  have hb' := abs_le_of_sq_le_sq' hb (by linarith)
  have hs' := abs_le_of_sq_le_sq' hs (by linarith)
  simp only [Finset.mem_Icc]
  constructor <;> constructor <;> omega

lemma balancedCoordinates_spec (p : ℕ) (hp : admissible p) :
    generatorTest p (smallerRoot p) (balancedCoordinates p (smallerRoot p)) := by
  obtain ⟨x, hxP, hN, hA, hB, h1, h2⟩ := balanced_exists p hp
  have ht := test_of_balanced p hp x hxP hN hA hB h1 h2
  have hbox := box_of_test p (smallerRoot p) (cu x) (cv x) ht
  unfold balancedCoordinates
  simp only
  set pairs := ((Finset.Icc (-(20 * ⌈Real.sqrt p⌉)) (20 * ⌈Real.sqrt p⌉)).product
    (Finset.Icc (-(20 * ⌈Real.sqrt p⌉)) (20 * ⌈Real.sqrt p⌉))).filter (generatorTest p (smallerRoot p))
  have hmem : (cu x, cv x) ∈ pairs := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_product.2 ⟨hbox.1, hbox.2⟩, ht⟩
  have hne : pairs.toList.mergeSort pairLex ≠ [] := by
    intro h
    have : (cu x, cv x) ∈ pairs.toList.mergeSort pairLex := by
      rw [List.mem_mergeSort, Finset.mem_toList]; exact hmem
    rw [h] at this; simp at this
  obtain ⟨hd, tl, hl⟩ := List.exists_cons_of_ne_nil hne
  have hhd : hd ∈ pairs := by
    have : hd ∈ pairs.toList.mergeSort pairLex := by rw [hl]; simp
    rw [List.mem_mergeSort, Finset.mem_toList] at this; exact this
  rw [hl]; simp only [List.headD_cons]
  simp only [pairs, Finset.mem_filter] at hhd
  exact hhd.2


theorem balanced_arith (p : ℕ) (hp : admissible p) :
    totallyPositive (primeGenerator p) ∧
    principalIdeal (primeGenerator p) = idealAsModule (P p) ∧
    (∀ y ∈ ({tauPlus (primeGenerator p), tauMinus (primeGenerator p)} : Set ℝ),
      (4 + Real.sqrt 17)⁻¹ * Real.sqrt p ≤ y ∧ y ≤ (4 + Real.sqrt 17) * Real.sqrt p) ∧
    generatorTest p (smallerRoot p) (balancedCoordinates p (smallerRoot p)) := by
  have hT := balancedCoordinates_spec p hp
  set a := (balancedCoordinates p (smallerRoot p)).1
  set b := (balancedCoordinates p (smallerRoot p)).2
  have hT' : generatorTest p (smallerRoot p) (a, b) := hT
  obtain ⟨hN, hpos, hsq, hmod⟩ := hT'
  simp only at hN hpos hsq hmod
  let x : OF := (a : OF) + (b : OF) * omegaO
  have hxF : (x : F) = primeGenerator p := by
    show (((a : OF) + (b : OF) * omegaO : OF) : F) = _
    unfold primeGenerator; push_cast; rfl
  have hcx : cu x = a ∧ cv x = b := coords_eq x a b (coe_lin a b)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
  have hAB : tauPlus (x : F) * tauMinus (x : F) = p := by
    rw [tau_prod, ← Nz_cast]
    have : Nz x = p := by unfold Nz; rw [hcx.1, hcx.2]; exact hN
    rw [this]; push_cast; ring
  obtain ⟨tA, tB⟩ := tau_coords x
  rw [hcx.1, hcx.2] at tA tB
  have hsumR : tauPlus (x : F) + tauMinus (x : F) = ((2 * a + b : ℤ) : ℝ) := by
    rw [tA, tB]; push_cast; ring
  have hsum_pos : 0 < tauPlus (x : F) + tauMinus (x : F) := by
    rw [hsumR]; exact_mod_cast hpos
  have hApos : 0 < tauPlus (x : F) := by
    by_contra h; push Not at h
    have : tauMinus (x : F) > 0 := by linarith
    nlinarith
  have hBpos : 0 < tauMinus (x : F) := by
    by_contra h; push Not at h
    nlinarith
  rw [← hxF]
  refine ⟨⟨hApos, hBpos⟩, ?_, ?_, hT⟩
  · -- principal ideal
    obtain ⟨π, htp, hP, hNπ⟩ := prime_gen p hp
    have hxP : x ∈ P p := by
      apply mem_P_of p hp
      rw [redP_apply, hcx.1, hcx.2]
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a + b * smallerRoot p) p).2
        (Int.dvd_of_emod_eq_zero hmod)
      push_cast at this; exact this
    rw [hP, Ideal.mem_span_singleton'] at hxP
    obtain ⟨γ, hγ⟩ := hxP
    have hNx : Nz x = p := by unfold Nz; rw [hcx.1, hcx.2]; exact hN
    have hγ1 : Nz γ = 1 := by
      have := Nz_mul γ π
      rw [hγ, hNx, hNπ] at this
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.1.ne_zero
      have := mul_right_cancel₀ hp0 (this.symm.trans (one_mul _).symm)
      exact this
    have hspan : P p = Ideal.span {x} := by
      rw [hP, ← hγ, Ideal.span_singleton_mul_left_unit (isUnit_of_Nz_one γ hγ1)]
    rw [hspan, idealAsModule_span x 1 isUnit_one]
    congr 1; rw [show ((1 : OF) : F) = 1 from rfl, one_mul]
  · -- bounds
    have hsq' : (tauPlus (x : F) + tauMinus (x : F))^2 ≤ 68 * p := by
      rw [hsumR]; exact_mod_cast hsq
    have hs17 := sqrt17_sq
    have hsp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hpR.le
    have hsp0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
    have h17pos : 0 < Real.sqrt 17 := by positivity
    have hinv : (4 + Real.sqrt 17)⁻¹ = Real.sqrt 17 - 4 := by
      exact (eq_inv_of_mul_eq_one_right (by nlinarith)).symm
    rw [hinv]
    have hle : tauPlus (x : F) + tauMinus (x : F) ≤ 2 * Real.sqrt 17 * Real.sqrt p := by
      apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
      calc (tauPlus (x : F) + tauMinus (x : F))^2 ≤ 68 * p := hsq'
        _ = (2 * Real.sqrt 17 * Real.sqrt p)^2 := by rw [mul_pow, mul_pow, hs17, hsp]; ring
    have key : ∀ A B : ℝ, 0 < A → 0 < B → A * B = p → A + B ≤ 2 * Real.sqrt 17 * Real.sqrt p →
        (Real.sqrt 17 - 4) * Real.sqrt p ≤ A ∧ A ≤ (4 + Real.sqrt 17) * Real.sqrt p := by
      intro A B hA hB hAB' hle'
      have q : (A - (4 + Real.sqrt 17) * Real.sqrt p) * (A - (Real.sqrt 17 - 4) * Real.sqrt p) ≤ 0 := by
        have e : (A - (4 + Real.sqrt 17) * Real.sqrt p) * (A - (Real.sqrt 17 - 4) * Real.sqrt p)
            = A * (A + B - 2 * Real.sqrt 17 * Real.sqrt p) := by
          have : (4 + Real.sqrt 17) * (Real.sqrt 17 - 4) = 1 := by nlinarith
          linear_combination (Real.sqrt p)^2 * this + hsp - hAB'
        rw [e]; exact mul_nonpos_of_nonneg_of_nonpos hA.le (by linarith)
      have h4 : 4 < Real.sqrt 17 := four_lt_sqrt17
      constructor
      · by_contra hc; push Not at hc
        have : A - (4 + Real.sqrt 17) * Real.sqrt p < 0 := by nlinarith
        nlinarith
      · by_contra hc; push Not at hc
        have : A - (Real.sqrt 17 - 4) * Real.sqrt p > 0 := by nlinarith
        nlinarith
    intro y hy
    rcases hy with rfl | hy
    · exact key _ _ hApos hBpos hAB hle
    · rw [Set.mem_singleton_iff] at hy; subst hy
      exact key _ _ hBpos hApos (by rw [mul_comm]; exact hAB) (by linarith)

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower

def gramQ (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : ℚ := (2:ℚ)*x0*x0 + (2:ℚ)*x0*x1 + (5:ℚ)*x0*x4 + (11:ℚ)*x0*x5 + (-17:ℚ)*x0*x7 + (9:ℚ)*x1*x1 + (11:ℚ)*x1*x4 + (31:ℚ)*x1*x5 + (-17:ℚ)*x1*x6 + (-17:ℚ)*x1*x7 + (21:ℚ)*x2*x2 + (106:ℚ)*x2*x3 + (5:ℚ)*x2*x6 + (11:ℚ)*x2*x7 + (137:ℚ)*x3*x3 + (11:ℚ)*x3*x6 + (31:ℚ)*x3*x7 + (21:ℚ)*x4*x4 + (106:ℚ)*x4*x5 + (137:ℚ)*x5*x5 + (12:ℚ)*x6*x6 + (12:ℚ)*x6*x7 + (54:ℚ)*x7*x7

lemma gram_0 (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : x0^2 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 := by
  have h : 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x0^2 = (97:ℚ)*((1:ℚ)*x0 + (49/97:ℚ)*x1 + (245/194:ℚ)*x4 + (539/194:ℚ)*x5 + (-833/194:ℚ)*x7)^2 + (40376/97:ℚ)*((1:ℚ)*x1 + (411/824:ℚ)*x4 + (617/412:ℚ)*x5 + (-1649/1648:ℚ)*x6 + (-51/103:ℚ)*x7)^2 + (1029:ℚ)*((1:ℚ)*x2 + (53/21:ℚ)*x3 + (5/42:ℚ)*x6 + (11/42:ℚ)*x7)^2 + (476/3:ℚ)*((1:ℚ)*x3 + (-1/4:ℚ)*x6 + (1/2:ℚ)*x7)^2 + (635089/824:ℚ)*((1:ℚ)*x4 + (32720/12961:ℚ)*x5 + (6987/25922:ℚ)*x6 + (10574/12961:ℚ)*x7)^2 + (6155037/51844:ℚ)*((1:ℚ)*x5 + (12359/14778:ℚ)*x6 + (-7565/7389:ℚ)*x7)^2 + (114023/14778:ℚ)*((1:ℚ)*x6 + (4639/4654:ℚ)*x7)^2 + (4165/18616:ℚ)*((1:ℚ)*x7)^2 := by unfold gramQ; ring
  have g : 0 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x0^2 := by rw [h]; positivity
  linarith

lemma gram_1 (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : x1^2 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 := by
  have h : 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x1^2 = (98:ℚ)*((1:ℚ)*x0 + (1/2:ℚ)*x1 + (5/4:ℚ)*x4 + (11/4:ℚ)*x5 + (-17/4:ℚ)*x7)^2 + (831/2:ℚ)*((1:ℚ)*x1 + (833/1662:ℚ)*x4 + (833/554:ℚ)*x5 + (-833/831:ℚ)*x6 + (-833/1662:ℚ)*x7)^2 + (1029:ℚ)*((1:ℚ)*x2 + (53/21:ℚ)*x3 + (5/42:ℚ)*x6 + (11/42:ℚ)*x7)^2 + (476/3:ℚ)*((1:ℚ)*x3 + (-1/4:ℚ)*x6 + (1/2:ℚ)*x7)^2 + (641116/831:ℚ)*((1:ℚ)*x4 + (66039/26168:ℚ)*x5 + (14161/52336:ℚ)*x6 + (21199/26168:ℚ)*x7)^2 + (6225009/52336:ℚ)*((1:ℚ)*x5 + (4165/4982:ℚ)*x6 + (-7463/7473:ℚ)*x7)^2 + (31801/4982:ℚ)*((1:ℚ)*x6 + (1/2:ℚ)*x7)^2 + (833/24:ℚ)*((1:ℚ)*x7)^2 := by unfold gramQ; ring
  have g : 0 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x1^2 := by rw [h]; positivity
  linarith

lemma gram_2 (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : x2^2 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 := by
  have h : 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x2^2 = (98:ℚ)*((1:ℚ)*x0 + (1/2:ℚ)*x1 + (5/4:ℚ)*x4 + (11/4:ℚ)*x5 + (-17/4:ℚ)*x7)^2 + (833/2:ℚ)*((1:ℚ)*x1 + (1/2:ℚ)*x4 + (3/2:ℚ)*x5 + (-1:ℚ)*x6 + (-1/2:ℚ)*x7)^2 + (1028:ℚ)*((1:ℚ)*x2 + (2597/1028:ℚ)*x3 + (245/2056:ℚ)*x6 + (539/2056:ℚ)*x7)^2 + (156555/1028:ℚ)*((1:ℚ)*x3 + (-559/2130:ℚ)*x6 + (3301/6390:ℚ)*x7)^2 + (3087/4:ℚ)*((1:ℚ)*x4 + (53/21:ℚ)*x5 + (17/63:ℚ)*x6 + (17/21:ℚ)*x7)^2 + (119:ℚ)*((1:ℚ)*x5 + (5/6:ℚ)*x6 + (-1:ℚ)*x7)^2 + (32291/4260:ℚ)*((1:ℚ)*x6 + (423/659:ℚ)*x7)^2 + (193256/5931:ℚ)*((1:ℚ)*x7)^2 := by unfold gramQ; ring
  have g : 0 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x2^2 := by rw [h]; positivity
  linarith

lemma gram_3 (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : x3^2 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 := by
  have h : 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x3^2 = (98:ℚ)*((1:ℚ)*x0 + (1/2:ℚ)*x1 + (5/4:ℚ)*x4 + (11/4:ℚ)*x5 + (-17/4:ℚ)*x7)^2 + (833/2:ℚ)*((1:ℚ)*x1 + (1/2:ℚ)*x4 + (3/2:ℚ)*x5 + (-1:ℚ)*x6 + (-1/2:ℚ)*x7)^2 + (1029:ℚ)*((1:ℚ)*x2 + (53/21:ℚ)*x3 + (5/42:ℚ)*x6 + (11/42:ℚ)*x7)^2 + (473/3:ℚ)*((1:ℚ)*x3 + (-119/473:ℚ)*x6 + (238/473:ℚ)*x7)^2 + (3087/4:ℚ)*((1:ℚ)*x4 + (53/21:ℚ)*x5 + (17/63:ℚ)*x6 + (17/21:ℚ)*x7)^2 + (119:ℚ)*((1:ℚ)*x5 + (5/6:ℚ)*x6 + (-1:ℚ)*x7)^2 + (45997/5676:ℚ)*((1:ℚ)*x6 + (3413/6571:ℚ)*x7)^2 + (676396/19713:ℚ)*((1:ℚ)*x7)^2 := by unfold gramQ; ring
  have g : 0 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x3^2 := by rw [h]; positivity
  linarith

lemma gram_4 (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : x4^2 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 := by
  have h : 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x4^2 = (98:ℚ)*((1:ℚ)*x0 + (1/2:ℚ)*x1 + (5/4:ℚ)*x4 + (11/4:ℚ)*x5 + (-17/4:ℚ)*x7)^2 + (833/2:ℚ)*((1:ℚ)*x1 + (1/2:ℚ)*x4 + (3/2:ℚ)*x5 + (-1:ℚ)*x6 + (-1/2:ℚ)*x7)^2 + (1029:ℚ)*((1:ℚ)*x2 + (53/21:ℚ)*x3 + (5/42:ℚ)*x6 + (11/42:ℚ)*x7)^2 + (476/3:ℚ)*((1:ℚ)*x3 + (-1/4:ℚ)*x6 + (1/2:ℚ)*x7)^2 + (3083/4:ℚ)*((1:ℚ)*x4 + (7791/3083:ℚ)*x5 + (833/3083:ℚ)*x6 + (2499/3083:ℚ)*x7)^2 + (347214/3083:ℚ)*((1:ℚ)*x5 + (4131/4724:ℚ)*x6 + (-3808/3543:ℚ)*x7)^2 + (43561/9448:ℚ)*((1:ℚ)*x6 + (2034/889:ℚ)*x7)^2 + (1309/1524:ℚ)*((1:ℚ)*x7)^2 := by unfold gramQ; ring
  have g : 0 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x4^2 := by rw [h]; positivity
  linarith

lemma gram_5 (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : x5^2 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 := by
  have h : 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x5^2 = (98:ℚ)*((1:ℚ)*x0 + (1/2:ℚ)*x1 + (5/4:ℚ)*x4 + (11/4:ℚ)*x5 + (-17/4:ℚ)*x7)^2 + (833/2:ℚ)*((1:ℚ)*x1 + (1/2:ℚ)*x4 + (3/2:ℚ)*x5 + (-1:ℚ)*x6 + (-1/2:ℚ)*x7)^2 + (1029:ℚ)*((1:ℚ)*x2 + (53/21:ℚ)*x3 + (5/42:ℚ)*x6 + (11/42:ℚ)*x7)^2 + (476/3:ℚ)*((1:ℚ)*x3 + (-1/4:ℚ)*x6 + (1/2:ℚ)*x7)^2 + (3087/4:ℚ)*((1:ℚ)*x4 + (53/21:ℚ)*x5 + (17/63:ℚ)*x6 + (17/21:ℚ)*x7)^2 + (118:ℚ)*((1:ℚ)*x5 + (595/708:ℚ)*x6 + (-119/118:ℚ)*x7)^2 + (31717/4248:ℚ)*((1:ℚ)*x6 + (2988/4531:ℚ)*x7)^2 + (588931/18124:ℚ)*((1:ℚ)*x7)^2 := by unfold gramQ; ring
  have g : 0 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x5^2 := by rw [h]; positivity
  linarith

lemma gram_6 (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : x6^2 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 := by
  have h : 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x6^2 = (98:ℚ)*((1:ℚ)*x0 + (1/2:ℚ)*x1 + (5/4:ℚ)*x4 + (11/4:ℚ)*x5 + (-17/4:ℚ)*x7)^2 + (833/2:ℚ)*((1:ℚ)*x1 + (1/2:ℚ)*x4 + (3/2:ℚ)*x5 + (-1:ℚ)*x6 + (-1/2:ℚ)*x7)^2 + (1029:ℚ)*((1:ℚ)*x2 + (53/21:ℚ)*x3 + (5/42:ℚ)*x6 + (11/42:ℚ)*x7)^2 + (476/3:ℚ)*((1:ℚ)*x3 + (-1/4:ℚ)*x6 + (1/2:ℚ)*x7)^2 + (3087/4:ℚ)*((1:ℚ)*x4 + (53/21:ℚ)*x5 + (17/63:ℚ)*x6 + (17/21:ℚ)*x7)^2 + (119:ℚ)*((1:ℚ)*x5 + (5/6:ℚ)*x6 + (-1:ℚ)*x7)^2 + (43/6:ℚ)*((1:ℚ)*x6 + (49/86:ℚ)*x7)^2 + (35525/1032:ℚ)*((1:ℚ)*x7)^2 := by unfold gramQ; ring
  have g : 0 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x6^2 := by rw [h]; positivity
  linarith

lemma gram_7 (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : x7^2 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 := by
  have h : 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x7^2 = (98:ℚ)*((1:ℚ)*x0 + (1/2:ℚ)*x1 + (5/4:ℚ)*x4 + (11/4:ℚ)*x5 + (-17/4:ℚ)*x7)^2 + (833/2:ℚ)*((1:ℚ)*x1 + (1/2:ℚ)*x4 + (3/2:ℚ)*x5 + (-1:ℚ)*x6 + (-1/2:ℚ)*x7)^2 + (1029:ℚ)*((1:ℚ)*x2 + (53/21:ℚ)*x3 + (5/42:ℚ)*x6 + (11/42:ℚ)*x7)^2 + (476/3:ℚ)*((1:ℚ)*x3 + (-1/4:ℚ)*x6 + (1/2:ℚ)*x7)^2 + (3087/4:ℚ)*((1:ℚ)*x4 + (53/21:ℚ)*x5 + (17/63:ℚ)*x6 + (17/21:ℚ)*x7)^2 + (119:ℚ)*((1:ℚ)*x5 + (5/6:ℚ)*x6 + (-1:ℚ)*x7)^2 + (49/6:ℚ)*((1:ℚ)*x6 + (1/2:ℚ)*x7)^2 + (809/24:ℚ)*((1:ℚ)*x7)^2 := by unfold gramQ; ring
  have g : 0 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x7^2 := by rw [h]; positivity
  linarith

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra

lemma re_nrd_fc (m : Fin 8 → ℤ) : 2 * (nrd (fromCoordinates m)).re =
    gramQ (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) := by
  rw [fc_eq]; simp only [nrd, gramQ]; simp [pow_two]; ring

lemma tau_sum (x : F) : tauPlus x + tauMinus x = 2 * (x.re : ℝ) := by
  unfold tauPlus tauMinus; ring

lemma coeff_bound (p : ℕ) (m : Fin 8 → ℤ) (h : tauPlus (nrd (fromCoordinates m)) +
    tauMinus (nrd (fromCoordinates m)) ≤ 2 * Real.sqrt 17 * Real.sqrt p) (s : Fin 8) :
    |m s| ≤ coefficientBound p := by
  have hQ : ((m s : ℚ))^2 ≤ 49 * gramQ (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) := by
    fin_cases s
    · exact gram_0 _ _ _ _ _ _ _ _
    · exact gram_1 _ _ _ _ _ _ _ _
    · exact gram_2 _ _ _ _ _ _ _ _
    · exact gram_3 _ _ _ _ _ _ _ _
    · exact gram_4 _ _ _ _ _ _ _ _
    · exact gram_5 _ _ _ _ _ _ _ _
    · exact gram_6 _ _ _ _ _ _ _ _
    · exact gram_7 _ _ _ _ _ _ _ _
  rw [← re_nrd_fc] at hQ
  have hR : ((m s : ℝ))^2 ≤ 49 * (2 * Real.sqrt 17 * Real.sqrt p) := by
    have h1 : ((m s : ℝ))^2 ≤ 49 * (2 * ((nrd (fromCoordinates m)).re : ℝ)) := by exact_mod_cast hQ
    rw [← tau_sum] at h1; linarith
  have h17 : Real.sqrt 17 < 4.13 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsp : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hq : Real.sqrt (Real.sqrt p) ^ 2 = Real.sqrt p := Real.sq_sqrt hsp
  have hR2 : ((m s : ℝ))^2 ≤ (21 * Real.sqrt (Real.sqrt p))^2 := by
    rw [mul_pow, hq]; nlinarith
  have hR3 : |(m s : ℝ)| ≤ 21 * Real.sqrt (Real.sqrt p) :=
    abs_le_of_sq_le_sq' hR2 (by positivity) |> fun h => abs_le.2 h
  have hc : 21 * Real.sqrt (Real.sqrt p) ≤ (coefficientBound p : ℝ) := Nat.le_ceil _
  have : |(m s : ℝ)| ≤ (coefficientBound p : ℝ) := hR3.trans hc
  exact_mod_cast this

lemma mem_box (p : ℕ) (m : Fin 8 → ℤ) (h : ∀ s, |m s| ≤ coefficientBound p) : m ∈ coordinateBox p := by
  unfold coordinateBox
  rw [Finset.mem_image]
  refine ⟨fun s => ⟨(m s + coefficientBound p).toNat, ?_⟩, Finset.mem_univ _, ?_⟩
  · have := abs_le.1 (h s); omega
  · funext s; have := abs_le.1 (h s); simp; omega


lemma smul_OF_D (a : OF) (x : D) : a • x = (a : F) • x := by
  rw [← algebraMap_smul F a x]

lemma coe_OF_lin (c : OF) : (c : F) = ((cu c : ℤ) : F) + ((cv c : ℤ) : F) * omega := by
  conv_lhs => rw [OF_eq_lin c]
  push_cast; rfl

lemma OF_smul (c : OF) (v : D) : c • v = ((cu c : ℤ) : F) • v + ((cv c : ℤ) : F) • (omega • v) := by
  rw [smul_OF_D, coe_OF_lin, add_smul, mul_smul]

lemma fc_mem (m : Fin 8 → ℤ) : fromCoordinates m ∈ baseLattice := by
  have hb : ∀ k, baseBasis k ∈ baseLattice := fun k => Submodule.subset_span ⟨k, rfl⟩
  have hint : ∀ (a : ℤ) (v : D), v ∈ baseLattice → ((a : F)) • v ∈ baseLattice := by
    intro a v hv
    have : ((a : F)) • v = ((a : OF)) • v := by rw [smul_OF_D]; push_cast; rfl
    rw [this]; exact Submodule.smul_mem _ _ hv
  have hom : ∀ v : D, v ∈ baseLattice → omega • v ∈ baseLattice := by
    intro v hv
    have : omega • v = omegaO • v := by rw [smul_OF_D]; rfl
    rw [this]; exact Submodule.smul_mem _ _ hv
  unfold fromCoordinates
  apply Submodule.sum_mem
  intro s _
  apply hint
  fin_cases s
  · exact hb 0
  · exact hom _ (hb 0)
  · exact hb 1
  · show (omega * eta) • qi ∈ baseLattice
    rw [mul_smul]; exact hom _ (hb 1)
  · exact hb 2
  · show (omega * eta) • qu ∈ baseLattice
    rw [mul_smul]; exact hom _ (hb 2)
  · exact hb 3
  · exact hom _ (hb 3)

lemma baseLattice_fc (x : D) (hx : x ∈ baseLattice) : ∃ m : Fin 8 → ℤ, x = fromCoordinates m := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun OF).1 hx
  refine ⟨![cu (c 0), cv (c 0), cu (c 1), cv (c 1), cu (c 2), cv (c 2), cu (c 3), cv (c 3)], ?_⟩
  simp only [Fin.sum_univ_four, OF_smul, fromCoordinates, Fin.sum_univ_eight, integerBasis, baseBasis]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_smul]
  abel

def conjMap (m : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![m 0 + 2*m 4 + 4*m 5 + m 6 - 8*m 7, m 1 + m 4 + 3*m 5 - 2*m 6 - m 7, -m 2, -m 3, -m 4, -m 5, -m 6, -m 7]

lemma conj_fc (m : Fin 8 → ℤ) : conjugate (fromCoordinates m) = fromCoordinates (conjMap m) := by
  rw [fc_eq, fc_eq]; simp only [conjugate, conjMap]
  ext <;> simp <;> ring

lemma fc_neg (m : Fin 8 → ℤ) : fromCoordinates (-m) = -fromCoordinates m := by
  rw [fc_eq, fc_eq]; ext <;> simp <;> ring

lemma fc_inj {m m' : Fin 8 → ℤ} (h : fromCoordinates m = fromCoordinates m') : m = m' := by
  rw [fc_eq, fc_eq] at h
  simp only [QuaternionAlgebra.mk.injEq, QuadraticAlgebra.mk.injEq] at h
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := h
  have e7 : (m 7 : ℚ) = m' 7 := by linarith
  have e6 : (m 6 : ℚ) = m' 6 := by linarith
  have e5 : (m 5 : ℚ) = m' 5 := by linarith
  have e4 : (m 4 : ℚ) = m' 4 := by linarith
  have e3 : (m 3 : ℚ) = m' 3 := by linarith
  have e2 : (m 2 : ℚ) = m' 2 := by linarith
  have e1 : (m 1 : ℚ) = m' 1 := by linarith
  have e0 : (m 0 : ℚ) = m' 0 := by linarith
  funext s; fin_cases s <;> simp <;> assumption_mod_cast

lemma nrd_conj (x : D) : nrd (conjugate x) = nrd x := by simp [nrd, conjugate]
lemma nrd_neg (x : D) : nrd (-x) = nrd x := by simp [nrd]

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra

lemma positiveSign_or (m : Fin 8 → ℤ) (hm : m ≠ 0) : positiveSign m ∨ positiveSign (-m) := by
  have hS : (Finset.univ.filter (fun s => m s ≠ 0)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    apply hm; funext s; simpa using h (Finset.mem_univ s)
  set s0 := (Finset.univ.filter (fun s => m s ≠ 0)).min' hS
  have hs0 : m s0 ≠ 0 := by
    have := Finset.min'_mem _ hS
    simp only [Finset.mem_filter] at this; exact this.2
  have hlt : ∀ k, k < s0 → m k = 0 := by
    intro k hk
    by_contra hne
    have : s0 ≤ k := Finset.min'_le _ k (by simp [hne])
    exact absurd hk (not_lt.2 this)
  rcases lt_or_gt_of_ne hs0 with h | h
  · right; exact ⟨s0, by simp; linarith, fun k hk => by simp [hlt k hk]⟩
  · left; exact ⟨s0, h, hlt⟩

lemma not_both_sign (m : Fin 8 → ℤ) (h1 : positiveSign m) (h2 : positiveSign (-m)) : False := by
  obtain ⟨s1, p1, q1⟩ := h1
  obtain ⟨s2, p2, q2⟩ := h2
  rcases lt_trichotomy s1 s2 with h | h | h
  · have := q2 s1 h; simp at this; omega
  · subst h; simp at p2; omega
  · have := q1 s2 h; simp at p2; omega

lemma vectorLex_total (m l : Fin 8 → ℤ) : (vectorLex m l || vectorLex l m) = true := by
  by_cases he : m = l
  · simp [vectorLex, he]
  have hS : (Finset.univ.filter (fun s => m s ≠ l s)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    apply he; funext s; simpa using h (Finset.mem_univ s)
  set s0 := (Finset.univ.filter (fun s => m s ≠ l s)).min' hS
  have hs0 : m s0 ≠ l s0 := by
    have := Finset.min'_mem _ hS
    simp only [Finset.mem_filter] at this; exact this.2
  have hlt : ∀ k, k < s0 → m k = l k := by
    intro k hk
    by_contra hne
    have : s0 ≤ k := Finset.min'_le _ k (by simp [hne])
    exact absurd hk (not_lt.2 this)
  rcases lt_or_gt_of_ne hs0 with h | h
  · simp only [vectorLex, Bool.or_eq_true, decide_eq_true_eq]
    left; right; exact ⟨s0, h, hlt⟩
  · simp only [vectorLex, Bool.or_eq_true, decide_eq_true_eq]
    right; right; exact ⟨s0, h, fun k hk => (hlt k hk).symm⟩

lemma vectorLex_trans (a b c : Fin 8 → ℤ) (h1 : vectorLex a b = true) (h2 : vectorLex b c = true) :
    vectorLex a c = true := by
  simp only [vectorLex, decide_eq_true_eq] at h1 h2 ⊢
  rcases h1 with rfl | ⟨s1, l1, e1⟩
  · exact h2
  rcases h2 with rfl | ⟨s2, l2, e2⟩
  · right; exact ⟨s1, l1, e1⟩
  right
  rcases lt_trichotomy s1 s2 with h | h | h
  · exact ⟨s1, by rw [← e2 s1 h]; exact l1, fun k hk => (e1 k hk).trans (e2 k (hk.trans h))⟩
  · subst h; exact ⟨s1, l1.trans l2, fun k hk => (e1 k hk).trans (e2 k hk)⟩
  · exact ⟨s2, by rw [e1 s2 h]; exact l2, fun k hk => (e1 k (hk.trans h)).trans (e2 k hk)⟩


lemma mem_labels (p : ℕ) (m : Fin 8 → ℤ) : m ∈ labels p ↔
    m ∈ coordinateBox p ∧ nrd (fromCoordinates m) = primeGenerator p ∧ positiveSign m := by
  unfold labels; rw [List.mem_mergeSort, Finset.mem_toList, Finset.mem_filter]

lemma labels_nodup (p : ℕ) : (labels p).Nodup := by
  unfold labels; exact (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)

lemma labels_sorted (p : ℕ) : (labels p).Pairwise (fun m l => vectorLex m l = true ∧ m ≠ l) := by
  have h1 : (labels p).Pairwise (fun m l => vectorLex m l = true) := by
    unfold labels
    exact List.pairwise_mergeSort vectorLex_trans vectorLex_total _
  exact h1.and (labels_nodup p)

lemma fc_zero : fromCoordinates 0 = 0 := by
  unfold fromCoordinates; simp

section
variable (p : ℕ) (hbal : tauPlus (primeGenerator p) + tauMinus (primeGenerator p) ≤ 2 * Real.sqrt 17 * Real.sqrt p)
  (hπ0 : primeGenerator p ≠ 0)
include hbal hπ0

lemma rep_label (x : D) (hx : x ∈ baseLattice) (hn : nrd x = primeGenerator p) :
    ∃ m ∈ labels p, x = fromCoordinates m ∨ x = -fromCoordinates m := by
  obtain ⟨m0, rfl⟩ := baseLattice_fc x hx
  have hm0 : m0 ≠ 0 := by
    rintro rfl; rw [fc_zero] at hn; apply hπ0; rw [← hn]; simp [nrd]
  have hb : ∀ s, |m0 s| ≤ coefficientBound p := coeff_bound p m0 (by rw [hn]; exact hbal)
  rcases positiveSign_or m0 hm0 with h | h
  · exact ⟨m0, (mem_labels p m0).2 ⟨mem_box p m0 hb, hn, h⟩, Or.inl rfl⟩
  · refine ⟨-m0, (mem_labels p (-m0)).2 ⟨mem_box p (-m0) (fun s => by simpa using hb s), ?_, h⟩, Or.inr ?_⟩
    · rw [fc_neg, nrd_neg, hn]
    · rw [fc_neg, neg_neg]

omit hbal hπ0 in
lemma uniq_label (m m' : Fin 8 → ℤ) (hm : m ∈ labels p) (hm' : m' ∈ labels p)
    (h : fromCoordinates m = fromCoordinates m' ∨ fromCoordinates m = -fromCoordinates m') : m = m' := by
  rcases h with h | h
  · exact fc_inj h
  · rw [← fc_neg] at h
    have := fc_inj h
    exfalso
    have p1 := ((mem_labels p m).1 hm).2.2
    have p2 := ((mem_labels p m').1 hm').2.2
    rw [this] at p1
    exact not_both_sign m' p2 (by simpa using p1)

omit hbal hπ0 in
lemma gen_mem (j : Label p) : (labels p).get j ∈ labels p := List.get_mem _ _

omit hbal hπ0 in
lemma gen_nrd (j : Label p) : nrd (generator p j) = primeGenerator p :=
  ((mem_labels p _).1 (gen_mem p j)).2.1

omit hbal hπ0 in
lemma gen_inj (j j' : Label p) (h : generator p j = generator p j' ∨ generator p j = -generator p j') :
    j = j' := by
  have := uniq_label p _ _ (gen_mem p j) (gen_mem p j') h
  exact (labels_nodup p).get_inj_iff.1 this

lemma exists_label (x : D) (hx : x ∈ baseLattice) (hn : nrd x = primeGenerator p) :
    ∃ j : Label p, x = generator p j ∨ x = -generator p j := by
  obtain ⟨m, hm, hx'⟩ := rep_label p hbal hπ0 x hx hn
  obtain ⟨k, hk⟩ := List.get_of_mem hm
  exact ⟨k, by unfold generator; rw [hk]; exact hx'⟩

lemma conj_mem (j : Label p) : conjugate (generator p j) ∈ baseLattice := by
  unfold generator; rw [conj_fc]; exact fc_mem _

lemma reverse_spec (j : Label p) : conjugate (generator p j) = generator p (reverse p j) ∨
    conjugate (generator p j) = -generator p (reverse p j) := by
  have hex : ∃ m ∈ labels p, (decide (fromCoordinates m = conjugate (generator p j) ∨
      fromCoordinates m = -conjugate (generator p j))) = true := by
    obtain ⟨m, hm, h⟩ := rep_label p hbal hπ0 _ (conj_mem p hbal hπ0 j) (by rw [nrd_conj, gen_nrd])
    refine ⟨m, hm, ?_⟩
    rw [decide_eq_true_eq]
    rcases h with h | h
    · left; exact h.symm
    · right; rw [h, neg_neg]
  have hlt := List.findIdx_lt_length_of_exists hex
  have hspec := List.findIdx_getElem (w := hlt)
  rw [decide_eq_true_eq] at hspec
  have hrev : reverse p j = ⟨_, hlt⟩ := by
    unfold reverse; simp only; rw [dif_pos hlt]
  rw [hrev]
  rcases hspec with h | h
  · left; exact h.symm
  · right
    have h' : generator p ⟨_, hlt⟩ = -conjugate (generator p j) := h
    rw [h', neg_neg]

end

lemma conj_neg' (x : D) : conjugate (-x) = -conjugate x := by simp [conjugate]
lemma conj_conj' (x : D) : conjugate (conjugate x) = x := by simp [conjugate]

lemma eqvGen_sign (π : F) (x y : normSolution π) (h : Relation.EqvGen (signRelation π) x y) :
    x.val = y.val ∨ x.val = -y.val := by
  induction h with
  | rel a b h => exact h
  | refl a => left; rfl
  | symm a b _ ih => rcases ih with h | h
                     · left; exact h.symm
                     · right; rw [h, neg_neg]
  | trans a b c _ _ ih1 ih2 =>
    rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2
    · left; rw [h1, h2]
    · right; rw [h1, h2]
    · right; rw [h1, h2]
    · left; rw [h1, h2, neg_neg]

theorem normalized_of (p : ℕ) (hp : admissible p)
    (htest : generatorTest p (smallerRoot p) (balancedCoordinates p (smallerRoot p)))
    (hcount : Nat.card (SignClass (primeGenerator p)) = p + 1) : normalizedGenerators p := by
  set a := (balancedCoordinates p (smallerRoot p)).1
  set b := (balancedCoordinates p (smallerRoot p)).2
  have ht : generatorTest p (smallerRoot p) (a, b) := htest
  obtain ⟨hN, hpos, hsq, -⟩ := ht
  simp only at hN hpos hsq
  have hπ : primeGenerator p = ⟨a + b/2, b/2⟩ := by
    unfold primeGenerator; rw [omega_eq']; ext <;> simp <;> ring
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
  have hbal : tauPlus (primeGenerator p) + tauMinus (primeGenerator p) ≤ 2 * Real.sqrt 17 * Real.sqrt p := by
    rw [tau_sum, hπ]
    have e : 2 * (((a : ℚ) + b/2 : ℚ) : ℝ) = ((2 * a + b : ℤ) : ℝ) := by push_cast; ring
    simp only; rw [e]
    have hsq' : ((2 * a + b : ℤ) : ℝ)^2 ≤ (2 * Real.sqrt 17 * Real.sqrt p)^2 := by
      rw [mul_pow, mul_pow, sqrt17_sq, Real.sq_sqrt hpR.le]
      have : (((2 * a + b)^2 : ℤ) : ℝ) ≤ ((68 * p : ℤ) : ℝ) := by exact_mod_cast hsq
      push_cast at this ⊢; linarith
    exact (abs_le_of_sq_le_sq' hsq' (by positivity)).2
  have hπ0 : primeGenerator p ≠ 0 := by
    intro h0
    rw [hπ] at h0
    have h1 := congrArg QuadraticAlgebra.im h0
    have h2 := congrArg QuadraticAlgebra.re h0
    simp at h1 h2
    have hb : b = 0 := by exact_mod_cast h1
    rw [hb] at h2 hN; simp at h2
    have ha : a = 0 := by exact_mod_cast h2
    rw [ha] at hN; simp at hN
    exact hp.1.ne_zero (by exact_mod_cast hN.symm)
  -- bijection with sign classes
  let f : Label p → SignClass (primeGenerator p) := fun j =>
    Quot.mk _ ⟨generator p j, fc_mem _, gen_nrd p j⟩
  have hf : Function.Bijective f := by
    constructor
    · intro j j' hjj
      have := eqvGen_sign _ _ _ (Quot.eqvGen_exact hjj)
      exact gen_inj p j j' this
    · intro c
      induction c using Quot.ind with
      | mk x =>
        obtain ⟨j, hj⟩ := exists_label p hbal hπ0 x.val x.2.1 x.2.2
        refine ⟨j, Quot.sound ?_⟩
        rcases hj with h | h
        · left; exact h.symm
        · right; show generator p j = -x.val; rw [h, neg_neg]
  have hlen : (labels p).length = p + 1 := by
    have := Nat.card_eq_of_bijective f hf
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    rw [this, hcount]
  refine ⟨hlen, labels_nodup p, ?_, reverse_spec p hbal hπ0, ?_, labels_sorted p⟩
  · intro x hx hn
    obtain ⟨j, hj⟩ := exists_label p hbal hπ0 x hx hn
    refine ⟨j, hj, fun j' hj' => gen_inj p j' j ?_⟩
    rcases hj with h | h <;> rcases hj' with h' | h'
    · left; rw [← h', h]
    · right; rw [← neg_neg (generator p j'), ← h', h]
    · right; rw [← h', h]
    · left; rw [← neg_neg (generator p j'), ← h', h, neg_neg]
  · intro j
    apply gen_inj p
    have h1 := reverse_spec p hbal hπ0 j
    have h2 := reverse_spec p hbal hπ0 (reverse p j)
    have e : generator p (reverse p j) = conjugate (generator p j) ∨
        generator p (reverse p j) = -conjugate (generator p j) := by
      rcases h1 with h | h
      · left; exact h.symm
      · right; rw [h, neg_neg]
    rcases e with e | e <;> rcases h2 with h | h
    · left; rw [← h, e, conj_conj']
    · right; rw [← neg_neg (generator p (reverse p (reverse p j))), ← h, e, conj_conj']
    · right; rw [← h, e, conj_neg', conj_conj']
    · left; rw [← neg_neg (generator p (reverse p (reverse p j))), ← h, e, conj_neg', conj_conj', neg_neg]

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra

lemma r_dyadic_sq' : (2*(alpha : ℚ_[2]) + 3)^2 = 17 := by
  have h := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) alpha_spec.1
  simp at h; linear_combination 4*h
lemma embed_add' (x y : F) : embedDyadic (x + y) = embedDyadic x + embedDyadic y := by
  simp [embedDyadic]; ring
lemma embed_mul' (x y : F) : embedDyadic (x * y) = embedDyadic x * embedDyadic y := by
  simp [embedDyadic]; linear_combination (-(x.im : ℚ_[2])*(y.im : ℚ_[2])) * r_dyadic_sq'
lemma embed_ofNat' (n : ℕ) [n.AtLeastTwo] : embedDyadic (ofNat(n) : F) = ofNat(n) := by
  simp [embedDyadic, re_ofNat, im_ofNat]
lemma embed_intCast' (k : ℤ) : embedDyadic (k : F) = k := by
  simp [embedDyadic]
lemma zeta_rel' : (zeta : ℚ_[2])^2 + zeta + 2 = 0 := by
  have h := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) zeta_spec.1
  simpa using h
lemma det_psi' (y : D) : Matrix.det (psi y) = embedDyadic (nrd y) := by
  have hn : embedDyadic (nrd y) = embedDyadic y.re ^ 2 + embedDyadic y.imI ^ 2 +
      3 * embedDyadic y.imJ ^ 2 + 3 * embedDyadic y.imK ^ 2 := by
    simp only [nrd, embed_add', embed_mul', pow_two, embed_ofNat']
  rw [hn, Matrix.det_fin_two]
  simp [psi, matI, matJ, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (-(embedDyadic y.imI)^2 - 3*(embedDyadic y.imK)^2) * zeta_rel'
lemma admissible_odd' {p : ℕ} (hp : admissible p) : p % 2 = 1 := by
  rcases hp.1.eq_two_or_odd with h | h
  · have := hp.2; rw [h] at this; norm_num at this
  · exact h
lemma embed_omega' : embedDyadic omega = 2*(aH : ℚ_[2]) + 2 := by
  rw [omega_eq]; simp [embedDyadic, coe_alpha]; ring

lemma pi_in_OF (p : ℕ) (pi : F) (h : principalIdeal pi = idealAsModule (P p)) :
    ∃ w : OF, (w : F) = pi := by
  have hpi : pi ∈ principalIdeal pi := Submodule.subset_span rfl
  rw [h] at hpi
  have hle : idealAsModule (P p) ≤ LinearMap.range (Algebra.linearMap OF F) := by
    unfold idealAsModule; rw [Submodule.span_le]; rintro _ ⟨w, -, rfl⟩; exact ⟨w, rfl⟩
  obtain ⟨w, hw⟩ := hle hpi; exact ⟨w, hw⟩

lemma p_eq_mul (p : ℕ) (pi : F) (h : principalIdeal pi = idealAsModule (P p)) (w : OF)
    (hw : (w : F) = pi) : ∃ c : OF, (p : OF) = c * w := by
  have hp : (p : F) ∈ idealAsModule (P p) :=
    Submodule.subset_span ⟨(p : OF), p_mem_P p, by simp⟩
  rw [← h, principalIdeal, Submodule.mem_span_singleton] at hp
  obtain ⟨c, hc⟩ := hp
  refine ⟨c, ?_⟩
  apply NumberField.RingOfIntegers.ext
  rw [show ((c * w : OF) : F) = (c : F) * (w : F) from rfl, hw]
  rw [Algebra.smul_def] at hc
  rw [show ((c : OF) : F) = algebraMap OF F c from rfl, hc]; simp

lemma cu_odd (p : ℕ) (hp : admissible p) (pi : F) (h : principalIdeal pi = idealAsModule (P p))
    (w : OF) (hw : (w : F) = pi) : ¬ (2 : ℤ) ∣ cu w := by
  intro h2
  obtain ⟨c, hc⟩ := p_eq_mul p pi h w hw
  have e := congrArg cu hc
  rw [(cu_nat p).1, (cu_mul c w).1] at e
  have hodd := admissible_odd' hp
  obtain ⟨k, hk⟩ := h2
  have : (2 : ℤ) ∣ (p : ℤ) := ⟨cu c * k + 2 * cv c * cv w, by rw [e, hk]; ring⟩
  omega

lemma isUnit_odd_Zp (k : ℤ) (hk : ¬ (2 : ℤ) ∣ k) : IsUnit (k : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff]; exact norm_odd_Zp k hk

lemma embed_pi_unit (p : ℕ) (hp : admissible p) (pi : F)
    (h : principalIdeal pi = idealAsModule (P p)) :
    ∃ u : ℤ_[2], IsUnit u ∧ embedDyadic pi = u := by
  obtain ⟨w, hw⟩ := pi_in_OF p pi h
  have hodd := cu_odd p hp pi h w hw
  refine ⟨(cu w : ℤ_[2]) + cv w * (2*aH + 2), ?_, ?_⟩
  · apply isUnit_of_sub_two_mul (y := cv w * (aH + 1))
    rw [show (cu w : ℤ_[2]) + cv w * (2*aH + 2) - 2 * (cv w * (aH + 1)) = (cu w : ℤ_[2]) by ring]
    exact isUnit_odd_Zp _ hodd
  · rw [← hw, coe_OF_lin, embed_add', embed_mul', embed_intCast', embed_intCast', embed_omega']
    push_cast [coe_two_Zp]; ring


lemma inverse_part (pi : F) (hpi : pi ≠ 0) (x : D) (hx : x ∈ baseLattice) (hn : nrd x = pi) :
    ∃ y : D, y ∈ baseLattice ∧ nrd y = pi ∧ ∃ a : F, a ≠ 0 ∧ y = a • inverseQuaternion x := by
  obtain ⟨m, rfl⟩ := baseLattice_fc x hx
  refine ⟨conjugate (fromCoordinates m), by rw [conj_fc]; exact fc_mem _, by rw [nrd_conj, hn],
    pi, hpi, ?_⟩
  rw [inverseQuaternion, hn, smul_smul, mul_inv_cancel₀ hpi, one_smul]


lemma zmod2_unit (u : ZMod (2^1)) (hu : IsUnit u) : u = 1 := by
  revert hu; revert u; decide

lemma toZMod_two_mul (z : ℤ_[2]) : PadicInt.toZModPow 1 (2 * z) = 0 := by
  rw [map_mul, map_ofNat]; rw [show (2 : ZMod (2^1)) = 0 by decide, zero_mul]

lemma G10_even (m : Fin 8 → ℤ) : ∃ c : ℤ_[2], G10 m = 2 * c :=
  ⟨-(6*aH*cH*m 2 + 18*aH*cH*m 3 + 2*aH*cH*m 7 + 3*aH*m 4 + 9*aH*m 5 + 2*aH*m 6 + 12*cH*m 2 + 30*cH*m 3 + cH*m 6 + 2*cH*m 7 + 6*m 4 + 15*m 5 + m 6 + 4*m 7)*u3, by unfold G10; ring⟩

lemma dyadic_part (p : ℕ) (hp : admissible p) (pi : F)
    (hprincipal : principalIdeal pi = idealAsModule (P p)) (x : D) (hx : x ∈ baseLattice)
    (hn : nrd x = pi) :
    (∃ g : (Matrix (Fin 2) (Fin 2) ℚ_[2])ˣ,
      (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) = psi x ∧
      (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) ∈ dyadicOrder 0 ∧
      ((g⁻¹ : (Matrix (Fin 2) (Fin 2) ℚ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℚ_[2]) ∈ dyadicOrder 0) ∧
    (∀ i j, PadicInt.toZModPow 1 (toPadicInt (psi x i j)) = if i = j then 1 else 0) := by
  obtain ⟨m0, rfl⟩ := baseLattice_fc x hx
  set m := conjMap m0
  have hxm : fromCoordinates m0 = conjugate (fromCoordinates m) := by
    rw [conj_fc]; simp only [m]
    rw [← conj_fc, ← conj_fc]; simp [conjugate]
  obtain ⟨h00, h01, h10, h11⟩ := psi_conj_fc m
  obtain ⟨U, hU, hUe⟩ := embed_pi_unit p hp pi hprincipal
  have hpsi : psi (fromCoordinates m0) =
      !![((G00 m : ℤ_[2]) : ℚ_[2]), 2 * ((G01h m : ℤ_[2]) : ℚ_[2]); ((G10 m : ℤ_[2]) : ℚ_[2]),
        ((G11 m : ℤ_[2]) : ℚ_[2])] := by
    rw [hxm]; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  have hdet : G00 m * G11 m - 2 * G01h m * G10 m = U := by
    have := det_psi' (fromCoordinates m0)
    rw [hn, hUe, hpsi, Matrix.det_fin_two_of] at this
    have h' : ((G00 m * G11 m - 2 * G01h m * G10 m : ℤ_[2]) : ℚ_[2]) = U := by
      push_cast [coe_two_Zp]; linear_combination this
    exact PadicInt.ext h'
  have hgood : GoodMat (psi (fromCoordinates m0)) (G00 m) (G01h m) (G10 m) (G11 m) := by
    refine ⟨by rw [hpsi]; simp, by rw [hpsi]; simp, by rw [hpsi]; simp, by rw [hpsi]; simp, ?_⟩
    rw [hdet]; exact hU
  obtain ⟨c, hc⟩ := G10_even m
  set v : ℤ_[2] := ((hU.unit⁻¹ : ℤ_[2]ˣ) : ℤ_[2])
  have hv : v * U = 1 := by simp [v]
  set Minv : Matrix (Fin 2) (Fin 2) ℚ_[2] :=
    !![((v * G11 m : ℤ_[2]) : ℚ_[2]), 2 * ((-(v * G01h m) : ℤ_[2]) : ℚ_[2]);
      ((-(v * G10 m) : ℤ_[2]) : ℚ_[2]), ((v * G00 m : ℤ_[2]) : ℚ_[2])]
  have hvq : (v : ℚ_[2]) * ((G00 m : ℚ_[2]) * G11 m - 2 * G01h m * G10 m) = 1 := by
    have := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) hv; rw [← hdet] at this; push_cast at this
    exact this
  have h1 : psi (fromCoordinates m0) * Minv = 1 := by
    rw [hpsi]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Minv, Matrix.mul_apply, Fin.sum_univ_two] <;> first | ring1 | linear_combination hvq
  have h2 : Minv * psi (fromCoordinates m0) = 1 := by
    rw [hpsi]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Minv, Matrix.mul_apply, Fin.sum_univ_two] <;> first | ring1 | linear_combination hvq
  refine ⟨⟨⟨psi (fromCoordinates m0), Minv, h1, h2⟩, rfl, ?_, ?_⟩, ?_⟩
  · show psi (fromCoordinates m0) ∈ dyadicOrder 0
    rw [hpsi]
    refine ⟨?_, ⟨G01h m, by simp⟩, ⟨c, by simp [hc]⟩⟩
    intro i j; fin_cases i <;> fin_cases j <;> simp
    · exact PadicInt.norm_le_one _
    · have := PadicInt.norm_le_one (G01h m)
      have h2n : ‖(2 : ℚ_[2])‖ ≤ 1 := by
        rw [show (2 : ℚ_[2]) = ((2 : ℤ_[2]) : ℚ_[2]) by simp]; exact PadicInt.norm_le_one _
      nlinarith [norm_nonneg (2 : ℚ_[2])]
    · exact PadicInt.norm_le_one _
    · exact PadicInt.norm_le_one _
  · show Minv ∈ dyadicOrder 0
    refine ⟨?_, ⟨-(v * G01h m), by simp [Minv]⟩, ⟨-(v * c), by simp [Minv, hc]; ring⟩⟩
    have h2n : ‖(2 : ℚ_[2])‖ ≤ 1 := by
      rw [show (2 : ℚ_[2]) = ((2 : ℤ_[2]) : ℚ_[2]) by simp]; exact PadicInt.norm_le_one _
    have hvG : ∀ z : ℤ_[2], ‖v‖ * ‖z‖ ≤ 1 := fun z =>
      mul_le_one₀ (PadicInt.norm_le_one _) (norm_nonneg _) (PadicInt.norm_le_one _)
    intro i j; fin_cases i <;> fin_cases j <;> simp [Minv]
    · exact hvG _
    · exact mul_le_one₀ h2n (by positivity) (hvG _)
    · exact hvG _
    · exact hvG _
  · have hA := hgood.unitA; have hE := hgood.unitE
    intro i j; rw [hpsi]; fin_cases i <;> fin_cases j <;> simp
    · rw [toPadicInt_coe]; exact zmod2_unit _ (hA.map _)
    · rw [show (2 : ℚ_[2]) * (G01h m : ℚ_[2]) = ((2 * G01h m : ℤ_[2]) : ℚ_[2]) by push_cast [coe_two_Zp]; rfl,
        toPadicInt_coe, toZMod_two_mul]
    · rw [toPadicInt_coe, hc, toZMod_two_mul]
    · rw [toPadicInt_coe]; exact zmod2_unit _ (hE.map _)

end RamanujanLiftTower136.Tower

open RamanujanLiftTower136.Tower in
theorem solution (p : ℕ) (hp : admissible p) (pi : F)
    (hpositive : totallyPositive pi) (hprincipal : principalIdeal pi = idealAsModule (P p)) :
  Nat.card (SignClass pi) = p+1 ∧
  (∀ x : D, x ∈ baseLattice → nrd x = pi →
    ∃ y : D, y ∈ baseLattice ∧ nrd y = pi ∧
      ∃ a : F, a ≠ 0 ∧ y = a • inverseQuaternion x) ∧
  ∀ x : D, x ∈ baseLattice → nrd x = pi →
    (∃ g : (Matrix (Fin 2) (Fin 2) ℚ_[2])ˣ,
      (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) = psi x ∧
      (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) ∈ dyadicOrder 0 ∧
      ((g⁻¹ : (Matrix (Fin 2) (Fin 2) ℚ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℚ_[2]) ∈ dyadicOrder 0) ∧
    (∀ i j, PadicInt.toZModPow 1 (toPadicInt (psi x i j)) = if i = j then 1 else 0) := by
  have hpi : pi ≠ 0 := by
    rintro rfl; have := hpositive.1; simp [tauPlus] at this
  exact ⟨norm_generators_count p hp pi hpositive hprincipal,
    fun x hx hn => inverse_part pi hpi x hx hn,
    fun x hx hn => dyadic_part p hp pi hprincipal x hx hn⟩
