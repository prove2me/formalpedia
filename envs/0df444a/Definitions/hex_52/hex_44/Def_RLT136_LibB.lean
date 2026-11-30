-- Prove2me | Definitions.hex_52.hex_44.Def_RLT136_LibB
-- name    : RLT136_LibB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T05:48:00.680362+00:00
-- url     : https://prove2.me/theorems/52441c73-1223-5291-a01b-a9806dc5bb1c
-- title:
--   Dyadic splitting library (RLT136 part B)
-- statement:
--   Supporting library for the dyadic splitting of $D=\left(\frac{-1,-3}{F}\right)$ at the prime $\mathfrak Q=(2,\omega)$ of $F=\mathbb Q(\sqrt{17})$.
--
--   It contains the following results:
--
--   1. A Hensel lemma for square roots in complete discretely valued fields.
--   2. The field isomorphism $\sigma: F_{\mathfrak Q}\cong\mathbb Q_2$, extending the dyadic embedding $\iota_2$.
--   3. The ring isomorphism $e_1: D_{\mathfrak Q}\cong M_2(\mathbb Q_2)$, extending the explicit splitting $\psi$, and its uniqueness.
--   4. The identity $e_1(\widehat{\mathcal O}_{\mathfrak Q})=M_2(\mathbb Z_2)$.
--   5. Compatibility of $e_1$ with the reduced norm and trace.
--
--   **Formalization Note** This is a sorry-free bundle of lemmas used as an import by later proofs of the mission. It builds on the library `RLT136_LibA`.
-- source:
--   Ramanujan 2-lift towers via Hilbert modular forms (mission paper 136), Sections 3-4; supporting library for the formalization

import Definitions.hex_cc.hex_41.Def_RLT136_LibA
import Definitions.hex_00.hex_90.Def_RamanujanLiftTower136_Tower_Graphs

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


