-- Prove2me | solution 1 for IntegerMatrixMortality.FixedImage.state_and_digit_checks
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:38:46.301921+00:00
-- url     : https://prove2.me/submissions/adf5d465-051a-4ed5-95de-9ef28605732e

import Definitions.hex_fb.hex_9e.Def_IntegerMatrixMortality_FixedImage_ScanInterfaces

set_option autoImplicit false

open IntegerMatrixMortality.FixedImage

namespace IntegerMatrixMortality.FixedImage.P2M_2c63b801

open Matrix

/-! ### Projective action of a product of invertible matrices -/

lemma chart_exists (A : QMat) (hA : A.det ≠ 0) (x : ProjectivePoint) :
    ∃ c : ℚ, c ≠ 0 ∧ A *ᵥ chartVector x = c • chartVector (projectiveAction A x) := by
  rw [Matrix.det_fin_two] at hA
  cases x with
  | none =>
    by_cases h10 : A 1 0 = 0
    · refine ⟨A 0 0, ?_, ?_⟩
      · intro h; apply hA; rw [h, h10]; ring
      · simp only [projectiveAction, h10, if_true, chartVector]
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10]
    · refine ⟨A 1 0, h10, ?_⟩
      simp only [projectiveAction, h10, if_false, chartVector]
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp
  | some z =>
    by_cases hz : A 1 0 * z + A 1 1 = 0
    · refine ⟨A 0 0 * z + A 0 1, ?_, ?_⟩
      · intro h; apply hA
        have h1 : A 0 1 = - (A 0 0 * z) := by linear_combination h
        have h2 : A 1 1 = - (A 1 0 * z) := by linear_combination hz
        rw [h1, h2]; ring
      · simp only [projectiveAction, hz, if_true, chartVector]
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        all_goals linear_combination hz
    · refine ⟨A 1 0 * z + A 1 1, hz, ?_⟩
      simp only [projectiveAction, hz, if_false, chartVector]
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hz' : z * A 1 0 + A 1 1 ≠ 0 := by rwa [mul_comm]
      all_goals first | ring1 | field_simp

lemma chart_unique (x y : ProjectivePoint) (c d : ℚ) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : c • chartVector x = d • chartVector y) : x = y := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some w => simp [chartVector] at h1; exact absurd h1.symm hd
  | some z =>
    cases y with
    | none => simp [chartVector] at h1; exact absurd h1 hc
    | some w =>
      simp [chartVector] at h0 h1
      subst h1
      congr 1
      exact mul_left_cancel₀ hc h0

lemma action_mul (A B : QMat) (hA : A.det ≠ 0) (hB : B.det ≠ 0) (x : ProjectivePoint) :
    projectiveAction (A * B) x = projectiveAction A (projectiveAction B x) := by
  obtain ⟨c, hc, h1⟩ := chart_exists B hB x
  obtain ⟨d, hd, h2⟩ := chart_exists A hA (projectiveAction B x)
  obtain ⟨e, he, h3⟩ := chart_exists (A * B) (by rw [Matrix.det_mul]; exact mul_ne_zero hA hB) x
  apply chart_unique _ _ e (c * d) he (mul_ne_zero hc hd)
  rw [← h3, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h2, smul_smul]

lemma rat_mul (A B : ZMat) : rationalMatrix (A * B) = rationalMatrix A * rationalMatrix B := by
  unfold rationalMatrix
  exact Matrix.map_mul

lemma det_rat (A : ZMat) : (rationalMatrix A).det = (A.det : ℚ) := by
  unfold rationalMatrix
  exact (RingHom.map_det (Int.castRingHom ℚ) A).symm

lemma det_tr (c : ℤ) : (rationalMatrix (translationMatrix c)).det ≠ 0 := by
  rw [det_rat]; simp [translationMatrix, Matrix.det_fin_two]

lemma det_aux (p : ℕ) (neg : Bool) (h : ℤ) : (rationalMatrix (auxiliaryMatrix p neg h)).det ≠ 0 := by
  rw [det_rat]; cases neg <;> simp [auxiliaryMatrix, Matrix.det_fin_two]

lemma det_del (p : ℕ) (hp : p ≠ 0) (e : ℤ) : (rationalMatrix (deletionMatrix p e)).det ≠ 0 := by
  rw [det_rat]; simp [deletionMatrix, Matrix.det_fin_two, hp]

lemma edge_action (p : ℕ) (hp : p ≠ 0) (e : GeneratorEdge) (x : ProjectivePoint) :
    projectiveAction (rationalMatrix (edgeMatrix p e)) x =
      translate (6 * (e.target : ℤ) + 1) (auxiliary p e.postNeg (e.postH p)
        (deleteDigit p e.digit (auxiliary p false (e.preH p)
          (translate (-(6 * (e.source : ℤ) + 1)) x)))) := by
  unfold edgeMatrix localMatrix shiftMatrix inverseShiftMatrix
  simp only [rat_mul]
  have h1 := det_tr (6 * (e.target : ℤ) + 1)
  have h2 := det_aux p e.postNeg (e.postH p)
  have h3 := det_del p hp e.digit
  have h4 := det_aux p false (e.preH p)
  have h5 := det_tr (-(6 * (e.source : ℤ) + 1))
  have h23 : (rationalMatrix (auxiliaryMatrix p e.postNeg (e.postH p)) *
      rationalMatrix (deletionMatrix p e.digit)).det ≠ 0 := by
    rw [Matrix.det_mul]; exact mul_ne_zero h2 h3
  have h234 : (rationalMatrix (auxiliaryMatrix p e.postNeg (e.postH p)) *
      rationalMatrix (deletionMatrix p e.digit) *
      rationalMatrix (auxiliaryMatrix p false (e.preH p))).det ≠ 0 := by
    rw [Matrix.det_mul]; exact mul_ne_zero h23 h4
  have h1234 : (rationalMatrix (translationMatrix (6 * (e.target : ℤ) + 1)) *
      (rationalMatrix (auxiliaryMatrix p e.postNeg (e.postH p)) *
      rationalMatrix (deletionMatrix p e.digit) *
      rationalMatrix (auxiliaryMatrix p false (e.preH p)))).det ≠ 0 := by
    rw [Matrix.det_mul]; exact mul_ne_zero h1 h234
  rw [action_mul _ _ h1234 h5, action_mul _ _ h1 h234, action_mul _ _ h23 h4, action_mul _ _ h2 h3]
  rfl


/-! ### Translations -/

lemma tr_some (c : ℤ) (x : ℚ) : translate c (some x) = some (x + c) := by
  simp [translate, projectiveAction, rationalMatrix, translationMatrix]

lemma tr_none (c : ℤ) : translate c none = none := by
  simp [translate, projectiveAction, rationalMatrix, translationMatrix]

lemma tr_inv (c : ℤ) (z : ProjectivePoint) : translate (-c) (translate c z) = z := by
  cases z with
  | none => simp [tr_none]
  | some x => simp [tr_some]

lemma tr_valid (p : ℕ) (c : ℤ) (z : ProjectivePoint) (hz : Valid p z) :
    Valid p (translate c z) := by
  cases z with
  | none => exact hz.elim
  | some x =>
    rw [tr_some]
    show ¬ (p : ℤ) ∣ ((x + c).den : ℤ)
    rw [Rat.add_intCast_den]; exact hz

lemma tr_err (p : ℕ) (c : ℤ) (z : ProjectivePoint) (hz : Error p z) :
    Error p (translate c z) := by
  intro h
  apply hz
  have := tr_valid p (-c) _ h
  rwa [tr_inv] at this

lemma tr_res (p : ℕ) (c : ℤ) (z : ProjectivePoint) (d : ℤ) (h : HasResidue p z d) :
    HasResidue p (translate c z) (d + c) := by
  obtain ⟨x, rfl, hv, hd⟩ := h
  refine ⟨x + c, tr_some c x, tr_valid p c _ hv, ?_⟩
  have hden : (x + c).den = x.den := Rat.add_intCast_den x c
  have hnum : (x + c).num = x.num + c * x.den := by
    have h1 : ((x + c).num : ℚ) = (x + c) * (x + c).den := (Rat.mul_den_eq_num _).symm
    have h2 : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num _).symm
    rw [hden] at h1
    have : ((x + c).num : ℚ) = ((x.num + c * x.den : ℤ) : ℚ) := by
      rw [h1]; push_cast; rw [h2]; ring
    exact_mod_cast this
  rw [hnum, hden]
  have : x.num + c * (x.den : ℤ) - (d + c) * (x.den : ℤ) = x.num - d * x.den := by ring
  rw [this]; exact hd

/-! ### Auxiliary maps (as in the sibling development) -/

def sg (neg : Bool) : ℤ := if neg then -1 else 1

lemma sg_mul_self (neg : Bool) : sg neg * sg neg = 1 := by cases neg <;> simp [sg]

lemma aux_some (p : ℕ) (neg : Bool) (h : ℤ) (x : ℚ) :
    auxiliary p neg h (some x) =
      if (p : ℚ) * h * x + 1 = 0 then none
      else some ((sg neg : ℚ) * x / ((p : ℚ) * h * x + 1)) := by
  cases neg <;> simp [sg, auxiliary, projectiveAction, rationalMatrix, auxiliaryMatrix]

lemma aux_none (p : ℕ) (neg : Bool) (h : ℤ) :
    auxiliary p neg h none =
      if (p : ℚ) * h = 0 then none else some ((sg neg : ℚ) / ((p : ℚ) * h)) := by
  cases neg <;> simp [sg, auxiliary, projectiveAction, rationalMatrix, auxiliaryMatrix]

lemma key_rat (p : ℕ) (h s : ℤ) (x : ℚ) (hV : (p : ℤ) * h * x.num + x.den ≠ 0) :
    (p : ℚ) * h * x + 1 ≠ 0 ∧
      (s : ℚ) * x / ((p : ℚ) * h * x + 1) =
        ((s * x.num : ℤ) : ℚ) / (((p : ℤ) * h * x.num + x.den : ℤ) : ℚ) := by
  have hn : x * x.den = x.num := Rat.mul_den_eq_num x
  have h1 : ((p : ℚ) * h * x + 1) * x.den = (((p : ℤ) * h * x.num + x.den : ℤ) : ℚ) := by
    push_cast
    rw [← hn]
    ring
  have hV' : (((p : ℤ) * h * x.num + x.den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hV
  have hD0 : (p : ℚ) * h * x + 1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact hV' h1.symm
  refine ⟨hD0, ?_⟩
  rw [div_eq_div_iff hD0 hV', ← h1]
  push_cast
  rw [← hn]
  ring

lemma den_not_dvd (p : ℕ) (u v : ℤ) (hv : ¬ (p : ℤ) ∣ v) :
    ¬ (p : ℤ) ∣ ((((u : ℚ) / (v : ℚ)).den : ℕ) : ℤ) := by
  intro hd
  apply hv
  refine dvd_trans hd ?_
  rw [← Rat.divInt_eq_div]
  exact Rat.den_dvd u v

lemma res_div (p : ℕ) (hp : p.Prime) (u v E : ℤ) (hv : ¬ (p : ℤ) ∣ v)
    (hu : (p : ℤ) ∣ u - E * v) :
    (p : ℤ) ∣ ((u : ℚ) / (v : ℚ)).num - E * ((((u : ℚ) / (v : ℚ)).den : ℕ) : ℤ) := by
  set y := (u : ℚ) / (v : ℚ) with hy
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hv (dvd_zero _)
  have hv0' : (v : ℚ) ≠ 0 := by exact_mod_cast hv0
  have key : y.num * v = u * (y.den : ℤ) := by
    have h1 : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
    have h2 : y * v = u := by
      rw [hy]
      field_simp
    have : (y.num : ℚ) * v = u * (y.den : ℚ) := by
      rw [h1, ← h2]
      ring
    exact_mod_cast this
  have h3 : (y.num - E * y.den) * v = (u - E * v) * y.den := by linear_combination key
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : (p : ℤ) ∣ (y.num - E * y.den) * v := by
    rw [h3]
    exact dvd_mul_of_dvd_left hu _
  rcases hpr.dvd_or_dvd this with h | h
  · exact h
  · exact absurd h hv

lemma not_dvd_V (p : ℕ) (h : ℤ) (x : ℚ) (hz : ¬ (p : ℤ) ∣ (x.den : ℤ)) :
    ¬ (p : ℤ) ∣ ((p : ℤ) * h * x.num + x.den) := by
  intro hdv
  apply hz
  have : (p : ℤ) ∣ (p : ℤ) * h * x.num := ⟨h * x.num, by ring⟩
  exact (dvd_add_right this).mp hdv

lemma ne_zero_of_not_dvd (p : ℕ) (v : ℤ) (hv : ¬ (p : ℤ) ∣ v) : v ≠ 0 := by
  rintro rfl
  exact hv (dvd_zero _)

lemma aux_maps (p : ℕ) (neg : Bool) (h : ℤ) (z : ProjectivePoint) (hz : Valid p z) :
    Valid p (auxiliary p neg h z) := by
  cases z with
  | none => exact hz.elim
  | some x =>
    have hz' : ¬ (p : ℤ) ∣ (x.den : ℤ) := hz
    have hV := not_dvd_V p h x hz'
    obtain ⟨hD0, hval⟩ := key_rat p h (sg neg) x (ne_zero_of_not_dvd p _ hV)
    rw [aux_some, if_neg hD0, hval]
    exact den_not_dvd p _ _ hV

lemma aux_res (p : ℕ) (hp : p.Prime) (neg : Bool) (h : ℤ) (z : ProjectivePoint) (e : ℤ)
    (hz : HasResidue p z e) : HasResidue p (auxiliary p neg h z) (sg neg * e) := by
  obtain ⟨x, rfl, hval, hres⟩ := hz
  have hz' : ¬ (p : ℤ) ∣ (x.den : ℤ) := hval
  have hV := not_dvd_V p h x hz'
  obtain ⟨hD0, hv⟩ := key_rat p h (sg neg) x (ne_zero_of_not_dvd p _ hV)
  refine ⟨((sg neg * x.num : ℤ) : ℚ) / (((p : ℤ) * h * x.num + x.den : ℤ) : ℚ), ?_, ?_, ?_⟩
  · rw [aux_some, if_neg hD0, hv]
  · exact aux_maps p neg h _ hval
  · apply res_div p hp _ _ _ hV
    have : sg neg * x.num - sg neg * e * ((p : ℤ) * h * x.num + x.den) =
        sg neg * (x.num - e * x.den) - (p : ℤ) * (sg neg * e * h * x.num) := by ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right hres _) (dvd_mul_right _ _)

lemma aux_inv (p : ℕ) (neg : Bool) (h : ℤ) (z : ProjectivePoint) :
    auxiliary p neg (-(sg neg * h)) (auxiliary p neg h z) = z := by
  have hs : (sg neg : ℚ) * (sg neg : ℚ) = 1 := by exact_mod_cast sg_mul_self neg
  have hs0 : (sg neg : ℚ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hs
    exact zero_ne_one hs
  cases z with
  | none =>
    rw [aux_none p neg h]
    by_cases h1 : (p : ℚ) * h = 0
    · rw [if_pos h1, aux_none, if_pos]
      push_cast
      linear_combination (-(sg neg : ℚ)) * h1
    · rw [if_neg h1, aux_some, if_pos]
      push_cast
      have : (p : ℚ) * -((sg neg : ℚ) * h) * ((sg neg : ℚ) / (p * h)) =
          -((sg neg : ℚ) * (sg neg : ℚ)) * ((p * h) / (p * h)) := by ring
      rw [this, div_self h1, hs]
      ring
  | some x =>
    rw [aux_some p neg h x]
    by_cases h1 : (p : ℚ) * h * x + 1 = 0
    · have hph : (p : ℚ) * h ≠ 0 := by
        intro h0
        rw [h0, zero_mul, zero_add] at h1
        exact one_ne_zero h1
      have hden : (p : ℚ) * (((-(sg neg * h)) : ℤ) : ℚ) ≠ 0 := by
        push_cast
        have : (p : ℚ) * -((sg neg : ℚ) * h) = -(sg neg : ℚ) * ((p : ℚ) * h) := by ring
        rw [this]
        exact mul_ne_zero (neg_ne_zero.mpr hs0) hph
      rw [if_pos h1, aux_none, if_neg hden, Option.some.injEq, div_eq_iff hden]
      push_cast
      linear_combination (sg neg : ℚ) * h1
    · have hE : (p : ℚ) * (((-(sg neg * h)) : ℤ) : ℚ) * ((sg neg : ℚ) * x / ((p : ℚ) * h * x + 1))
          + 1 = 1 / ((p : ℚ) * h * x + 1) := by
        push_cast
        rw [eq_div_iff h1]
        have : (p : ℚ) * -((sg neg : ℚ) * h) * ((sg neg : ℚ) * x / ((p : ℚ) * h * x + 1)) =
            -((sg neg : ℚ) * (sg neg : ℚ)) * ((p : ℚ) * h * x) / ((p : ℚ) * h * x + 1) := by ring
        rw [this, hs, add_mul, div_mul_cancel₀ _ h1]
        ring
      have hE0 : 1 / ((p : ℚ) * h * x + 1) ≠ 0 := one_div_ne_zero h1
      rw [if_neg h1, aux_some, hE, if_neg hE0, Option.some.injEq, div_eq_iff hE0]
      have : (sg neg : ℚ) * ((sg neg : ℚ) * x / ((p : ℚ) * h * x + 1)) =
          ((sg neg : ℚ) * (sg neg : ℚ)) * x / ((p : ℚ) * h * x + 1) := by ring
      rw [this, hs]
      ring

lemma aux_err (p : ℕ) (neg : Bool) (h : ℤ) (z : ProjectivePoint) (hz : Error p z) :
    Error p (auxiliary p neg h z) := by
  intro hv
  apply hz
  have := aux_maps p neg (-(sg neg * h)) _ hv
  rwa [aux_inv] at this

/-! ### Digit deletion -/

lemma del_some (p : ℕ) (hp : p ≠ 0) (e : ℤ) (x : ℚ) :
    deleteDigit p e (some x) = some ((x - e) / p) := by
  have : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  simp [deleteDigit, projectiveAction, rationalMatrix, deletionMatrix, this, sub_eq_add_neg]

lemma del_none (p : ℕ) (e : ℤ) : deleteDigit p e none = none := by
  simp [deleteDigit, projectiveAction, rationalMatrix, deletionMatrix]

lemma del_eq (p : ℕ) (hp : p ≠ 0) (e : ℤ) (x : ℚ) :
    ((x - e) / p).num * ((p : ℤ) * x.den) = (x.num - e * x.den) * ((x - e) / p).den := by
  set y := (x - e) / (p : ℚ) with hy
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have h1 : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num _).symm
  have h2 : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num _).symm
  have h3 : y * p = x - e := by rw [hy]; field_simp
  have : ((y.num * ((p : ℤ) * x.den) : ℤ) : ℚ) = (((x.num - e * x.den) * y.den : ℤ) : ℚ) := by
    push_cast
    rw [h1, h2]
    linear_combination (y.den : ℚ) * (x.den : ℚ) * h3
  exact_mod_cast this

lemma del_valid (p : ℕ) (hp : p.Prime) (e : ℤ) (x : ℚ)
    (h : Valid p (deleteDigit p e (some x))) : (p : ℤ) ∣ x.num - e * x.den := by
  rw [del_some p hp.ne_zero] at h
  have h' : ¬ (p : ℤ) ∣ (((x - e) / p).den : ℤ) := h
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd : (p : ℤ) ∣ (x.num - e * x.den) * ((x - e) / p).den := by
    rw [← del_eq p hp.ne_zero e x]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rcases hpr.dvd_or_dvd hdvd with h1 | h1
  · exact h1
  · exact absurd h1 h'

lemma del_err (p : ℕ) (hp : p.Prime) (e : ℤ) (z : ProjectivePoint) (hz : Error p z) :
    Error p (deleteDigit p e z) := by
  cases z with
  | none => rw [del_none]; exact hz
  | some x =>
    have hx : (p : ℤ) ∣ (x.den : ℤ) := not_not.mp hz
    intro hv
    have h1 := del_valid p hp e x hv
    have h2 : (p : ℤ) ∣ x.num := by
      have : x.num = (x.num - e * x.den) + e * x.den := by ring
      rw [this]; exact dvd_add h1 (dvd_mul_of_dvd_right hx _)
    have h3 : p ∣ x.num.natAbs := Int.ofNat_dvd_left.mp h2
    have h4 : p ∣ x.den := Int.natCast_dvd_natCast.mp hx
    have := Nat.eq_one_of_dvd_coprimes x.reduced h3 h4
    exact hp.one_lt.ne' this

end IntegerMatrixMortality.FixedImage.P2M_2c63b801

open IntegerMatrixMortality.FixedImage.P2M_2c63b801 in
theorem solution
    (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hN : 6*N < p)
    (e : GeneratorEdge) (hs : e.source < N) (ht : e.target < N) (he : e.digit ∈ delta) :
      (∀ x, Error p x → Error p (projectiveAction (rationalMatrix (edgeMatrix p e)) x)) ∧
      ∀ q₀ z d, q₀ < N → d ∈ delta → HasResidue p z d →
        Valid p (projectiveAction (rationalMatrix (edgeMatrix p e)) (shift q₀ z)) →
          e.source = q₀ ∧ e.digit = d := by
  have hp0 : p ≠ 0 := hp.ne_zero
  refine ⟨fun x hx => ?_, fun q₀ z d hq hd hz hv => ?_⟩
  · rw [edge_action p hp0]
    exact tr_err _ _ _ (aux_err _ _ _ _ (del_err p hp _ _ (aux_err _ _ _ _ (tr_err _ _ _ hx))))
  · rw [edge_action p hp0] at hv
    have hr1 : HasResidue p (shift q₀ z) (d + (6 * (q₀ : ℤ) + 1)) := tr_res p _ z d hz
    have hr2 := tr_res p (-(6 * (e.source : ℤ) + 1)) _ _ hr1
    have hr3 := aux_res p hp false (e.preH p) _ _ hr2
    obtain ⟨y, hy, hyv, hyd⟩ := hr3
    have hv4 : Valid p (deleteDigit p e.digit (auxiliary p false (e.preH p)
        (translate (-(6 * (e.source : ℤ) + 1)) (shift q₀ z)))) := by
      by_contra hc
      exact tr_err _ _ _ (aux_err _ _ _ _ hc) hv
    rw [hy] at hv4
    have hdel := del_valid p hp e.digit y hv4
    have hyv' : ¬ (p : ℤ) ∣ (y.den : ℤ) := by rw [hy] at hyv; exact hyv
    have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    set r : ℤ := sg false * (d + (6 * (q₀ : ℤ) + 1) + -(6 * (e.source : ℤ) + 1)) with hr
    have hprod : (p : ℤ) ∣ (r - e.digit) * y.den := by
      have : (r - e.digit) * (y.den : ℤ) = (y.num - e.digit * y.den) - (y.num - r * y.den) := by
        ring
      rw [this]; exact dvd_sub hdel hyd
    have hdvd : (p : ℤ) ∣ r - e.digit := by
      rcases hpr.dvd_or_dvd hprod with h1 | h1
      · exact h1
      · exact absurd h1 hyv'
    have hr' : r = d + 6 * (q₀ : ℤ) - 6 * (e.source : ℤ) := by
      rw [hr]; simp [sg]; ring
    have hd' : d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by
      simpa [delta] using hd
    have he' : e.digit = -1 ∨ e.digit = 0 ∨ e.digit = 1 ∨ e.digit = 2 ∨ e.digit = 3 ∨
        e.digit = 4 := by
      simpa [delta] using he
    have hzero : r - e.digit = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd hdvd
      rw [abs_lt, hr']
      constructor <;> omega
    rw [hr'] at hzero
    constructor <;> omega
