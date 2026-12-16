-- Prove2me | solution 1 for HlawkaSchatten.DiagonalConstruction.hlawka_pair_symmetric_budget_11_4
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T22:13:42.100479+00:00
-- url     : https://prove2.me/submissions/6ca012b7-933d-44f6-a412-1bce3e1874e4

import Mathlib
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic

set_option autoImplicit false

open HlawkaSchatten.DiagonalConstruction

-- Subtracting a quadratic gives a convex, increasing function on [0,1].
-- The triangle inequality then handles both signs of the inputs.
private lemma pair_curvature (q : ℝ) (hq : 1 < q) (hq2 : q < 2)
    (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |(x+y)/2| ^ q + q*(q-1)/2 * |(x-y)/2| ^ 2 ≤ (|x| ^ q + |y| ^ q)/2 := by
  let f := fun z : ℝ => z ^ q - q*(q-1)/2 * z ^ 2
  let g := fun z : ℝ => q*z^(q-1) - q*(q-1)*z
  have hd (z : ℝ) : HasDerivAt f (g z) z := by
    convert! (Real.hasDerivAt_rpow_const (x := z) (.inr hq.le)).sub
      ((hasDerivAt_pow 2 z).const_mul (q*(q-1)/2)) using 1
    simp [g]
    ring
  have hc : ContinuousOn f (Set.Icc 0 1) := fun z _ => (hd z).continuousAt.continuousWithinAt
  have hcv : ConvexOn ℝ (Set.Icc 0 1) f := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (f' := g)
      (f'' := fun z => q*((q-1)*z^(q-1-1)) - q*(q-1)) hc
      (fun z _ => (hd z).hasDerivWithinAt) ?_ ?_
    · rw [interior_Icc]
      intro z hz
      apply HasDerivAt.hasDerivWithinAt
      convert! ((Real.hasDerivAt_rpow_const (x := z) (p := q-1) (.inl hz.1.ne')).const_mul q).sub
        ((hasDerivAt_id' z).const_mul (q*(q-1))) using 1
      simp
    · rw [interior_Icc]
      intro z hz
      have h : 1 ≤ z^(q-1-1) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2.le
          (show q-1-1 ≤ 0 by linarith)
      nlinarith [mul_nonneg (show 0 ≤ q*(q-1) by nlinarith) (sub_nonneg.mpr h)]
  have hm : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]
    intro z hz
    rw [(hd z).deriv]
    have h : z ≤ z^(q-1) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2.le
        (show q-1 ≤ 1 by linarith)
    dsimp [g]
    have hz0 := hz.1
    nlinarith [mul_le_mul_of_nonneg_left (show (q-1)*z ≤ z^(q-1) by nlinarith)
      (show 0 ≤ q by linarith)]
  have h := hcv.2 (show |x| ∈ Set.Icc (0:ℝ) 1 from ⟨abs_nonneg _, hx⟩)
    (show |y| ∈ Set.Icc (0:ℝ) 1 from ⟨abs_nonneg _, hy⟩)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  have hle : |(x+y)/2| ≤ 1/2 * |x| + 1/2 * |y| := by
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith [abs_add_le x y]
  have hu : 1/2 * |x| + 1/2 * |y| ≤ 1 := by linarith
  have hh := (hm ⟨abs_nonneg _, hle.trans hu⟩ ⟨by positivity, hu⟩ hle).trans h
  dsimp [f] at hh
  rw [sq_abs, sq_abs, sq_abs] at hh
  rw [sq_abs]
  linarith only [hh]

private lemma pair_peak (q A B : ℝ) (hq : 1 < q) (hq2 : q < 2)
    (ha : 0 < A) (hb : 0 < B) (s : ℝ) (hs : 0 ≤ s) :
    B*s^q ≤ A*(q*(q-1)/2*s^2) + (1-q/2)*B*((B/A)/(q-1))^(q/(2-q)) := by
  let r := (B/A)/(q-1)
  have hq1 : 0 < q-1 := by linarith
  have hr : 0 < r := by unfold r; positivity
  have h := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ q/2 by linarith)
    (show 0 ≤ 1-q/2 by linarith) (show 0 ≤ s^2/r by positivity)
    (show 0 ≤ r^(q/(2-q)) by positivity) (by ring)
  have he : q/(2-q)*(1-q/2) = q/2 := by
    have hne : 0 < 2-q := by linarith
    field_simp
  rw [Real.div_rpow (sq_nonneg _) hr.le, ← Real.rpow_mul hr.le, he,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr _).ne', ← Real.rpow_natCast_mul hs] at h
  norm_num at h
  rw [show 2*(q/2) = q by ring] at h
  have hcalc : B*(q/2*(s^2/r)) = A*(q*(q-1)/2*s^2) := by
    unfold r
    field_simp
  change _ ≤ _ + (1-q/2)*B*r^(q/(2-q))
  linarith only [mul_le_mul_of_nonneg_left h hb.le, hcalc]

private lemma pair_remainder (q A B : ℝ) (hq : 1 < q) (hq2 : q < 2)
    (ha : 0 < A) (hb : 0 < B) (x y : ℝ) :
    A * |(x+y)/2| ^ q + B * |(x-y)/2| ^ q ≤
      (A/2 + (1-q/2)*B*((B/A)/(q-1))^(q/(2-q))) * (|x| ^ q + |y| ^ q) := by
  let m := max |x| |y|
  have hx : |x| ≤ m := le_max_left _ _
  have hy : |y| ≤ m := le_max_right _ _
  rcases le_or_gt m 0 with hm | hm
  · have hx0 := abs_nonpos_iff.mp (hx.trans hm)
    have hy0 := abs_nonpos_iff.mp (hy.trans hm)
    simp [hx0, hy0, Real.zero_rpow (show q ≠ 0 by linarith)]
  have hq1 : 0 < q-1 := by linarith
  have hc := pair_curvature q hq hq2 (x/m) (y/m)
    (by rw [abs_div, abs_of_pos hm]; exact (div_le_one hm).mpr hx)
    (by rw [abs_div, abs_of_pos hm]; exact (div_le_one hm).mpr hy)
  have hp := pair_peak q A B hq hq2 ha hb |(x/m-y/m)/2| (abs_nonneg _)
  have hsum : 1 ≤ |x/m| ^ q + |y/m| ^ q := by
    rw [abs_div, abs_div, abs_of_pos hm]
    rcases max_choice |x| |y| with he | he
    · change m = |x| at he
      rw [← he, div_self hm.ne', Real.one_rpow]
      exact le_add_of_nonneg_right (by positivity)
    · change m = |y| at he
      rw [← he, div_self hm.ne', Real.one_rpow]
      exact le_add_of_nonneg_left (by positivity)
  have he := mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ (1-q/2)*B*((B/A)/(q-1))^(q/(2-q)) from
      mul_nonneg (mul_nonneg (by linarith) hb.le) (by positivity))
  have h : A * |(x/m+y/m)/2| ^ q + B * |(x/m-y/m)/2| ^ q ≤
      (A/2 + (1-q/2)*B*((B/A)/(q-1))^(q/(2-q))) * (|x/m| ^ q + |y/m| ^ q) := by
    linarith only [mul_le_mul_of_nonneg_left hc ha.le, hp, he]
  rw [show (x/m+y/m)/2 = ((x+y)/2)/m by ring,
      show (x/m-y/m)/2 = ((x-y)/2)/m by ring] at h
  simp only [abs_div _ m, abs_of_pos hm, Real.div_rpow (abs_nonneg _) hm.le,
    ← mul_div_assoc, ← add_div] at h
  exact (div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos hm q)).mp h

private lemma pair_clarkson (q : ℝ) (hq : 1 < q) (hq2 : q < 2) (x y : ℝ) :
    (|x + y| ^ q + |x - y| ^ q) / 2 ≤ |x| ^ q + |y| ^ q := by
  have he (z : ℝ) : (z ^ 2) ^ (q / 2) = |z| ^ q := by
    rw [← sq_abs z, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _),
      show (2 : ℝ) * (q / 2) = q by ring]
  have h₀ : 0 ≤ q / 2 := by linarith
  have h₁ : q / 2 ≤ 1 := by linarith
  have hc := (Real.concaveOn_rpow h₀ h₁).2
    (show (x + y)^2 ∈ Set.Ici (0 : ℝ) from sq_nonneg (x+y))
    (show (x - y)^2 ∈ Set.Ici (0 : ℝ) from sq_nonneg (x-y))
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, he, show (1:ℝ)/2 * (x+y)^2 + 1/2 * (x-y)^2 = x^2 + y^2 by ring] at hc
  have hs := Real.rpow_add_le_add_rpow (sq_nonneg x) (sq_nonneg y) h₀ h₁
  rw [he, he] at hs
  linarith

-- Transfer the single endpoint test by scaling both sides by (u / u₀)^(p - 1).
private lemma pair_transfer (p q u u₀ : ℝ) (hp : 2 < p) (hp' : p < 2 + Real.sqrt 2)
    (hq : 1 < q) (hq2 : q < 2) (hu : 0 < u) (hu' : u ≤ u₀)
    (hs : (2-q) * (u₀/(q-1))^(p/(p-2)) <
      u₀^(p-1) / ((p-1) * (1 + u₀^(p-1))^q)) :
    (2-q) * (u/(q-1))^(p/(p-2)) <
      u^(p-1) / ((p-1) * (1 + u^(p-1))^q) := by
  have h₀ := hu.trans_le hu'
  have hd : 0 < p - 1 := by linarith
  have he : p - 1 ≤ p / (p - 2) := by
    apply (le_div_iff₀ (by linarith : 0 < p - 2)).2
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      mul_nonneg (sub_nonneg.mpr hp'.le) (show 0 ≤ Real.sqrt 2 + (p-2) by
        linarith [Real.sqrt_nonneg 2])]
  have hm : (u/u₀)^(p/(p-2)) ≤ (u/u₀)^(p-1) :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one h₀).2 hu') he
  have hq' : 0 < q - 1 := by linarith
  calc
    _ = (u/u₀)^(p/(p-2)) * ((2-q) * (u₀/(q-1))^(p/(p-2))) := by
      rw [mul_left_comm, ← Real.mul_rpow (by positivity) (by positivity),
        show u / u₀ * (u₀ / (q - 1)) = u / (q - 1) by field_simp]
    _ ≤ (u/u₀)^(p-1) * ((2-q) * (u₀/(q-1))^(p/(p-2))) :=
      mul_le_mul_of_nonneg_right hm (mul_nonneg (by linarith) (by positivity))
    _ < (u/u₀)^(p-1) * (u₀^(p-1) / ((p-1) * (1 + u₀^(p-1))^q)) :=
      mul_lt_mul_of_pos_left hs (by positivity)
    _ = u^(p-1) / ((p-1) * (1 + u₀^(p-1))^q) := by
      rw [← mul_div_assoc, ← Real.mul_rpow (by positivity) h₀.le, div_mul_cancel₀ _ h₀.ne']
    _ ≤ _ := by
      have : 0 ≤ q := by linarith
      gcongr

-- Bernoulli's inequality gives the required saving without differentiating the optimum.
private lemma pair_saving (p q A B u d : ℝ) (hp : 2 < p) (hq : 1 < q)
    (hqp : q = p/(p-1)) (ha : 0 < A) (hb : 0 < B)
    (hu : u = B / A) (hd : d = u^(p-1)) :
    A * (d/(1+d))^q + B * (1 - d/(1+d))^q ≤
      B * (1 - d / ((p-1) * (1+d)^q)) := by
  have hu' : 0 < u := hu ▸ by positivity
  have hd' : 0 < d := hd ▸ by positivity
  have h₁ : 0 < p - 1 := by linarith
  have h₂ : 0 < 1+d := by positivity
  have he : d^q = u * d := by
    rw [hd, ← Real.rpow_mul hu'.le, show (p-1)*q = 1+(p-1) by rw [hqp]; field_simp; ring,
      Real.rpow_add hu', Real.rpow_one]
  have he' : A * u = B := by rw [hu]; field_simp
  have hber := one_add_mul_self_le_rpow_one_add (show -1 ≤ d by linarith) hq.le
  calc
    _ = B * ((1+d)/(1+d)^q) := by
      rw [show 1 - d/(1+d) = 1/(1+d) by field_simp; ring,
          Real.div_rpow hd'.le h₂.le, Real.div_rpow zero_le_one h₂.le, he, Real.one_rpow]
      field_simp
      linear_combination d * he'
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hb.le
      rw [show d / ((p-1)*(1+d)^q) = d/(p-1)/(1+d)^q by field_simp]
      have hq' : q - 1 = 1/(p-1) := by rw [hqp]; field_simp; ring
      rw [div_eq_mul_one_div d, ← hq']
      rw [le_sub_iff_add_le, ← add_div, div_le_one (by positivity : 0 < (1+d)^q)]
      linarith

private theorem hlawka_pair_symmetric_budget (p u₀ A : ℝ)
    (hp : 2 < p) (hp' : p < 2 + Real.sqrt 2) (h₀ : 0 < u₀)
    (hA : A ∈ Set.Ico (1/(1+u₀)) 1)
    (hs : let q := p/(p-1)
          (2-q) * (u₀/(q-1))^(p/(p-2)) <
            u₀^(p-1) / ((p-1) * (1 + u₀^(p-1))^q)) :
    let q := p/(p-1)
    let B := 1 - A
    let w : Fin 4 → ℝ := ![A/2, A/2, B/2, B/2]
    ∃ α : Fin 3 → ℝ, (∀ j, 0 ≤ α j) ∧ (∑ j, α j) ≤ 1 ∧
      ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
        let c : Fin 4 → ℝ := ![x 0 + x 1 + x 2, x 0 - x 1 - x 2,
          -x 0 + x 1 - x 2, -x 0 - x 1 + x 2]
        ∑ i, w i * |(c i - h)/2| ^ q ≤ ∑ j, α j * |x j| ^ q := by
  intro q B w
  have hp1 : 0 < p-1 := by linarith
  have hq : 1 < q := (lt_div_iff₀ hp1).2 (by linarith)
  have hq2 : q < 2 := (div_lt_iff₀ hp1).2 (by linarith)
  have ha : 0 < A := lt_of_lt_of_le (by positivity) hA.1
  have hb : 0 < B := sub_pos.mpr hA.2
  let u := B/A
  have hu : 0 < u := div_pos hb ha
  have hu' : u ≤ u₀ := (div_le_iff₀ ha).2 (by
    unfold B
    linarith [(div_le_iff₀ (by positivity : 0 < 1+u₀)).mp hA.1])
  let d := u^(p-1)
  let θ := d/(1+d)
  let E := (1-q/2)*B*(u/(q-1))^(q/(2-q))
  let M := A*θ^q + B*(1-θ)^q
  have hd : 0 < d := Real.rpow_pos_of_pos hu _
  have ht : 0 ≤ θ := by unfold θ; positivity
  have ht' : 0 ≤ 1-θ := sub_nonneg.mpr ((div_le_one (by positivity : 0 < 1+d)).2 (by linarith))
  have hM : 0 ≤ M := by unfold M; positivity
  have hE : 0 ≤ E := by
    have : 0 < q-1 := by linarith
    exact mul_nonneg (mul_nonneg (by linarith) hb.le) (by positivity)
  refine ⟨![M, A/2+E, A/2+E], ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp <;> positivity
  · have htr := pair_transfer p q u u₀ hp hp' hq hq2 hu hu' hs
    have he : q/(2-q) = p/(p-2) := by
      rw [div_eq_div_iff (by linarith : 2-q ≠ 0) (by linarith : p-2 ≠ 0)]
      unfold q
      field_simp
      ring
    have hcost : 2*E ≤ B * (d / ((p-1)*(1+d)^q)) := by
      unfold E
      rw [he]
      linarith only [mul_lt_mul_of_pos_left htr hb]
    have hsav : M ≤ B * (1 - d / ((p-1)*(1+d)^q)) :=
      pair_saving p q A B u d hp hq rfl ha hb rfl rfl
    simp [Fin.sum_univ_succ]
    linarith only [hsav, hcost, show A+B = 1 by unfold B; ring]
  · intro x
    refine ⟨(1-2*θ)*x 0, ?_⟩
    let a := (x 1 + x 2)/2
    let b := (x 1 - x 2)/2
    have h₁ := pair_clarkson q hq hq2 (θ * x 0) a
    have h₂ := pair_clarkson q hq hq2 (-((1-θ) * x 0)) b
    rw [abs_mul, abs_of_nonneg ht, Real.mul_rpow ht (abs_nonneg _)] at h₁
    rw [abs_neg, abs_mul, abs_of_nonneg ht', Real.mul_rpow ht' (abs_nonneg _)] at h₂
    have h₃ : A * |a|^q + B * |b|^q ≤ (A/2+E) * (|x 1|^q + |x 2|^q) :=
      pair_remainder q A B hq hq2 ha hb (x 1) (x 2)
    simp [w, Fin.sum_univ_succ]
    rw [show (x 0+x 1+x 2-(1-2*θ)*x 0)/2 = θ*x 0+a by unfold a; ring,
        show (x 0-x 1-x 2-(1-2*θ)*x 0)/2 = θ*x 0-a by unfold a; ring,
        show (-x 0+x 1-x 2-(1-2*θ)*x 0)/2 = -((1-θ)*x 0)+b by unfold b; ring,
        show (-x 0-x 1+x 2-(1-2*θ)*x 0)/2 = -((1-θ)*x 0)-b by unfold b; ring]
    unfold M
    linarith only [mul_le_mul_of_nonneg_left h₁ ha.le, mul_le_mul_of_nonneg_left h₂ hb.le, h₃]

-- Rational certificates. Clearing the exponent denominator reduces each bound
-- to a comparison of natural powers of nonnegative rational numbers.
private lemma cert_pow {x a : ℝ} (hx : 0 ≤ x) (m n : ℕ) (h : a * n = m) :
    (x^a)^n = x^m := by
  rw [← Real.rpow_mul_natCast hx, h, Real.rpow_natCast]

private lemma cert_upper {x y a : ℝ} (m n : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hn : n ≠ 0) (he : a * n = m) (h : x^m ≤ y^n) : x^a ≤ y := by
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hx a) hy hn).mp
  rwa [cert_pow hx m n he]

private lemma cert_lower {x y a : ℝ} (m n : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hn : n ≠ 0) (he : a * n = m) (h : x^n ≤ y^m) : x ≤ y^a := by
  apply (pow_le_pow_iff_left₀ hx (Real.rpow_nonneg hy a) hn).mp
  rwa [cert_pow hy m n he]

theorem solution (A : ℝ)
    (hA : A ∈ Set.Ico (1/(1+34/100)) 1) :
    let q : ℝ := (11/4)/(11/4-1)
    let B := 1 - A
    let w : Fin 4 → ℝ := ![A/2, A/2, B/2, B/2]
    ∃ α : Fin 3 → ℝ, (∀ j, 0 ≤ α j) ∧ (∑ j, α j) ≤ 1 ∧
      ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
        let c : Fin 4 → ℝ := ![x 0 + x 1 + x 2, x 0 - x 1 - x 2,
          -x 0 + x 1 - x 2, -x 0 - x 1 + x 2]
        ∑ i, w i * |(c i - h)/2| ^ q ≤ ∑ j, α j * |x j| ^ q := by
  refine hlawka_pair_symmetric_budget (11/4) (34/100) A (by norm_num) ?_ (by norm_num) hA ?_
  · nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · intro q
    let d := (34/100 : ℝ)^((11:ℝ)/4-1)
    have hlo : 150/1000 ≤ d := by apply cert_lower 7 4 <;> norm_num
    have hhi : d ≤ 152/1000 := by apply cert_upper 7 4 <;> norm_num
    have hc : (34/100/(q-1))^((11:ℝ)/4/(11/4-2)) ≤ 150/1000 := by
      apply cert_upper 11 3 <;> norm_num [q]
    have hg : (1+d)^q ≤ 1251/1000 := by
      refine (Real.rpow_le_rpow (by linarith : 0 ≤ 1+d)
        (add_le_add_right hhi 1) (by norm_num [q] : 0 ≤ q)).trans ?_
      apply cert_upper 11 7 <;> norm_num [q]
    apply (lt_div_iff₀ (by positivity)).mpr
    refine lt_of_le_of_lt (b := (2-q)*(150/1000) * ((11/4-1)*(1251/1000))) ?_
      (lt_of_lt_of_le (by norm_num [q]) hlo)
    have : 0 ≤ 2-q := by norm_num [q]
    have : 0 ≤ q-1 := by norm_num [q]
    change _ * ((_ - 1) * (1+d)^q) ≤ _
    gcongr