-- Prove2me | solution 1 for SPQPoly.p32_not_sos
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T08:25:53.348146+00:00
-- url     : https://prove2.me/submissions/30a77716-b733-424f-b021-123251d69c8e

import Definitions.hex_02.hex_12.Def_SPQPoly_p32

open MvPolynomial MonomialOrder SPQPoly
open scoped MonomialOrder

private abbrev P := MvPolynomial (Fin 2) ℝ
private abbrev Exponent := Fin 2 →₀ ℕ

-- In graded lexicographic order, adding two polynomials with nonnegative
-- leading coefficients preserves the larger leading monomial.
private theorem add_head {p q : P} (hp : 0 ≤ degLex.leadingCoeff p)
    (hq : 0 ≤ degLex.leadingCoeff q) (h : degLex.degree q ≼[degLex] degLex.degree p) :
    degLex.degree (p + q) = degLex.degree p ∧ 0 ≤ degLex.leadingCoeff (p + q) := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact ⟨degLex.degree_add_of_lt hlt, (degLex.leadingCoeff_add_of_lt hlt).symm ▸ hp⟩
  have he : degLex.degree q = degLex.degree p := degLex.toSyn.injective heq
  by_cases hzero : p = 0
  · subst p
    simpa using And.intro he hq
  have hpos : 0 < degLex.leadingCoeff p :=
    lt_of_le_of_ne hp (Ne.symm (degLex.leadingCoeff_ne_zero_iff.mpr hzero))
  have hcoeff : 0 < coeff (degLex.degree p) (p + q) := by
    rw [coeff_add]
    change 0 < degLex.leadingCoeff p + coeff (degLex.degree p) q
    rw [← he]
    exact add_pos_of_pos_of_nonneg hpos hq
  have hd : degLex.degree (p + q) = degLex.degree p := by
    apply degLex.toSyn.injective
    apply le_antisymm
    · exact degLex.degree_add_le.trans (sup_le le_rfl h)
    · exact degLex.le_degree (mem_support_iff.mpr hcoeff.ne')
  exact ⟨hd, by simpa only [MonomialOrder.leadingCoeff, hd] using hcoeff.le⟩

private theorem add_no_cancellation {p q : P} (hp : 0 ≤ degLex.leadingCoeff p)
    (hq : 0 ≤ degLex.leadingCoeff q) :
    0 ≤ degLex.leadingCoeff (p + q) ∧
      p.totalDegree ≤ (p + q).totalDegree ∧ q.totalDegree ≤ (p + q).totalDegree := by
  rcases le_total (degLex.toSyn (degLex.degree q)) (degLex.toSyn (degLex.degree p)) with h | h
  · obtain ⟨hd, hc⟩ := add_head hp hq h
    exact ⟨hc, degLex_totalDegree_monotone (by rw [hd]),
      degLex_totalDegree_monotone (by rwa [hd])⟩
  · obtain ⟨hd, hc⟩ := add_head hq hp h
    rw [add_comm q p] at hd hc
    exact ⟨hc, degLex_totalDegree_monotone (by rwa [hd]),
      degLex_totalDegree_monotone (by rw [hd])⟩

-- Substituting x ↦ x², y ↦ y³ turns the weight 2i + 3j into ordinary degree.
private noncomputable def stretch : Exponent →+ Exponent where
  toFun d := Finsupp.equivFunOnFinite.symm (fun i => ![2, 3] i * d i)
  map_zero' := Finsupp.ext fun _ => Nat.mul_zero _
  map_add' _ _ := Finsupp.ext fun _ => Nat.mul_add _ _ _

private theorem stretch_injective : Function.Injective stretch := by
  intro a b h
  apply Finsupp.ext
  intro i
  have hi := congrArg (fun d : Exponent => d i) h
  change ![2, 3] i * a i = ![2, 3] i * b i at hi
  fin_cases i <;> simp_all

private theorem stretch_degree (d : Exponent) : (stretch d).degree = 2 * d 0 + 3 * d 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  rfl

private noncomputable def dilate : P →ₐ[ℝ] P := AddMonoidAlgebra.mapDomainAlgHom ℝ ℝ stretch

private theorem coeff_dilate (q : P) (d : Exponent) :
    coeff (stretch d) (dilate q) = coeff d q :=
  Finsupp.mapDomain_apply stretch_injective _ _

private theorem dilate_monomial (d : Exponent) (r : ℝ) :
    dilate (monomial d r) = monomial (stretch d) r :=
  AddMonoidAlgebra.mapDomain_single

-- Exactly the lattice points in half of the Newton triangle of p32.
private def powers : Fin 7 → Fin 2 → ℕ :=
  ![![0,0], ![1,0], ![0,1], ![2,0], ![1,1], ![0,2], ![3,0]]

private noncomputable def expVec (i : Fin 7) : Exponent :=
  Finsupp.equivFunOnFinite.symm (powers i)

private theorem expVec_inj : Function.Injective expVec := by
  have unique : ∀ i j : Fin 7, powers i = powers j → i = j := by decide
  intro i j h
  exact unique i j (congrArg (fun e : Exponent => (e : Fin 2 → ℕ)) h)

private theorem covers_triangle (d : Exponent) (hd : (stretch d).degree ≤ 6) :
    ∃ i, expVec i = d := by
  rw [stretch_degree] at hd
  have cover : ∀ a : Fin 4, ∀ b : Fin 3, 2*a.val + 3*b.val ≤ 6 →
      ∃ i : Fin 7, powers i = ![a.val, b.val] := by decide
  obtain ⟨i, hi⟩ := cover ⟨d 0, by omega⟩ ⟨d 1, by omega⟩ hd
  refine ⟨i, Finsupp.ext fun k => ?_⟩
  change powers i k = d k
  rw [hi]
  fin_cases k <;> rfl

private theorem triangle_expansion (q : P) (hq : (dilate q).totalDegree ≤ 6) :
    q = ∑ i : Fin 7, monomial (expVec i) (coeff (expVec i) q) := by
  classical
  apply MvPolynomial.ext
  intro d
  rw [coeff_sum]
  by_cases h : ∃ i, expVec i = d
  · obtain ⟨i, rfl⟩ := h
    simp [coeff_monomial, expVec_inj.eq_iff]
  · have hz : coeff d q = 0 := by
      by_contra hn
      have hmem : stretch d ∈ (dilate q).support := by
        rwa [mem_support_iff, coeff_dilate]
      exact h (covers_triangle d ((le_totalDegree hmem).trans hq))
    simp [coeff_monomial, not_exists.mp h, hz]

-- Dual certificate of Ahmadi, Dibek and Hall, Theorem 3.2, pp. 9–10.
private def weight : ℕ → ℕ → ℤ
  | 0, 0 => 11156
  | 1, 0 => -2031
  | 0, 1 => 8817
  | 2, 0 => 4897
  | 1, 1 => -127
  | 0, 2 => 8436
  | 3, 0 => -1457
  | 2, 1 => 3005
  | 1, 2 => -292
  | 0, 3 => 7015
  | 4, 0 => 3302
  | 3, 1 => -37
  | 2, 2 => 3639
  | 1, 3 => 759
  | 0, 4 => 6730
  | 5, 0 => -1105
  | 4, 1 => 1873
  | 3, 2 => -274
  | 6, 0 => 2245
  | _, _ => 0

private def moment (d : Exponent) : ℤ := weight (d 0) (d 1)

private noncomputable def separator : P →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ (fun d : Exponent => (moment d : ℝ))).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

private theorem separator_monomial (d : Exponent) (r : ℝ) :
    separator (monomial d r) = r * (moment d : ℝ) := by
  change Finsupp.linearCombination ℝ _ (Finsupp.single d r) = _
  rw [Finsupp.linearCombination_single, smul_eq_mul]

private theorem separator_p32 : separator p32 = -5 := by
  simp only [p32, X_pow_eq_monomial]
  simp only [X, C_apply, monomial_mul, map_add, map_sub, separator_monomial]
  simp (config := { decide := true }) [moment, weight]
  norm_num

private theorem degree_p32 : (dilate p32).totalDegree ≤ 12 := by
  simp only [p32, X_pow_eq_monomial, sub_eq_add_neg]
  simp only [X, C_apply, monomial_mul, map_add, map_neg]
  simp only [dilate_monomial]
  -- Bound the degree of the sum by bounding each of its nine monomials.
  iterate 8 refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  all_goals
    try rw [totalDegree_neg]
    apply (totalDegree_monomial_le _ _).trans
    change (stretch _).degree ≤ 12
    rw [stretch_degree]
    simp (config := { decide := true })

-- Each entry is the separator applied to the product of two basis monomials.
private def gram : Fin 7 → Fin 7 → ℤ :=
  ![![11156, -2031, 8817, 4897, -127, 8436, -1457],
    ![-2031, 4897, -127, -1457, 3005, -292, 3302],
    ![8817, -127, 8436, 3005, -292, 7015, -37],
    ![4897, -1457, 3005, 3302, -37, 3639, -1105],
    ![-127, 3005, -292, -37, 3639, 759, 1873],
    ![8436, -292, 7015, 3639, 759, 6730, -274],
    ![-1457, 3302, -37, -1105, 1873, -274, 2245]]

private theorem gram_entry (i j : Fin 7) : moment (expVec i + expVec j) = gram i j := by
  have entries : ∀ i j : Fin 7, moment (expVec i + expVec j) = gram i j := by decide
  exact entries i j

-- Exact LDLᵀ square completion of the paper's integer moment matrix.
private theorem gram_nonneg (c : Fin 7 → ℝ) :
    0 ≤ ∑ i : Fin 7, ∑ j : Fin 7, (c i * c j) * (gram i j : ℝ) := by
  let r0 : ℝ :=
    11156 * c 0 - 2031 * c 1 + 8817 * c 2 + 4897 * c 3 - 127 * c 4 + 8436 * c 5 - 1457 * c 6
  let r1 : ℝ :=
    50505971 * c 1 + 16490515 * c 2 - 6308485 * c 3 + 33265843 * c 4 + 13875964 * c 5
      + 33877945 * c 6
  let r2 : ℝ :=
    49746619657 * c 2 - 34376788854 * c 3 - 58851039283 * c 4 - 2949324687 * c 5
      + 6212453327 * c 6
  let r3 : ℝ :=
    30417294393845 * c 3 - 20595902579398 * c 4 + 2535469266541 * c 5 - 56340132299 * c 6
  let r4 : ℝ :=
    447580073246683 * c 4 + 37252180435394 * c 5 + 30552697800004 * c 6
  let r5 : ℝ :=
    288026539712629 * c 5 + 168279400801718 * c 6
  let r6 : ℝ :=
    c 6
  calc
    0 ≤ r0 ^ 2 / 11156 +
        r1 ^ 2 / 563444612476 +
        r2 ^ 2 / 2512501329744471947 +
        r3 ^ 2 / 1513157575205605576811165 +
        r4 ^ 2 / 13614174852763065283641866135 +
        2 * r5 ^ 2 / 128914939741567137737847459607 +
        541355643175286 * r6 ^ 2 / 288026539712629 := by positivity
    _ = _ := by
      simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
        gram, Matrix.cons_val_zero, Matrix.cons_val_succ, r0, r1, r2, r3, r4, r5, r6]
      push_cast
      ring

private theorem separator_square (q : P) (hq : (dilate q).totalDegree ≤ 6) :
    0 ≤ separator (q * q) := by
  classical
  let c (i : Fin 7) := coeff (expVec i) q
  have expansion : q = ∑ i, monomial (expVec i) (c i) := triangle_expansion q hq
  have h := gram_nonneg c
  rw [expansion]
  rw [Finset.sum_mul]
  simpa only [Finset.mul_sum, map_sum, monomial_mul, separator_monomial, gram_entry] using h

private theorem separator_sos {s : P} (hs : IsSumSq s) :
    0 ≤ degLex.leadingCoeff (dilate s) ∧ ((dilate s).totalDegree ≤ 12 → 0 ≤ separator s) := by
  induction hs with
  | zero => simp [MonomialOrder.leadingCoeff_zero]
  | @sq_add a r _ ih =>
    have hsq : 0 ≤ degLex.leadingCoeff (dilate a * dilate a) := by
      rw [degLex.leadingCoeff_mul]
      exact mul_self_nonneg _
    obtain ⟨hc, ha, hr⟩ := add_no_cancellation hsq ih.1
    refine ⟨by simpa only [map_add, map_mul] using hc, fun hd => ?_⟩
    simp only [map_add, map_mul] at hd
    rw [map_add]
    apply add_nonneg _ (ih.2 (hr.trans hd))
    apply separator_square
    by_cases hz : dilate a = 0
    · simp [hz]
    · rw [totalDegree_mul_of_isDomain hz hz] at ha
      omega

theorem solution : ¬ IsSumSq p32 := by
  intro hs
  have h := (separator_sos hs).2 degree_p32
  rw [separator_p32] at h
  norm_num at h
