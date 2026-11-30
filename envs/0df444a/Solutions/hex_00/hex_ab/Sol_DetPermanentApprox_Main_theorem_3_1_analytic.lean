-- Prove2me | solution 1 for DetPermanentApprox.Main.theorem_3_1_analytic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:34:06.365918+00:00
-- url     : https://prove2.me/submissions/2cc8fd7a-2488-4148-bbcf-0a078dbc9083

import Mathlib
import Definitions.hex_7a.hex_6a.Def_DetPermanentApprox_Main_Surrogate
import Theorems.hex_a9.hex_89.Thm_DetPermanentApprox_Main_lemma_3_3

-- ===== part deg =====

namespace DetPermanentApprox.Main.CVX
open MvPolynomial

set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

lemma matchingPolynomial_deg (G : Graph V E) (j : ℕ) :
    (matchingPolynomial G j).totalDegree ≤ j := by
  unfold matchingPolynomial
  refine (totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun M _ => ?_
  split_ifs with h
  · refine (totalDegree_finsetProd _ _).trans ?_
    simp [totalDegree_X, h]
  · simp

lemma sCoefficient_deg (G : Graph V E) (K : ℚ) (l : ℕ) :
    (sCoefficient G K l).totalDegree ≤ l := by
  unfold sCoefficient
  refine (totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun j hj => ?_
  refine (totalDegree_mul _ _).trans ?_
  have := matchingPolynomial_deg G (j + 1)
  have hj' := Finset.mem_range.mp hj
  simp only [totalDegree_C, zero_add]
  omega

lemma lambdaCoefficients_length (G : Graph V E) (K : ℚ) (l : ℕ) :
    (lambdaCoefficients G K l).length = l := by
  induction l with
  | zero => rfl
  | succ l ih => simp [lambdaCoefficients, ih]

lemma lambdaCoefficients_deg (G : Graph V E) (K : ℚ) (l : ℕ) :
    ∀ j, ((lambdaCoefficients G K l).getD j 0).totalDegree ≤ j + 1 := by
  induction l with
  | zero => intro j; simp [lambdaCoefficients]
  | succ l ih =>
    intro j
    have hlen := lambdaCoefficients_length G K l
    simp only [lambdaCoefficients]
    rcases lt_trichotomy j l with h | h | h
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact ih j
    · subst h
      rw [List.getD_append_right _ _ _ _ (by omega)]
      simp only [hlen, Nat.sub_self, List.getD_cons_zero]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact sCoefficient_deg G K _
      · refine (totalDegree_mul _ _).trans ?_
        simp only [totalDegree_C, zero_add]
        refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
        have hi' := Finset.mem_range.mp hi
        refine (totalDegree_mul _ _).trans ?_
        have h1 : (C ((i + 1 : ℕ) : ℚ) * (lambdaCoefficients G K j).getD i 0).totalDegree ≤ i + 1 := by
          refine (totalDegree_mul _ _).trans ?_
          simp only [totalDegree_C, zero_add]; exact ih i
        have h2 := sCoefficient_deg G K (j - i)
        omega
    · rw [List.getD_append_right _ _ _ _ (by omega)]
      rw [List.getD_eq_default _ _ (by simp [hlen]; omega)]
      simp

lemma taylorPolynomial_deg (G : Graph V E) (K : ℚ) (m : ℕ) :
    (taylorPolynomial G K m).totalDegree ≤ m := by
  unfold taylorPolynomial
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => ?_)
  refine (totalDegree_mul _ _).trans ?_
  simp only [totalDegree_C, zero_add]
  have := lambdaCoefficients_deg G K m j
  have := Finset.mem_range.mp hj
  omega

lemma surrogate_deg (G : Graph V E) (K : ℚ) (η : ℝ) (hm : 1 ≤ truncationDegree K η) :
    (surrogate G K η).totalDegree ≤ truncationDegree K η := by
  unfold surrogate
  split_ifs
  · simp
  · refine (totalDegree_add _ _).trans (max_le (taylorPolynomial_deg _ _ _) ?_)
    refine (totalDegree_mul _ _).trans ?_
    simp only [totalDegree_C, zero_add]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun e _ => ?_)
    rw [totalDegree_X]; exact hm

end DetPermanentApprox.Main.CVX

-- ===== part m =====

namespace DetPermanentApprox.Main.CVX

lemma beta_real (K : ℚ) (hK : 1 ≤ K) (j : ℕ) :
    (beta K j : ℝ) = 400 * (K : ℝ) * (8 * K + 1) * (8 * (K : ℝ) / (8 * K + 1)) ^ (j + 1) := by
  have hK' : (0 : ℝ) < 8 * K + 1 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  unfold beta qratio
  push_cast
  field_simp
  ring

lemma beta_nonneg (K : ℚ) (hK : 1 ≤ K) (j : ℕ) : 0 ≤ (beta K j : ℝ) := by
  rw [beta_real K hK]
  have : (1 : ℝ) ≤ K := by exact_mod_cast hK
  positivity

lemma q_le_exp (K : ℝ) (hK : 1 ≤ K) (j : ℕ) :
    (8 * K / (8 * K + 1)) ^ j ≤ Real.exp (-(j : ℝ) / (8 * K + 1)) := by
  have h8 : (0 : ℝ) < 8 * K + 1 := by linarith
  have hq : 8 * K / (8 * K + 1) = 1 + (-(1 / (8 * K + 1))) := by field_simp; ring
  have h1 : 8 * K / (8 * K + 1) ≤ Real.exp (-(1 / (8 * K + 1))) := by
    rw [hq, add_comm]; exact Real.add_one_le_exp _
  have h0 : 0 ≤ 8 * K / (8 * K + 1) := by positivity
  calc (8 * K / (8 * K + 1)) ^ j ≤ (Real.exp (-(1 / (8 * K + 1)))) ^ j := pow_le_pow_left₀ h0 h1 j
    _ = Real.exp (-(j : ℝ) / (8 * K + 1)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring

/-- The explicit good index. -/
lemma exists_good (K : ℚ) (hK : 1 ≤ K) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ j : ℕ, 2 * (beta K j : ℝ) * K ≤ η ∧ (j : ℝ) ≤ 146 * K * Real.log (2 * K / η) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set k : ℝ := (K : ℝ) with hkdef
  set L := Real.log (2 * k / η) with hL
  have h2K : 2 ≤ 2 * k / η := by
    rw [le_div_iff₀ hη]; nlinarith
  have hlog2 : Real.log 2 > 1 / 2 := by
    have := Real.log_two_gt_d9; linarith
  have hLpos : Real.log 2 ≤ L := Real.log_le_log (by norm_num) h2K
  refine ⟨⌈16 * (8 * k + 1) * L⌉₊, ?_, ?_⟩
  · set j := ⌈16 * (8 * k + 1) * L⌉₊
    have hj : 16 * (8 * k + 1) * L ≤ (j : ℝ) := Nat.le_ceil _
    rw [beta_real K hK]
    have h8 : (0 : ℝ) < 8 * k + 1 := by linarith
    have hq := q_le_exp k hK1 (j + 1)
    have hexp : Real.exp (-((j + 1 : ℕ) : ℝ) / (8 * k + 1)) ≤ Real.exp (-(16 * L)) := by
      apply Real.exp_le_exp.mpr
      rw [div_le_iff₀ h8]; push_cast; nlinarith
    have hx : Real.exp (-(16 * L)) = (η / (2 * k)) ^ 16 := by
      rw [show -(16 * L) = (16 : ℕ) * (-L) by push_cast; ring, Real.exp_nat_mul, Real.exp_neg,
        hL, Real.exp_log (by positivity)]
      congr 1; field_simp
    set x := η / (2 * k) with hxdef
    have hx0 : 0 < x := by positivity
    have hx1 : x ≤ 1 / 2 := by rw [hxdef, div_le_iff₀ (by positivity)]; nlinarith
    have hkx : k * x = η / 2 := by rw [hxdef]; field_simp
    have hbig : 2 * (400 * k * (8 * k + 1) * (8 * k / (8 * k + 1)) ^ (j + 1)) * k ≤
        800 * k ^ 2 * (8 * k + 1) * x ^ 16 := by
      have : (8 * k / (8 * k + 1)) ^ (j + 1) ≤ x ^ 16 := hq.trans (hexp.trans hx.le)
      have hc : 0 ≤ 800 * k ^ 2 * (8 * k + 1) := by positivity
      nlinarith
    refine hbig.trans ?_
    -- 800 k^2 (8k+1) x^16 ≤ 7200 k^3 x^16 = 7200 (kx)^3 x^13 ≤ 900 η^3 / 2^13 ≤ η
    have hk3 : 800 * k ^ 2 * (8 * k + 1) ≤ 7200 * k ^ 3 := by nlinarith
    have hx13 : x ^ 13 ≤ (1 / 2) ^ 13 := pow_le_pow_left₀ hx0.le hx1 13
    calc 800 * k ^ 2 * (8 * k + 1) * x ^ 16 ≤ 7200 * k ^ 3 * x ^ 16 := by
          have : 0 ≤ x ^ 16 := by positivity
          nlinarith
      _ = 7200 * (k * x) ^ 3 * x ^ 13 := by ring
      _ ≤ 7200 * (η / 2) ^ 3 * (1 / 2) ^ 13 := by
          rw [hkx]; gcongr
      _ ≤ η := by
          have : η ^ 3 ≤ η := by
            have : η ^ 2 ≤ 1 := by nlinarith
            nlinarith
          nlinarith
  · have hj : (⌈16 * (8 * k + 1) * L⌉₊ : ℝ) ≤ 16 * (8 * k + 1) * L + 1 :=
      (Nat.ceil_lt_add_one (by nlinarith)).le
    refine hj.trans ?_
    nlinarith

lemma trunc_spec (K : ℚ) (hK : 1 ≤ K) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    2 * (beta K (truncationDegree K η) : ℝ) * K ≤ η ∧
    (truncationDegree K η : ℝ) ≤ 146 * K * Real.log (2 * K / η) ∧
    1 ≤ truncationDegree K η := by
  obtain ⟨j, hj, hjb⟩ := exists_good K hK η hη hη1
  have hne : ({j : ℕ | 2 * (beta K j : ℝ) * (K : ℝ) ≤ η} : Set ℕ).Nonempty := ⟨j, hj⟩
  have hmem := Nat.sInf_mem hne
  have hle : truncationDegree K η ≤ j := Nat.sInf_le hj
  refine ⟨hmem, ?_, ?_⟩
  · exact (Nat.cast_le.mpr hle).trans hjb
  · by_contra h0
    push Not at h0
    have h0' : truncationDegree K η = 0 := by omega
    have := hmem
    simp only [Set.mem_ofPred_eq] at this
    unfold truncationDegree at h0'
    rw [h0'] at this
    rw [beta_real K hK] at this
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have h8 : (0 : ℝ) < 8 * K + 1 := by linarith
    have : 400 * (K : ℝ) * (8 * K + 1) * (8 * K / (8 * K + 1)) ^ (0 + 1) = 3200 * K ^ 2 := by
      rw [zero_add, pow_one, show 400 * (K : ℝ) * (8 * K + 1) * (8 * K / (8 * K + 1)) =
        400 * K * ((8 * K + 1) * (8 * K / (8 * K + 1))) by ring, mul_div_cancel₀ _ h8.ne']
      ring
    nlinarith

end DetPermanentApprox.Main.CVX

-- ===== part conv =====

namespace DetPermanentApprox.Main.CVX
open MvPolynomial
set_option linter.unusedSectionVars false

noncomputable section
attribute [local instance] Classical.propDecidable
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

lemma evaluate_contDiff (P : Poly E) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z : E → ℝ => evaluate P (expWeights z)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [evaluate, eval₂_C]; exact contDiff_const
  | add p q hp hq => simp only [evaluate, eval₂_add]; exact hp.add hq
  | mul_X p e hp =>
    simp only [evaluate, eval₂_mul, eval₂_X]
    exact hp.mul (Real.contDiff_exp.comp (contDiff_apply ℝ ℝ e))

lemma mdWeight_exp (G : Graph V E) (z : E → ℝ) (M : Finset E) :
    MaxEntOCRS.mdWeight G (expWeights z) M =
      if EdmondsMatching65.Polyhedron.IsMatching G M then Real.exp (∑ e ∈ M, z e) else 0 := by
  unfold MaxEntOCRS.mdWeight
  by_cases h : EdmondsMatching65.Polyhedron.IsMatching G M
  · simp [h, expWeights, ← Real.exp_sum]
  · simp [h]

lemma Z_exp (G : Graph V E) (z : E → ℝ) :
    Z G (expWeights z) = ∑ M : Finset E,
      if EdmondsMatching65.Polyhedron.IsMatching G M then Real.exp (∑ e ∈ M, z e) else 0 := by
  show MaxEntOCRS.partitionFn G _ = _
  unfold MaxEntOCRS.partitionFn
  exact Finset.sum_congr rfl (fun M _ => mdWeight_exp G z M)

lemma Z_exp_ge_one (G : Graph V E) (z : E → ℝ) : 1 ≤ Z G (expWeights z) := by
  rw [Z_exp]
  have h0 : EdmondsMatching65.Polyhedron.IsMatching G (∅ : Finset E) := by
    intro e he; simp at he
  have := Finset.single_le_sum (f := fun M : Finset E =>
      if EdmondsMatching65.Polyhedron.IsMatching G M then Real.exp (∑ e ∈ M, z e) else 0)
    (s := Finset.univ) (fun M _ => by split_ifs <;> positivity) (Finset.mem_univ ∅)
  simpa [h0] using this

lemma Z_exp_contDiff (G : Graph V E) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z : E → ℝ => Z G (expWeights z)) := by
  have : (fun z : E → ℝ => Z G (expWeights z)) = fun z => ∑ M : Finset E,
      if EdmondsMatching65.Polyhedron.IsMatching G M then Real.exp (∑ e ∈ M, z e) else 0 := by
    funext z; exact Z_exp G z
  rw [this]
  refine ContDiff.sum (fun M _ => ?_)
  split_ifs
  · exact Real.contDiff_exp.comp (ContDiff.sum (fun e _ => contDiff_apply ℝ ℝ e))
  · exact contDiff_const

lemma errorFunction_contDiff (G : Graph V E) (K : ℚ) (m : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (errorFunction G K m) := by
  have : errorFunction G K m = fun z => Real.log (Z G (expWeights z)) -
      evaluate (taylorPolynomial G K m) (expWeights z) := rfl
  rw [this]
  exact (Z_exp_contDiff G).log (fun z => (lt_of_lt_of_le one_pos (Z_exp_ge_one G z)).ne') |>.sub
    (evaluate_contDiff _)

/-- Log-convexity of the matching partition function in logarithmic coordinates. -/
lemma logZ_convex (G : Graph V E) :
    ConvexOn ℝ Set.univ (fun z : E → ℝ => Real.log (Z G (expWeights z))) := by
  refine ⟨convex_univ, ?_⟩
  intro y1 _ y2 _ a b ha hb hab
  simp only [smul_eq_mul]
  set Z1 := Z G (expWeights y1)
  set Z2 := Z G (expWeights y2)
  have hZ1 : 0 < Z1 := lt_of_lt_of_le one_pos (Z_exp_ge_one G y1)
  have hZ2 : 0 < Z2 := lt_of_lt_of_le one_pos (Z_exp_ge_one G y2)
  have hZ : 0 < Z G (expWeights (a • y1 + b • y2)) :=
    lt_of_lt_of_le one_pos (Z_exp_ge_one G _)
  set S := a * Real.log Z1 + b * Real.log Z2
  rw [← Real.log_exp S]
  apply Real.log_le_log hZ
  rw [Z_exp]
  have key : ∀ M : Finset E,
      (if EdmondsMatching65.Polyhedron.IsMatching G M then
        Real.exp (∑ e ∈ M, (a • y1 + b • y2) e) else 0) ≤
      Real.exp S * (a * ((if EdmondsMatching65.Polyhedron.IsMatching G M then
          Real.exp (∑ e ∈ M, y1 e) else 0) / Z1) +
        b * ((if EdmondsMatching65.Polyhedron.IsMatching G M then
          Real.exp (∑ e ∈ M, y2 e) else 0) / Z2)) := by
    intro M
    split_ifs
    · set l1 := ∑ e ∈ M, y1 e
      set l2 := ∑ e ∈ M, y2 e
      have hl : ∑ e ∈ M, (a • y1 + b • y2) e = a * l1 + b * l2 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, l1, l2]
      rw [hl]
      have hc := (convexOn_exp.2 (Set.mem_univ (l1 - Real.log Z1)) (Set.mem_univ (l2 - Real.log Z2))
        ha hb hab)
      simp only [smul_eq_mul] at hc
      rw [Real.exp_sub, Real.exp_sub, Real.exp_log hZ1, Real.exp_log hZ2] at hc
      have : a * l1 + b * l2 = S + (a * (l1 - Real.log Z1) + b * (l2 - Real.log Z2)) := by
        simp only [S]; ring
      rw [this, Real.exp_add]
      exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
    · simp
  refine (Finset.sum_le_sum (fun M _ => key M)).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_div, ← Finset.sum_div, ← Z_exp, ← Z_exp]
  simp only [Z1, Z2] at *
  rw [div_self hZ1.ne', div_self hZ2.ne', mul_one, mul_one, hab, mul_one]


lemma degreeRegion_convex (G : Graph V E) (K : ℝ) : Convex ℝ (degreeRegion G K) := by
  intro y1 h1 y2 h2 a b ha hb hab v
  have h1v := h1 v
  have h2v := h2 v
  calc (∑ e, if Incident G v e then Real.exp ((a • y1 + b • y2) e) else 0)
      ≤ ∑ e, (a * (if Incident G v e then Real.exp (y1 e) else 0) +
          b * (if Incident G v e then Real.exp (y2 e) else 0)) := by
        apply Finset.sum_le_sum; intro e _
        split_ifs
        · have := convexOn_exp.2 (Set.mem_univ (y1 e)) (Set.mem_univ (y2 e)) ha hb hab
          simpa [smul_eq_mul] using this
        · simp
    _ = a * (∑ e, if Incident G v e then Real.exp (y1 e) else 0) +
          b * (∑ e, if Incident G v e then Real.exp (y2 e) else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ a * K + b * K := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (by convert h1v) ha
        · exact mul_le_mul_of_nonneg_left (by convert h2v) hb
    _ = K := by rw [← add_mul, hab, one_mul]

end
end DetPermanentApprox.Main.CVX

-- ===== part H =====

namespace DetPermanentApprox.Main.CVX
set_option linter.unusedSectionVars false
variable {E : Type} [Fintype E] [DecidableEq E]

lemma hasDerivAt_line (y d : E → ℝ) (s : ℝ) : HasDerivAt (fun s : ℝ => y + s • d) d s := by
  simpa using ((hasDerivAt_id s).smul_const d).const_add y

lemma hasDerivAt_comp_line (φ : (E → ℝ) → ℝ) (y d : E → ℝ) (s : ℝ)
    (hφ : DifferentiableAt ℝ φ (y + s • d)) :
    HasDerivAt (fun s : ℝ => φ (y + s • d)) (fderiv ℝ φ (y + s • d) d) s :=
  hφ.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_line y d s)

lemma hasDerivAt_W (y d : E → ℝ) (c : E → ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∑ e, Real.exp ((y + s • d) e) * c e)
      (∑ e, Real.exp ((y + s • d) e) * d e * c e) s := by
  have : ∀ e ∈ (Finset.univ : Finset E), HasDerivAt (fun s : ℝ => Real.exp ((y + s • d) e) * c e)
      (Real.exp ((y + s • d) e) * d e * c e) s := by
    intro e _
    have h1 : HasDerivAt (fun s : ℝ => (y + s • d) e) (d e) s := by
      simpa using ((hasDerivAt_id s).mul_const (d e)).const_add (y e)
    exact (h1.exp).mul_const (c e)
  exact HasDerivAt.fun_sum this

/-- A `C²` correction whose Hessian is dominated by that of `β Σ exp(y_e)` gives a convex function. -/
lemma convex_of_hessian_dom (f : (E → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (β : ℝ) (D : Set (E → ℝ))
    (hD : Convex ℝ D)
    (hhess : ∀ y ∈ D, ∀ a : E → ℝ,
      |fderiv ℝ (fun z => fderiv ℝ f z a) y a| ≤ β * ∑ e, Real.exp (y e) * a e ^ 2) :
    ConvexOn ℝ D (fun z => β * ∑ e, Real.exp (z e) - f z) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf2 : ∀ d : E → ℝ, Differentiable ℝ (fun z => fderiv ℝ f z d) := by
    intro d
    have : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
    exact (this.clm_apply contDiff_const).differentiable (by norm_num)
  refine ⟨hD, ?_⟩
  intro y1 hy1 y2 hy2 a b ha hb hab
  set d := y2 - y1
  set g : ℝ → ℝ := fun s => β * ∑ e, Real.exp ((y1 + s • d) e) - f (y1 + s • d) with hg
  have hg1 : ∀ s, HasDerivAt g (β * ∑ e, Real.exp ((y1 + s • d) e) * d e -
      fderiv ℝ f (y1 + s • d) d) s := by
    intro s
    have h1 := hasDerivAt_W y1 d (fun _ => 1) s
    simp only [mul_one] at h1
    exact (h1.const_mul β).sub (hasDerivAt_comp_line f y1 d s (hf1 _))
  have hdg : deriv g = fun s => β * ∑ e, Real.exp ((y1 + s • d) e) * d e -
      fderiv ℝ f (y1 + s • d) d := funext fun s => (hg1 s).deriv
  have hg2 : ∀ s, HasDerivAt (deriv g) (β * ∑ e, Real.exp ((y1 + s • d) e) * d e * d e -
      fderiv ℝ (fun z => fderiv ℝ f z d) (y1 + s • d) d) s := by
    intro s
    rw [hdg]
    have h1 := hasDerivAt_W y1 d d s
    exact (h1.const_mul β).sub (hasDerivAt_comp_line _ y1 d s (hf2 d _))
  have hgc : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g := by
    apply convexOn_of_deriv2_nonneg (convex_Icc 0 1)
    · exact fun s _ => (hg1 s).continuousAt.continuousWithinAt
    · exact fun s _ => (hg1 s).differentiableAt.differentiableWithinAt
    · exact fun s _ => (hg2 s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hmem : y1 + s • d ∈ D := by
        have := hD hy1 hy2 (by linarith [hs.2] : (0:ℝ) ≤ 1 - s) hs.1.le (by ring)
        convert this using 1
        funext e; simp [d]; ring
      rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, (hg2 s).deriv]
      have hb := (abs_le.mp (hhess _ hmem d)).2
      have : ∑ e, Real.exp ((y1 + s • d) e) * d e * d e = ∑ e, Real.exp ((y1 + s • d) e) * d e ^ 2 := by
        congr 1; funext e; ring
      rw [this]; linarith
  have := hgc.2 (Set.mem_Icc.mpr ⟨le_refl 0, zero_le_one⟩) (Set.mem_Icc.mpr ⟨zero_le_one, le_refl 1⟩)
    ha hb hab
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at this
  have e0 : y1 + (0 : ℝ) • d = y1 := by simp
  have e1 : y1 + (1 : ℝ) • d = y2 := by simp [d]
  have eb : y1 + b • d = a • y1 + b • y2 := by
    funext e; simp [d]; rw [show a = 1 - b by linarith]; ring
  simp only [hg, e0, e1, eb] at this
  simpa [smul_eq_mul] using this

end DetPermanentApprox.Main.CVX

-- ===== part err =====

namespace DetPermanentApprox.Main.CVX
open MvPolynomial
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

lemma evaluate_surrogate (G : Graph V E) (K : ℚ) (η : ℝ) (hE : Fintype.card E ≠ 0) (y : E → ℝ) :
    evaluate (surrogate G K η) (expWeights y) =
      evaluate (taylorPolynomial G K (truncationDegree K η)) (expWeights y) +
        (beta K (truncationDegree K η) : ℝ) * ∑ e, Real.exp (y e) := by
  unfold surrogate
  rw [if_neg hE]
  simp [evaluate, eval₂_add, eval₂_mul, eval₂_C, MvPolynomial.eval₂_sum, expWeights]

lemma evaluate_surrogate_empty (G : Graph V E) (K : ℚ) (η : ℝ) (hE : Fintype.card E = 0)
    (y : E → ℝ) : evaluate (surrogate G K η) (expWeights y) = 0 := by
  unfold surrogate
  rw [if_pos hE]
  simp [evaluate]

lemma Z_empty (G : Graph V E) (hE : Fintype.card E = 0) (w : E → ℝ) : Z G w = 1 := by
  have : IsEmpty E := Fintype.card_eq_zero_iff.mp hE
  show MaxEntOCRS.partitionFn G w = 1
  unfold MaxEntOCRS.partitionFn MaxEntOCRS.mdWeight
  have h0 : EdmondsMatching65.Polyhedron.IsMatching G (∅ : Finset E) := by
    intro e he; simp at he
  rw [Finset.sum_eq_single (∅ : Finset E)]
  · simp [h0]
  · intro M _ hM; exact absurd (Subsingleton.elim M ∅) hM
  · intro h; exact absurd (Finset.mem_univ _) h

lemma two_W_le (G : Graph V E) (K : ℝ) (y : E → ℝ) (hy : y ∈ degreeRegion G K) :
    2 * ∑ e, Real.exp (y e) ≤ Fintype.card V * K := by
  have hsum : (∑ v, ∑ e, if Incident G v e then Real.exp (y e) else 0) ≤ Fintype.card V * K := by
    calc (∑ v, ∑ e, if Incident G v e then Real.exp (y e) else 0) ≤ ∑ _v : V, K :=
          Finset.sum_le_sum (fun v _ => by convert hy v)
      _ = Fintype.card V * K := by simp
  refine le_trans ?_ hsum
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  have hl := G.loopless e
  unfold Incident
  revert hl
  generalize G.ends e = z
  induction z using Sym2.ind with
  | h u w =>
    intro hl
    have huw : u ≠ w := fun h => hl (Sym2.mk_isDiag_iff.mpr h)
    have key : 2 * Real.exp (y e) ≤ ∑ v, (if v ∈ s(u, w) then Real.exp (y e) else 0) := calc
      2 * Real.exp (y e) = ∑ v ∈ {u, w}, (if v ∈ s(u, w) then Real.exp (y e) else 0) := by
          rw [Finset.sum_pair huw]; simp; ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => by split_ifs <;> positivity)
    refine le_of_le_of_eq key ?_
    exact Finset.sum_congr rfl (fun v _ => by congr 1)

end
end DetPermanentApprox.Main.CVX


open DetPermanentApprox.Main in
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (G : DetPermanentApprox.Main.Graph V E), IsSimple G → 2 ≤ Fintype.card V →
      ∀ K : ℚ, 1 ≤ K → ∀ η : ℝ, 0 < η → η ≤ 1 →
      (truncationDegree K η : ℝ) ≤ c * (K : ℝ) * Real.log (2 * (K : ℝ) / η) ∧
      (surrogate G K η).totalDegree ≤ truncationDegree K η ∧
      ConvexOn ℝ (degreeRegion G (K : ℝ)) (fun y => evaluate (surrogate G K η) (expWeights y)) ∧
      (∀ y ∈ degreeRegion G (K : ℝ),
        0 ≤ evaluate (surrogate G K η) (expWeights y) - Real.log (Z G (expWeights y)) ∧
        evaluate (surrogate G K η) (expWeights y) - Real.log (Z G (expWeights y)) ≤
          η * Fintype.card V / 2) := by
  refine ⟨146, by norm_num, ?_⟩
  intro V E _ _ _ _ G hG hN K hK η hη hη1
  obtain ⟨hβ, hmb, hm1⟩ := CVX.trunc_spec K hK η hη hη1
  have hβ0 := CVX.beta_nonneg K hK (truncationDegree K η)
  refine ⟨hmb, ?_, ?_, ?_⟩
  · by_cases hE : Fintype.card E = 0
    · simp [surrogate, hE]
    · exact CVX.surrogate_deg G K η hm1
  · by_cases hE : Fintype.card E = 0
    · have : (fun y => evaluate (surrogate G K η) (expWeights y)) = fun _ => (0 : ℝ) := by
        funext y; exact CVX.evaluate_surrogate_empty G K η hE y
      rw [this]
      exact convexOn_const 0 (CVX.degreeRegion_convex G K)
    · have hfun : (fun y => evaluate (surrogate G K η) (expWeights y)) = fun y =>
          Real.log (Z G (expWeights y)) +
            ((beta K (truncationDegree K η) : ℝ) * ∑ e, Real.exp (y e) -
              errorFunction G K (truncationDegree K η) y) := by
        funext y
        rw [CVX.evaluate_surrogate G K η hE y]
        unfold errorFunction; ring
      rw [hfun]
      have hD := CVX.degreeRegion_convex G (K : ℝ)
      refine ((CVX.logZ_convex G).subset (Set.subset_univ _) hD).add ?_
      exact CVX.convex_of_hessian_dom (errorFunction G K (truncationDegree K η))
        (CVX.errorFunction_contDiff G K _) _ _ hD
        (fun y hy a => (lemma_3_3 G hG hN K hK (truncationDegree K η) y hy).2.1 a)
  · intro y hy
    by_cases hE : Fintype.card E = 0
    · rw [CVX.evaluate_surrogate_empty G K η hE y, CVX.Z_empty G hE]
      simp only [Real.log_one, sub_zero, le_refl, true_and]
      positivity
    · rw [CVX.evaluate_surrogate G K η hE y]
      have h33 := (lemma_3_3 G hG hN K hK (truncationDegree K η) y hy).1
      have hW := CVX.two_W_le G (K : ℝ) y hy
      unfold errorFunction at h33
      have hws : weightSum (expWeights y) = ∑ e, Real.exp (y e) := rfl
      rw [hws] at h33
      set β := (beta K (truncationDegree K η) : ℝ)
      set W := ∑ e, Real.exp (y e)
      set T := evaluate (taylorPolynomial G K (truncationDegree K η)) (expWeights y)
      set L := Real.log (Z G (expWeights y))
      have hab := abs_le.mp h33
      have hN0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
      have h1 : 2 * β * W ≤ β * (Fintype.card V * K) := by nlinarith
      have h2 : β * (Fintype.card V * K) ≤ η * Fintype.card V / 2 := by nlinarith
      constructor <;> nlinarith
