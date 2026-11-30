-- Prove2me | Definitions.hex_48.hex_1c.Def_OnlinePerceptronIsolation_CLT_U2
-- name    : OnlinePerceptronIsolation_CLT_U2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:54:12.002876+00:00
-- url     : https://prove2.me/theorems/481c6417-54bd-4af7-943d-e3b7ad122e08
-- title:
--   Orthant CLT library, unit 2 (smoothed-indicator calculus, Stein bound, interpolation)
-- statement:
--   Library unit 2 of a formal proof of a high-dimensional central limit theorem for lower orthants (a variant of the Chernozhukov–Chetverikov–Koike nearly optimal CLT), used for the shell bound in Lemma 4.2 of Li–Schoenbach. It imports unit 1.
--
--   For the smoothed orthant indicator $F_\varepsilon(x)=\prod_j\Phi\big((u_j-x_j)/\varepsilon\big)$ it proves:
--
--   1. explicit formulas for the gradient and Hessian along lines, the Hessian bound $\sum_{j,k}|M_{jk}\,\partial_{jk}F_\varepsilon|\le \max|M|\,Q_2/\varepsilon^2$, and a trapezoid-rule error bound controlled by the fourth-order product quantity;
--   2. an exchangeable-pair Stein bound: for $W=n^{-1/2}\sum_i X_i$ with bounded centred i.i.d. summands,
--   $$\big|\mathbb E\langle S,\nabla^2G(W)\rangle-\mathbb E\langle W,\nabla G(W)\rangle\big|$$
--   is at most a covariance-fluctuation term plus a fourth-moment term evaluated at the leave-one-out sum;
--   3. the semigroup interpolation $\Psi(s)=\mathbb E\,F_{\sqrt{sb}}\big(\sqrt{1-s}\,W+\sqrt s\,AV\big)$, its derivative (heat equation and Gaussian integration by parts), continuity, and its endpoint values.
--
--   **Formalization Note** All declarations live in namespace `OPI`; the unit is sorry-free.
-- source:
--   Li–Schoenbach, Online Algorithms Cannot Find Isolated Perceptron Solutions (STOC'27 #485), proof of Lemma 4.2 (CLT step, Appendix A); Chernozhukov–Chetverikov–Koike 2023, Nearly optimal central limit theorem and bootstrap approximations in high dimensions, Ann. Appl. Probab., arXiv:2012.09513, Theorem 2.1 and Lemmas 6.2, 11.2

import Definitions.hex_7e.hex_72.Def_OnlinePerceptronIsolation_CLT_U1
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
namespace OPI
variable {d : ℕ}
theorem G4_zv_line (ε : ℝ) (u x c : Fin d → ℝ) (j : Fin d) (t : ℝ) :
    zv ε u (x + t • c) j = (u j - x j - t * c j) / ε := by
  simp only [zv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem G4_zv_line_deriv (ε : ℝ) (u x c : Fin d → ℝ) (j : Fin d) (t : ℝ) :
    HasDerivAt (fun t : ℝ => zv ε u (x + t • c) j) (-(c j) / ε) t := by
  have e : (fun t : ℝ => zv ε u (x + t • c) j) = fun t => (u j - x j - t * c j) / ε :=
    funext fun t => G4_zv_line ε u x c j t
  rw [e]
  have h := (((hasDerivAt_id t).mul_const (c j)).const_sub (u j - x j)).div_const ε
  exact h.congr_deriv (by ring)
theorem G4_prod_erase (z : Fin d → ℝ) (j : Fin d) :
    prodPhi z = Phi (z j) * ∏ k ∈ Finset.univ.erase j, Phi (z k) := by
  unfold prodPhi
  exact (Finset.mul_prod_erase _ (fun k => Phi (z k)) (Finset.mem_univ j)).symm
theorem G4_prod_erase_nonneg (z : Fin d → ℝ) (j : Fin d) :
    0 ≤ ∏ k ∈ Finset.univ.erase j, Phi (z k) :=
  Finset.prod_nonneg fun _ _ => (Phi_pos _).le
theorem G4_prod_erase_le_one (z : Fin d → ℝ) (j : Fin d) :
    ∏ k ∈ Finset.univ.erase j, Phi (z k) ≤ 1 :=
  Finset.prod_le_one (fun _ _ => (Phi_pos _).le) (fun _ _ => (Phi_lt_one _).le)
theorem G4_orthF_L1 (ε : ℝ) (u x : Fin d → ℝ) (j : Fin d) :
    orthF ε u x * L1 (zv ε u x j) =
      phi (zv ε u x j) * ∏ k ∈ Finset.univ.erase j, Phi (zv ε u x k) := by
  unfold orthF
  rw [G4_prod_erase _ j]
  have := (Phi_pos (zv ε u x j)).ne'
  simp only [L1, lam]
  field_simp
theorem orthF_line_deriv (ε : ℝ) (hε : 0 < ε) (u x c : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => orthF ε u (x + t • c)) (∑ j, c j * gradF ε u (x + t • c) j) t := by
  classical
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun j t => Phi (zv ε u (x + t • c) j))
    (f' := fun j => phi (zv ε u (x + t • c) j) * (-(c j) / ε))
    (fun j _ => (hasDerivAt_Phi _).comp t (G4_zv_line_deriv ε u x c j t))
  unfold orthF prodPhi
  refine h.congr_deriv ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have e := G4_orthF_L1 ε u (x + t • c) j
  unfold orthF prodPhi at e
  simp only [gradF, orthF, prodPhi, smul_eq_mul]
  rw [e]
  ring
theorem gradF_line_deriv (ε : ℝ) (hε : 0 < ε) (u x c : Fin d → ℝ) (j : Fin d) (t : ℝ) :
    HasDerivAt (fun t : ℝ => gradF ε u (x + t • c) j)
      (∑ k, c k * hessF ε u (x + t • c) j k) t := by
  classical
  have hP := orthF_line_deriv ε hε u x c t
  have hL := (hasDerivAt_L1 (zv ε u (x + t • c) j)).comp t (G4_zv_line_deriv ε u x c j t)
  have h := ((hP.mul hL).neg).div_const ε
  refine h.congr_deriv ?_
  set P := orthF ε u (x + t • c)
  set z := zv ε u (x + t • c)
  have hR : ∑ k, c k * hessF ε u (x + t • c) j k
      = ∑ k, c k * P * L1 (z j) * L1 (z k) / ε ^ 2 + c j * P * L2 (z j) / ε ^ 2 := by
    calc ∑ k, c k * hessF ε u (x + t • c) j k
        = ∑ k, (c k * P * L1 (z j) * L1 (z k) / ε ^ 2
            + (if j = k then c k * P * L2 (z j) / ε ^ 2 else 0)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [hessF]
          split_ifs <;> ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq]; simp
  have hL2 : -(∑ k, c k * gradF ε u (x + t • c) k) * L1 (z j) / ε
      = ∑ k, c k * P * L1 (z j) * L1 (z k) / ε ^ 2 := by
    rw [← Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [gradF, P, z]
    field_simp
  rw [hR, ← hL2]
  simp only [Function.comp_apply]
  field_simp
  ring
theorem orthF_nonneg (ε : ℝ) (u x : Fin d → ℝ) : 0 ≤ orthF ε u x := by
  unfold orthF prodPhi; exact Finset.prod_nonneg fun _ _ => (Phi_pos _).le
theorem orthF_le_one (ε : ℝ) (u x : Fin d → ℝ) : orthF ε u x ≤ 1 := by
  unfold orthF prodPhi
  exact Finset.prod_le_one (fun _ _ => (Phi_pos _).le) (fun _ _ => (Phi_lt_one _).le)
theorem G4_sum_sq_aux (a : ℝ) (bb cc : Fin d → ℝ) :
    ∑ j, ∑ k, (a * (bb j * bb k) + (if j = k then a * cc j else 0))
      = a * ((∑ j, bb j) ^ 2 + ∑ j, cc j) := by
  classical
  have e1 : ∑ j, ∑ k, a * (bb j * bb k) = a * (∑ j, bb j) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  have e2 : ∑ j, ∑ k, (if j = k then a * cc j else 0) = a * ∑ j, cc j := by
    simp [Finset.sum_ite_eq, Finset.mul_sum]
  simp only [Finset.sum_add_distrib]
  rw [e1, e2]; ring
theorem G4_abs_hess_sum (ε : ℝ) (hε : 0 < ε) (u x : Fin d → ℝ) :
    ∑ j, ∑ k, |hessF ε u x j k| ≤ Q2 (zv ε u x) / ε ^ 2 := by
  classical
  have hP : 0 ≤ orthF ε u x := orthF_nonneg ε u x
  have hε2 : 0 < ε ^ 2 := by positivity
  calc ∑ j, ∑ k, |hessF ε u x j k|
      ≤ ∑ j, ∑ k, (orthF ε u x / ε ^ 2 * (|L1 (zv ε u x j)| * |L1 (zv ε u x k)|) +
          (if j = k then orthF ε u x / ε ^ 2 * |L2 (zv ε u x j)| else 0)) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        simp only [hessF]
        rw [abs_div, abs_mul, abs_of_nonneg hP, abs_of_pos hε2, mul_div_right_comm]
        have hq : 0 ≤ orthF ε u x / ε ^ 2 := by positivity
        split_ifs with hjk
        · subst hjk
          have := abs_add_le (L1 (zv ε u x j) * L1 (zv ε u x j)) (L2 (zv ε u x j))
          rw [abs_mul] at this
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left this hq
        · rw [add_zero, add_zero, abs_mul]
    _ = Q2 (zv ε u x) / ε ^ 2 := by
        rw [G4_sum_sq_aux]
        simp only [Q2, aSum, orthF]; ring
theorem hess_sum_le (ε : ℝ) (hε : 0 < ε) (u x : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (m : ℝ) (hm : ∀ j k, |M j k| ≤ m) :
    |∑ j, ∑ k, M j k * hessF ε u x j k| ≤ m * Q2 (zv ε u x) / ε ^ 2 := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp [Q2, aSum, prodPhi]
  have hm0 : 0 ≤ m := le_trans (abs_nonneg _) (hm ⟨0, hd⟩ ⟨0, hd⟩)
  calc |∑ j, ∑ k, M j k * hessF ε u x j k|
      ≤ ∑ j, ∑ k, |M j k * hessF ε u x j k| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ j, ∑ k, m * |hessF ε u x j k| := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hm j k) (abs_nonneg _)
    _ = m * ∑ j, ∑ k, |hessF ε u x j k| := by simp only [Finset.mul_sum]
    _ ≤ m * (Q2 (zv ε u x) / ε ^ 2) := mul_le_mul_of_nonneg_left (G4_abs_hess_sum ε hε u x) hm0
    _ = m * Q2 (zv ε u x) / ε ^ 2 := by ring
theorem G4_continuous_L1 : Continuous L1 := by
  have := continuous_L 1 ⟨le_refl _, by norm_num⟩; simpa using this
theorem G4_continuous_L2 : Continuous L2 := by
  have := continuous_L 2 ⟨by norm_num, by norm_num⟩; simpa using this
theorem G4_continuous_zv (ε : ℝ) (u : Fin d → ℝ) (j : Fin d) :
    Continuous (fun x : Fin d → ℝ => zv ε u x j) := by
  unfold zv; fun_prop
theorem continuous_orthF (ε : ℝ) (hε : 0 < ε) (u : Fin d → ℝ) : Continuous (orthF ε u) := by
  have := continuous_finsetProd Finset.univ fun j _ => continuous_Phi.comp (G4_continuous_zv ε u j)
  unfold orthF prodPhi; simpa using this
theorem continuous_gradF (ε : ℝ) (hε : 0 < ε) (u : Fin d → ℝ) (j : Fin d) :
    Continuous (fun x => gradF ε u x j) :=
  (((continuous_orthF ε hε u).mul (G4_continuous_L1.comp (G4_continuous_zv ε u j))).neg).div_const ε
theorem continuous_hessF (ε : ℝ) (hε : 0 < ε) (u : Fin d → ℝ) (j k : Fin d) :
    Continuous (fun x => hessF ε u x j k) := by
  unfold hessF
  refine ((continuous_orthF ε hε u).mul ?_).div_const _
  refine ((G4_continuous_L1.comp (G4_continuous_zv ε u j)).mul
    (G4_continuous_L1.comp (G4_continuous_zv ε u k))).add ?_
  split_ifs
  · exact G4_continuous_L2.comp (G4_continuous_zv ε u j)
  · exact continuous_const
theorem abs_gradF_le (ε : ℝ) (hε : 0 < ε) (u x : Fin d → ℝ) (j : Fin d) :
    |gradF ε u x j| ≤ 1 / ε := by
  classical
  simp only [gradF]
  rw [abs_div, abs_neg, abs_of_pos hε, G4_orthF_L1]
  refine div_le_div_of_nonneg_right ?_ hε.le
  rw [abs_of_nonneg (mul_nonneg (phi_pos _).le (G4_prod_erase_nonneg _ j))]
  have h1 := phi_le (zv ε u x j)
  have h2 := G4_prod_erase_le_one (zv ε u x) j
  have h3 := G4_prod_erase_nonneg (zv ε u x) j
  nlinarith [phi_pos (zv ε u x j)]
theorem G4_nonneg_of_deriv {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (h0 : f 0 = 0)
    (hpos : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ f' t) : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ f t := by
  have hmono : MonotoneOn f (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht; rw [(hf t).deriv]; exact hpos t (Set.Ioo_subset_Icc_self ht))
  intro t ht; rw [← h0]; exact hmono ⟨le_refl 0, zero_le_one⟩ ht ht.1
theorem G4_trap {g g1 g2 g3 : ℝ → ℝ} (M : ℝ) (h1 : ∀ t, HasDerivAt g (g1 t) t)
    (h2 : ∀ t, HasDerivAt g1 (g2 t) t) (h3 : ∀ t, HasDerivAt g2 (g3 t) t)
    (hM : ∀ t ∈ Set.Icc (0:ℝ) 1, |g3 t| ≤ M) :
    |g 1 - g 0 - (g1 0 + g1 1) / 2| ≤ M / 12 := by
  have hE : ∀ t, HasDerivAt (fun t => g t - g 0 - t / 2 * (g1 0 + g1 t))
      (g1 t - (g1 0 + g1 t) / 2 - t / 2 * g2 t) t := fun t =>
    (((h1 t).sub_const (g 0)).sub (((hasDerivAt_id t).div_const 2).mul
      ((h2 t).const_add (g1 0)))).congr_deriv (by simp; ring)
  have hE1 : ∀ t, HasDerivAt (fun t => g1 t - (g1 0 + g1 t) / 2 - t / 2 * g2 t)
      (-(t / 2 * g3 t)) t := fun t =>
    (((h2 t).sub (((h2 t).const_add (g1 0)).div_const 2)).sub
      (((hasDerivAt_id t).div_const 2).mul (h3 t))).congr_deriv (by simp; ring)
  have hA : ∀ t ∈ Set.Icc (0:ℝ) 1,
      0 ≤ M * t ^ 2 / 4 - (g1 t - (g1 0 + g1 t) / 2 - t / 2 * g2 t) := by
    refine G4_nonneg_of_deriv (f' := fun t => M * t / 2 + t / 2 * g3 t) (fun t => ?_) (by simp) ?_
    · exact (((hasDerivAt_pow 2 t).const_mul M).div_const 4).sub (hE1 t) |>.congr_deriv
        (by simp; ring)
    · intro t ht
      have := (abs_le.mp (hM t ht)).1
      nlinarith [ht.1]
  have hB : ∀ t ∈ Set.Icc (0:ℝ) 1,
      0 ≤ M * t ^ 2 / 4 + (g1 t - (g1 0 + g1 t) / 2 - t / 2 * g2 t) := by
    refine G4_nonneg_of_deriv (f' := fun t => M * t / 2 - t / 2 * g3 t) (fun t => ?_) (by simp) ?_
    · exact (((hasDerivAt_pow 2 t).const_mul M).div_const 4).add (hE1 t) |>.congr_deriv
        (by simp; ring)
    · intro t ht
      have := (abs_le.mp (hM t ht)).2
      nlinarith [ht.1]
  have hC : 0 ≤ M * 1 ^ 3 / 12 - (g 1 - g 0 - 1 / 2 * (g1 0 + g1 1)) := by
    refine G4_nonneg_of_deriv (f := fun t => M * t ^ 3 / 12 - (g t - g 0 - t / 2 * (g1 0 + g1 t)))
      (f' := fun t => M * t ^ 2 / 4 - (g1 t - (g1 0 + g1 t) / 2 - t / 2 * g2 t)) (fun t => ?_)
      (by simp) hA 1 ⟨zero_le_one, le_refl 1⟩
    exact (((hasDerivAt_pow 3 t).const_mul M).div_const 12).sub (hE t) |>.congr_deriv
        (by simp; ring)
  have hD : 0 ≤ M * 1 ^ 3 / 12 + (g 1 - g 0 - 1 / 2 * (g1 0 + g1 1)) := by
    refine G4_nonneg_of_deriv (f := fun t => M * t ^ 3 / 12 + (g t - g 0 - t / 2 * (g1 0 + g1 t)))
      (f' := fun t => M * t ^ 2 / 4 + (g1 t - (g1 0 + g1 t) / 2 - t / 2 * g2 t)) (fun t => ?_)
      (by simp) hB 1 ⟨zero_le_one, le_refl 1⟩
    exact (((hasDerivAt_pow 3 t).const_mul M).div_const 12).add (hE t) |>.congr_deriv
        (by simp; ring)
  rw [abs_le]; constructor <;> nlinarith
noncomputable def G4_pk (L : ℝ → ℝ) (k : ℕ) (ε : ℝ) (u x c : Fin d → ℝ) (t : ℝ) : ℝ :=
  ∑ j, (-(c j) / ε) ^ k * L (zv ε u (x + t • c) j)
theorem G4_pk_deriv (L L' : ℝ → ℝ) (hL : ∀ y, HasDerivAt L (L' y) y) (k : ℕ) (ε : ℝ)
    (u x c : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (G4_pk L k ε u x c) (G4_pk L' (k + 1) ε u x c t) t := by
  unfold G4_pk
  refine (HasDerivAt.fun_sum fun j _ =>
    ((hL _).comp t (G4_zv_line_deriv ε u x c j t)).const_mul ((-(c j) / ε) ^ k)).congr_deriv ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
theorem G4_I1 (ε : ℝ) (u y c : Fin d → ℝ) :
    ∑ j, c j * gradF ε u y j = orthF ε u y * ∑ j, (-(c j) / ε) ^ 1 * L1 (zv ε u y j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [gradF]; ring
theorem G4_I2 (ε : ℝ) (u y c : Fin d → ℝ) :
    ∑ j, ∑ k, c j * c k * hessF ε u y j k = orthF ε u y *
      (∑ j, (-(c j) / ε) ^ 2 * L2 (zv ε u y j) + (∑ j, (-(c j) / ε) ^ 1 * L1 (zv ε u y j)) ^ 2) := by
  have := G4_sum_sq_aux (orthF ε u y) (fun j => (-(c j) / ε) * L1 (zv ε u y j))
    (fun j => (-(c j) / ε) ^ 2 * L2 (zv ε u y j))
  simp only [pow_one]
  rw [add_comm (∑ j, (-(c j) / ε) ^ 2 * L2 (zv ε u y j)), ← this]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [hessF]
  split_ifs with h
  · subst h; ring
  · ring
theorem G4_poly_bound (p1 p2 p3 p4 A1 A2 A3 A4 : ℝ) (h1 : |p1| ≤ A1) (h2 : |p2| ≤ A2)
    (h3 : |p3| ≤ A3) (h4 : |p4| ≤ A4) :
    |p4 + 4 * p3 * p1 + 3 * p2 ^ 2 + 6 * p2 * p1 ^ 2 + p1 ^ 4| ≤
      A4 + 4 * A3 * A1 + 3 * A2 ^ 2 + 6 * A2 * A1 ^ 2 + A1 ^ 4 := by
  have a1 : 0 ≤ |p1| := abs_nonneg _
  have a2 : 0 ≤ |p2| := abs_nonneg _
  have a3 : 0 ≤ |p3| := abs_nonneg _
  have e1 : |4 * p3 * p1| ≤ 4 * A3 * A1 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have := mul_le_mul h3 h1 a1 (a3.trans h3); linarith
  have e2 : |3 * p2 ^ 2| ≤ 3 * A2 ^ 2 := by
    rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    have := pow_le_pow_left₀ a2 h2 2; linarith
  have e3 : |6 * p2 * p1 ^ 2| ≤ 6 * A2 * A1 ^ 2 := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 6)]
    have := mul_le_mul h2 (pow_le_pow_left₀ a1 h1 2) (by positivity) (a2.trans h2); linarith
  have e4 : |p1 ^ 4| ≤ A1 ^ 4 := by
    rw [abs_pow]; exact pow_le_pow_left₀ a1 h1 4
  calc _ ≤ |p4| + |4 * p3 * p1| + |3 * p2 ^ 2| + |6 * p2 * p1 ^ 2| + |p1 ^ 4| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ _ := by gcongr
theorem G4_pk_bound (L : ℝ → ℝ) (k : ℕ) (ε : ℝ) (hε : 0 < ε) (u x c y0 : Fin d → ℝ) (η : ℝ)
    (ℓ : Fin d → ℝ) (t : ℝ)
    (hL : ∀ j, |L (zv ε u (x + t • c) j)| ≤ ℓ j) :
    |G4_pk L k ε u x c t| ≤ ∑ j, |c j / ε| ^ k * ℓ j := by
  unfold G4_pk
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_pow, neg_div, abs_neg]
  exact mul_le_mul_of_nonneg_left (hL j) (by positivity)
theorem G4_window (ε : ℝ) (hε : 0 < ε) (u x c y0 : Fin d → ℝ) (η : ℝ) (t : ℝ)
    (hy : ∀ j, |x j + t * c j - y0 j| ≤ η * ε) (j : Fin d) :
    zv ε u (x + t • c) j = zv ε u y0 j + (zv ε u (x + t • c) j - zv ε u y0 j) ∧
      |zv ε u (x + t • c) j - zv ε u y0 j| ≤ η := by
  refine ⟨by ring, ?_⟩
  rw [G4_zv_line]
  simp only [zv]
  rw [show (u j - x j - t * c j) / ε - (u j - y0 j) / ε = -(x j + t * c j - y0 j) / ε by ring,
    abs_div, abs_neg, abs_of_pos hε, div_le_iff₀ hε]
  exact hy j
theorem trapezoid_bound (ε : ℝ) (hε : 0 < ε) (u x c y0 : Fin d → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j, |x j + t * c j - y0 j| ≤ η * ε) :
    |∑ j, c j * (gradF ε u (x + c) j - gradF ε u x j)
        - (1 / 2) * ∑ j, ∑ k, c j * c k * (hessF ε u x j k + hessF ε u (x + c) j k)| ≤
      (1 / 12) * prodPhi (fun j => zv ε u y0 j + η) *
        poly4 (fun j => c j / ε) (fun j => Lmaj 1 η (zv ε u y0 j)) (fun j => Lmaj 2 η (zv ε u y0 j))
          (fun j => Lmaj 3 η (zv ε u y0 j)) (fun j => Lmaj 4 η (zv ε u y0 j)) := by
  set P : ℝ → ℝ := fun t => orthF ε u (x + t • c) with hPdef
  set p1 := G4_pk L1 1 ε u x c
  set p2 := G4_pk L2 2 ε u x c
  set p3 := G4_pk L3 3 ε u x c
  set p4 := G4_pk L4 4 ε u x c
  have hP : ∀ t, HasDerivAt P (P t * p1 t) t := fun t =>
    (orthF_line_deriv ε hε u x c t).congr_deriv (G4_I1 ε u _ c)
  have hp1 : ∀ t, HasDerivAt p1 (p2 t) t := fun t => G4_pk_deriv L1 L2 hasDerivAt_L1 1 ε u x c t
  have hp2 : ∀ t, HasDerivAt p2 (p3 t) t := fun t => G4_pk_deriv L2 L3 hasDerivAt_L2 2 ε u x c t
  have hp3 : ∀ t, HasDerivAt p3 (p4 t) t := fun t => G4_pk_deriv L3 L4 hasDerivAt_L3 3 ε u x c t
  have hg : ∀ t, HasDerivAt (fun t => P t * p1 t) (P t * (p2 t + p1 t ^ 2)) t := fun t =>
    ((hP t).mul (hp1 t)).congr_deriv (by ring)
  have hg1 : ∀ t, HasDerivAt (fun t => P t * (p2 t + p1 t ^ 2))
      (P t * (p3 t + 3 * p1 t * p2 t + p1 t ^ 3)) t := fun t =>
    ((hP t).mul ((hp2 t).add ((hp1 t).pow 2))).congr_deriv (by simp; ring)
  have hg2 : ∀ t, HasDerivAt (fun t => P t * (p3 t + 3 * p1 t * p2 t + p1 t ^ 3))
      (P t * (p4 t + 4 * p3 t * p1 t + 3 * p2 t ^ 2 + 6 * p2 t * p1 t ^ 2 + p1 t ^ 4)) t := fun t =>
    ((hP t).mul (((hp3 t).add (((hp1 t).const_mul 3).mul (hp2 t))).add ((hp1 t).pow 3))).congr_deriv
      (by simp; ring)
  set Pm := prodPhi (fun j => zv ε u y0 j + η)
  set ℓ1 : Fin d → ℝ := fun j => Lmaj 1 η (zv ε u y0 j)
  set ℓ2 : Fin d → ℝ := fun j => Lmaj 2 η (zv ε u y0 j)
  set ℓ3 : Fin d → ℝ := fun j => Lmaj 3 η (zv ε u y0 j)
  set ℓ4 : Fin d → ℝ := fun j => Lmaj 4 η (zv ε u y0 j)
  have hb : ∀ t ∈ Set.Icc (0:ℝ) 1,
      |P t * (p4 t + 4 * p3 t * p1 t + 3 * p2 t ^ 2 + 6 * p2 t * p1 t ^ 2 + p1 t ^ 4)| ≤
        Pm * poly4 (fun j => c j / ε) ℓ1 ℓ2 ℓ3 ℓ4 := by
    intro t ht
    have hw := G4_window ε hε u x c y0 η t (hy t ht)
    have b1 : |p1 t| ≤ ∑ j, |c j / ε| ^ 1 * ℓ1 j := G4_pk_bound L1 1 ε hε u x c y0 η ℓ1 t
      fun j => by rw [(hw j).1]; exact L1_le_Lmaj η _ _ hη (hw j).2
    have b2 : |p2 t| ≤ ∑ j, |c j / ε| ^ 2 * ℓ2 j := G4_pk_bound L2 2 ε hε u x c y0 η ℓ2 t
      fun j => by rw [(hw j).1]; exact L2_le_Lmaj η _ _ hη (hw j).2
    have b3 : |p3 t| ≤ ∑ j, |c j / ε| ^ 3 * ℓ3 j := G4_pk_bound L3 3 ε hε u x c y0 η ℓ3 t
      fun j => by rw [(hw j).1]; exact L3_le_Lmaj η _ _ hη (hw j).2
    have b4 : |p4 t| ≤ ∑ j, |c j / ε| ^ 4 * ℓ4 j := G4_pk_bound L4 4 ε hε u x c y0 η ℓ4 t
      fun j => by rw [(hw j).1]; exact L4_le_Lmaj η _ _ hη (hw j).2
    have hPn : 0 ≤ P t := orthF_nonneg ε u _
    have hPm : P t ≤ Pm := by
      simp only [hPdef, orthF, prodPhi, Pm]
      refine Finset.prod_le_prod (fun _ _ => (Phi_pos _).le) (fun j _ => Phi_mono ?_)
      have := (hw j).2
      rw [abs_le] at this; linarith [this.2]
    have hpoly := G4_poly_bound _ _ _ _ _ _ _ _ b1 b2 b3 b4
    have hpe : (∑ j, |c j / ε| ^ 4 * ℓ4 j) + 4 * (∑ j, |c j / ε| ^ 3 * ℓ3 j) * (∑ j, |c j / ε| ^ 1 * ℓ1 j)
        + 3 * (∑ j, |c j / ε| ^ 2 * ℓ2 j) ^ 2 + 6 * (∑ j, |c j / ε| ^ 2 * ℓ2 j) *
          (∑ j, |c j / ε| ^ 1 * ℓ1 j) ^ 2 + (∑ j, |c j / ε| ^ 1 * ℓ1 j) ^ 4
        = poly4 (fun j => c j / ε) ℓ1 ℓ2 ℓ3 ℓ4 := by
      have q4 : ∑ j, |c j / ε| ^ 4 * ℓ4 j = ∑ j, (c j / ε) ^ 4 * ℓ4 j :=
        Finset.sum_congr rfl fun j _ => by rw [Even.pow_abs (by decide)]
      have q2 : ∑ j, |c j / ε| ^ 2 * ℓ2 j = ∑ j, (c j / ε) ^ 2 * ℓ2 j :=
        Finset.sum_congr rfl fun j _ => by rw [sq_abs]
      simp only [poly4, pow_one]
      rw [q4, q2]
    rw [hpe] at hpoly
    rw [abs_mul, abs_of_nonneg hPn]
    have hq : 0 ≤ poly4 (fun j => c j / ε) ℓ1 ℓ2 ℓ3 ℓ4 := (abs_nonneg _).trans hpoly
    calc P t * |_| ≤ P t * poly4 (fun j => c j / ε) ℓ1 ℓ2 ℓ3 ℓ4 :=
          mul_le_mul_of_nonneg_left hpoly hPn
      _ ≤ Pm * poly4 (fun j => c j / ε) ℓ1 ℓ2 ℓ3 ℓ4 := mul_le_mul_of_nonneg_right hPm hq
  have key := G4_trap _ hg hg1 hg2 hb
  have e0 : x + (0:ℝ) • c = x := by simp
  have e1 : x + (1:ℝ) • c = x + c := by simp
  have g1eq : ∀ y : Fin d → ℝ, ∑ j, ∑ k, c j * c k * hessF ε u y j k =
      orthF ε u y * (∑ j, (-(c j) / ε) ^ 2 * L2 (zv ε u y j)
        + (∑ j, (-(c j) / ε) ^ 1 * L1 (zv ε u y j)) ^ 2) := fun y => G4_I2 ε u y c
  have LHS : ∑ j, c j * (gradF ε u (x + c) j - gradF ε u x j)
        - (1 / 2) * ∑ j, ∑ k, c j * c k * (hessF ε u x j k + hessF ε u (x + c) j k)
      = P 1 * p1 1 - P 0 * p1 0 - (P 0 * (p2 0 + p1 0 ^ 2) + P 1 * (p2 1 + p1 1 ^ 2)) / 2 := by
    simp only [hPdef, p1, p2, G4_pk, e0, e1]
    rw [← G4_I1, ← G4_I1, ← g1eq, ← g1eq]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [LHS]
  calc _ ≤ Pm * poly4 (fun j => c j / ε) ℓ1 ℓ2 ℓ3 ℓ4 / 12 := key
    _ = _ := by ring
end OPI
end
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
namespace OPI
section G4BA
variable {α' : Type*} [MeasurableSpace α'] {ν : Measure α'}
def G4_BA (ν : Measure α') (f : α' → ℝ) : Prop :=
  AEStronglyMeasurable f ν ∧ ∃ C, ∀ᵐ q ∂ν, |f q| ≤ C
theorem G4_BA.integrable [IsFiniteMeasure ν] {f : α' → ℝ} (h : G4_BA ν f) : Integrable f ν := by
  obtain ⟨hm, C, hC⟩ := h
  exact Integrable.of_bound hm C (by simpa [Real.norm_eq_abs] using hC)
theorem G4_BA.add {f g : α' → ℝ} (hf : G4_BA ν f) (hg : G4_BA ν g) :
    G4_BA ν (fun q => f q + g q) := by
  obtain ⟨hf1, C, hC⟩ := hf; obtain ⟨hg1, D, hD⟩ := hg
  refine ⟨hf1.add hg1, C + D, ?_⟩
  filter_upwards [hC, hD] with q h1 h2
  exact (abs_add_le _ _).trans (add_le_add h1 h2)
theorem G4_BA.mul {f g : α' → ℝ} (hf : G4_BA ν f) (hg : G4_BA ν g) :
    G4_BA ν (fun q => f q * g q) := by
  obtain ⟨hf1, C, hC⟩ := hf; obtain ⟨hg1, D, hD⟩ := hg
  refine ⟨hf1.mul hg1, C * D, ?_⟩
  filter_upwards [hC, hD] with q h1 h2
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
theorem G4_BA.const (c : ℝ) : G4_BA ν (fun _ => c) :=
  ⟨aestronglyMeasurable_const, |c|, ae_of_all _ fun _ => le_rfl⟩
theorem G4_BA.const_mul {f : α' → ℝ} (hf : G4_BA ν f) (c : ℝ) : G4_BA ν (fun q => c * f q) :=
  (G4_BA.const c).mul hf
theorem G4_BA.neg {f : α' → ℝ} (hf : G4_BA ν f) : G4_BA ν (fun q => -f q) := by
  have := hf.const_mul (-1); simpa using this
theorem G4_BA.sub {f g : α' → ℝ} (hf : G4_BA ν f) (hg : G4_BA ν g) :
    G4_BA ν (fun q => f q - g q) := by
  have := hf.add hg.neg; simpa [sub_eq_add_neg] using this
theorem G4_BA.of_meas {f : α' → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ᵐ q ∂ν, |f q| ≤ C) :
    G4_BA ν f := ⟨hf.aestronglyMeasurable, C, h⟩
theorem G4_BA.sum {ι : Type*} (s : Finset ι) {f : ι → α' → ℝ} (h : ∀ i ∈ s, G4_BA ν (f i)) :
    G4_BA ν (fun q => ∑ i ∈ s, f i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G4_BA.const (ν := ν) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem G4_BA.pow {f : α' → ℝ} (hf : G4_BA ν f) (k : ℕ) : G4_BA ν (fun q => f q ^ k) := by
  induction k with
  | zero => simpa using G4_BA.const (ν := ν) 1
  | succ k ih => simpa [pow_succ] using ih.mul hf
end G4BA
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
theorem G4_abs_hessF_le (ε : ℝ) (hε : 0 < ε) (u x : Fin d → ℝ) (j k : Fin d) :
    |hessF ε u x j k| ≤ Q2 (zv ε u x) / ε ^ 2 := by
  classical
  have h := hess_sum_le ε hε u x (fun j' k' => if j' = j ∧ k' = k then 1 else 0) 1
    (fun j' k' => by split_ifs <;> simp)
  have e : ∑ j', ∑ k', (if j' = j ∧ k' = k then (1:ℝ) else 0) * hessF ε u x j' k' = hessF ε u x j k := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro b _ hb; refine Finset.sum_eq_zero fun k' _ => by simp [hb]
    · simp
  rw [e, one_mul] at h; exact h
noncomputable def G4_trapF (ε : ℝ) (u x c : Fin d → ℝ) : ℝ :=
  ∑ j, c j * (gradF ε u (x + c) j - gradF ε u x j)
    - (1 / 2) * ∑ j, ∑ k, c j * c k * (hessF ε u x j k + hessF ε u (x + c) j k)
theorem G4_fubini (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (κ : Measure Ω)
    [IsProbabilityMeasure κ] (F : ((Fin d → ℝ) × (Fin d → ℝ)) × Ω → ℝ) (g : (Fin d → ℝ) × Ω → ℝ)
    (hF : Integrable F ((μ.prod μ).prod κ)) (hg : Integrable g (μ.prod κ))
    (hin : ∀ y z, ∫ y', F ((y, y'), z) ∂μ = g (y, z)) :
    ∫ q, F q ∂((μ.prod μ).prod κ) = ∫ p, g p ∂(μ.prod κ) := by
  rw [integral_prod_symm F hF, integral_prod_symm g hg]
  refine integral_congr_ae ?_
  filter_upwards [hF.prod_left_ae] with z hz
  rw [integral_prod _ hz]
  simp only [hin]
theorem G4_ae_fst (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (κ : Measure Ω)
    [IsProbabilityMeasure κ] (B : ℝ) (hbdd : ∀ᵐ x ∂μ, ∀ j, |x j| ≤ B) :
    ∀ᵐ q ∂((μ.prod μ).prod κ), (∀ j, |q.1.1 j| ≤ B) ∧ (∀ j, |q.1.2 j| ≤ B) := by
  have h1 : MeasurePreserving (fun q : ((Fin d → ℝ) × (Fin d → ℝ)) × Ω => q.1.1)
      ((μ.prod μ).prod κ) μ := measurePreserving_fst.comp measurePreserving_fst
  have h2 : MeasurePreserving (fun q : ((Fin d → ℝ) × (Fin d → ℝ)) × Ω => q.1.2)
      ((μ.prod μ).prod κ) μ := measurePreserving_snd.comp measurePreserving_fst
  filter_upwards [h1.quasiMeasurePreserving.ae hbdd, h2.quasiMeasurePreserving.ae hbdd] with q a b
  exact ⟨a, b⟩
theorem G4_ae_fst' (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (κ : Measure Ω)
    [IsProbabilityMeasure κ] (B : ℝ) (hbdd : ∀ᵐ x ∂μ, ∀ j, |x j| ≤ B) :
    ∀ᵐ p ∂(μ.prod κ), ∀ j, |p.1 j| ≤ B :=
  (measurePreserving_fst (μ := μ) (ν := κ)).quasiMeasurePreserving.ae hbdd
section core
variable (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (B : ℝ)
  (hbdd : ∀ᵐ x ∂μ, ∀ j, |x j| ≤ B) (hmean : ∀ j, ∫ x, x j ∂μ = 0)
include hbdd
theorem G4_int_x (j : Fin d) : Integrable (fun x : Fin d → ℝ => x j) μ :=
  (G4_BA.of_meas (measurable_pi_apply j) B (hbdd.mono fun x hx => hx j)).integrable
theorem G4_BA_x (j : Fin d) : G4_BA μ (fun x : Fin d → ℝ => x j) :=
  G4_BA.of_meas (measurable_pi_apply j) B (hbdd.mono fun x hx => hx j)
include hmean in
theorem G4_int_lin (j : Fin d) (a : ℝ) : ∫ y, (y j - a) ∂μ = -a := by
  rw [integral_sub (G4_int_x μ B hbdd j) (integrable_const a), hmean]; simp
include hmean in
theorem G4_int_quad (j k : Fin d) (a b : ℝ) :
    ∫ y, (y j - a) * (y k - b) ∂μ = ∫ x, x j * x k ∂μ + a * b := by
  have hj := G4_int_x μ B hbdd j
  have hk := G4_int_x μ B hbdd k
  have hjk := ((G4_BA_x μ B hbdd j).mul (G4_BA_x μ B hbdd k)).integrable
  have e : (fun y : Fin d → ℝ => (y j - a) * (y k - b)) =
      fun y => y j * y k - b * y j - a * y k + a * b := by funext y; ring
  rw [e]
  rw [integral_add (f := fun y : Fin d → ℝ => y j * y k - b * y j - a * y k) (g := fun _ => a * b)
    ((hjk.sub (hj.const_mul b)).sub (hk.const_mul a)) (integrable_const _)]
  rw [integral_sub (f := fun y : Fin d → ℝ => y j * y k - b * y j) (g := fun y => a * y k)
    (hjk.sub (hj.const_mul b)) (hk.const_mul a)]
  rw [integral_sub (f := fun y : Fin d → ℝ => y j * y k) (g := fun y => b * y j) hjk
    (hj.const_mul b)]
  rw [integral_const_mul, integral_const_mul, hmean, hmean]
  simp
end core
theorem G4_core (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (B : ℝ)
    (hbdd : ∀ᵐ x ∂μ, ∀ j, |x j| ≤ B) (hmean : ∀ j, ∫ x, x j ∂μ = 0)
    (κ : Measure Ω) [IsProbabilityMeasure κ] (V : Ω → Fin d → ℝ) (hV : Measurable V)
    (α s ε : ℝ) (hε : 0 < ε) (u c0 : Fin d → ℝ) (Q2bd : ℝ) (hQ2 : ∀ z : Fin d → ℝ, Q2 z ≤ Q2bd) :
    ∫ p, s * ∑ j, p.1 j * α * gradF ε u (α • (s • p.1 + V p.2) + c0) j ∂(μ.prod κ)
      = (1 / 2) * ∫ q, G4_trapF ε u (α • (s • q.1.1 + V q.2) + c0) ((α * s) • (q.1.2 - q.1.1))
          ∂((μ.prod μ).prod κ)
        + (1 / 2) * (α ^ 2 * s ^ 2) * ∫ p, ∑ j, ∑ k, (∫ x, x j * x k ∂μ + p.1 j * p.1 k) *
          hessF ε u (α • (s • p.1 + V p.2) + c0) j k ∂(μ.prod κ) := by
  obtain ⟨xp, hxp⟩ : ∃ xp : (Fin d → ℝ) × Ω → Fin d → ℝ,
      xp = fun p => α • (s • p.1 + V p.2) + c0 := ⟨_, rfl⟩
  have hmxp : Measurable xp := by rw [hxp]; fun_prop
  have ex0 : ∀ q : ((Fin d → ℝ) × (Fin d → ℝ)) × Ω, α • (s • q.1.1 + V q.2) + c0 = xp (q.1.1, q.2) :=
    fun q => by rw [hxp]
  have ex1 : ∀ q : ((Fin d → ℝ) × (Fin d → ℝ)) × Ω, α • (s • q.1.2 + V q.2) + c0 = xp (q.1.2, q.2) :=
    fun q => by rw [hxp]
  have exp : ∀ p : (Fin d → ℝ) × Ω, α • (s • p.1 + V p.2) + c0 = xp p := fun p => by rw [hxp]
  have hx : ∀ q : ((Fin d → ℝ) × (Fin d → ℝ)) × Ω, xp (q.1.1, q.2) + (α * s) • (q.1.2 - q.1.1)
      = xp (q.1.2, q.2) := by
    intro q; rw [hxp]; ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]; ring
  simp only [ex0, exp]
  have hmx0 : Measurable fun q : ((Fin d → ℝ) × (Fin d → ℝ)) × Ω => xp (q.1.1, q.2) :=
    hmxp.comp (by fun_prop)
  have hmx1 : Measurable fun q : ((Fin d → ℝ) × (Fin d → ℝ)) × Ω => xp (q.1.2, q.2) :=
    hmxp.comp (by fun_prop)
  have hgb : ∀ x j, |gradF ε u x j| ≤ 1 / ε := fun x j => abs_gradF_le ε hε u x j
  have hhb : ∀ x j k, |hessF ε u x j k| ≤ Q2bd / ε ^ 2 := fun x j k =>
    (G4_abs_hessF_le ε hε u x j k).trans (div_le_div_of_nonneg_right (hQ2 _) (by positivity))
  have hae := G4_ae_fst μ κ B hbdd
  have hY : ∀ j, G4_BA ((μ.prod μ).prod κ) (fun q => q.1.1 j) := fun j =>
    G4_BA.of_meas (by fun_prop) B (hae.mono fun q hq => hq.1 j)
  have hY' : ∀ j, G4_BA ((μ.prod μ).prod κ) (fun q => q.1.2 j) := fun j =>
    G4_BA.of_meas (by fun_prop) B (hae.mono fun q hq => hq.2 j)
  have hYp : ∀ j, G4_BA (μ.prod κ) (fun p => p.1 j) := fun j =>
    G4_BA.of_meas (by fun_prop) B ((G4_ae_fst' μ κ B hbdd).mono fun p hp => hp j)
  have hg0 : ∀ j, G4_BA ((μ.prod μ).prod κ) (fun q => gradF ε u (xp (q.1.1, q.2)) j) := fun j =>
    G4_BA.of_meas ((continuous_gradF ε hε u j).measurable.comp hmx0) (1 / ε)
      (ae_of_all _ fun q => hgb _ j)
  have hg1 : ∀ j, G4_BA ((μ.prod μ).prod κ) (fun q => gradF ε u (xp (q.1.2, q.2)) j) := fun j =>
    G4_BA.of_meas ((continuous_gradF ε hε u j).measurable.comp hmx1) (1 / ε)
      (ae_of_all _ fun q => hgb _ j)
  have hgp : ∀ j, G4_BA (μ.prod κ) (fun p => gradF ε u (xp p) j) := fun j =>
    G4_BA.of_meas ((continuous_gradF ε hε u j).measurable.comp hmxp) (1 / ε)
      (ae_of_all _ fun q => hgb _ j)
  have hh0 : ∀ j k, G4_BA ((μ.prod μ).prod κ) (fun q => hessF ε u (xp (q.1.1, q.2)) j k) :=
    fun j k => G4_BA.of_meas ((continuous_hessF ε hε u j k).measurable.comp hmx0) _
      (ae_of_all _ fun q => hhb _ j k)
  have hh1 : ∀ j k, G4_BA ((μ.prod μ).prod κ) (fun q => hessF ε u (xp (q.1.2, q.2)) j k) :=
    fun j k => G4_BA.of_meas ((continuous_hessF ε hε u j k).measurable.comp hmx1) _
      (ae_of_all _ fun q => hhb _ j k)
  have hhp : ∀ j k, G4_BA (μ.prod κ) (fun p => hessF ε u (xp p) j k) := fun j k =>
    G4_BA.of_meas ((continuous_hessF ε hε u j k).measurable.comp hmxp) _
      (ae_of_all _ fun q => hhb _ j k)
  obtain ⟨G0, hG0⟩ : ∃ G0 : ((Fin d → ℝ) × (Fin d → ℝ)) × Ω → ℝ, G0 = fun q =>
      ∑ j, (α * s) * (q.1.2 j - q.1.1 j) * gradF ε u (xp (q.1.1, q.2)) j := ⟨_, rfl⟩
  obtain ⟨G1, hG1⟩ : ∃ G1 : ((Fin d → ℝ) × (Fin d → ℝ)) × Ω → ℝ, G1 = fun q =>
      ∑ j, (α * s) * (q.1.2 j - q.1.1 j) * gradF ε u (xp (q.1.2, q.2)) j := ⟨_, rfl⟩
  obtain ⟨H0, hH0⟩ : ∃ H0 : ((Fin d → ℝ) × (Fin d → ℝ)) × Ω → ℝ, H0 = fun q =>
      ∑ j, ∑ k, (α * s) * (q.1.2 j - q.1.1 j) * ((α * s) * (q.1.2 k - q.1.1 k)) *
        hessF ε u (xp (q.1.1, q.2)) j k := ⟨_, rfl⟩
  obtain ⟨H1, hH1⟩ : ∃ H1 : ((Fin d → ℝ) × (Fin d → ℝ)) × Ω → ℝ, H1 = fun q =>
      ∑ j, ∑ k, (α * s) * (q.1.2 j - q.1.1 j) * ((α * s) * (q.1.2 k - q.1.1 k)) *
        hessF ε u (xp (q.1.2, q.2)) j k := ⟨_, rfl⟩
  have iG0 : Integrable G0 ((μ.prod μ).prod κ) := by
    rw [hG0]; exact (G4_BA.sum _ fun j _ =>
      ((((hY' j).sub (hY j)).const_mul (α * s))).mul (hg0 j)).integrable
  have iG1 : Integrable G1 ((μ.prod μ).prod κ) := by
    rw [hG1]; exact (G4_BA.sum _ fun j _ =>
      ((((hY' j).sub (hY j)).const_mul (α * s))).mul (hg1 j)).integrable
  have iH0 : Integrable H0 ((μ.prod μ).prod κ) := by
    rw [hH0]; exact (G4_BA.sum _ fun j _ => G4_BA.sum _ fun k _ =>
      (((((hY' j).sub (hY j)).const_mul (α * s))).mul
        ((((hY' k).sub (hY k)).const_mul (α * s)))).mul (hh0 j k)).integrable
  have iH1 : Integrable H1 ((μ.prod μ).prod κ) := by
    rw [hH1]; exact (G4_BA.sum _ fun j _ => G4_BA.sum _ fun k _ =>
      (((((hY' j).sub (hY j)).const_mul (α * s))).mul
        ((((hY' k).sub (hY k)).const_mul (α * s)))).mul (hh1 j k)).integrable
  have htrap : ∀ q, G4_trapF ε u (xp (q.1.1, q.2)) ((α * s) • (q.1.2 - q.1.1)) =
      G1 q - G0 q - (1 / 2) * (H0 q + H1 q) := by
    intro q
    rw [G4_trapF, hx q, hG0, hG1, hH0, hH1]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  let σ : (((Fin d → ℝ) × (Fin d → ℝ)) × Ω) ≃ᵐ (((Fin d → ℝ) × (Fin d → ℝ)) × Ω) :=
    MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl Ω)
  have hσ : MeasurePreserving σ ((μ.prod μ).prod κ) ((μ.prod μ).prod κ) :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).prod (MeasurePreserving.id κ)
  have hσq : ∀ q, σ q = ((q.1.2, q.1.1), q.2) := fun q => rfl
  have sG : ∫ q, G1 q ∂((μ.prod μ).prod κ) = -∫ q, G0 q ∂((μ.prod μ).prod κ) := by
    rw [← hσ.integral_comp' G0, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [hσq, hG0, hG1, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have sH : ∫ q, H1 q ∂((μ.prod μ).prod κ) = ∫ q, H0 q ∂((μ.prod μ).prod κ) := by
    rw [← hσ.integral_comp' H0]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [hσq, hH0, hH1]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have fG0 : ∫ q, G0 q ∂((μ.prod μ).prod κ) =
      ∫ p, -(s * ∑ j, p.1 j * α * gradF ε u (xp p) j) ∂(μ.prod κ) := by
    refine G4_fubini μ κ G0 (fun p => -(s * ∑ j, p.1 j * α * gradF ε u (xp p) j)) iG0
      ((G4_BA.sum _ fun j _ => ((hYp j).mul (G4_BA.const α)).mul (hgp j)).const_mul s).neg.integrable ?_
    intro y z
    rw [hG0]
    simp only
    rw [integral_finsetSum _ (fun j _ => (show Integrable (fun y' : Fin d → ℝ =>
      α * s * (y' j - y j) * gradF ε u (xp (y, z)) j) μ from
      ((((G4_BA_x μ B hbdd j).sub (G4_BA.const _)).const_mul (α * s)).mul (G4_BA.const _)).integrable))]
    have : ∀ j, ∫ y', α * s * (y' j - y j) * gradF ε u (xp (y, z)) j ∂μ
        = α * s * (-(y j)) * gradF ε u (xp (y, z)) j := fun j => by
      rw [integral_mul_const, integral_const_mul, G4_int_lin μ B hbdd hmean]
    simp only [this, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have fH0 : ∫ q, H0 q ∂((μ.prod μ).prod κ) = (α ^ 2 * s ^ 2) * ∫ p, ∑ j, ∑ k,
      (∫ x, x j * x k ∂μ + p.1 j * p.1 k) * hessF ε u (xp p) j k ∂(μ.prod κ) := by
    rw [← integral_const_mul]
    refine G4_fubini μ κ H0 (fun p => (α ^ 2 * s ^ 2) * ∑ j, ∑ k,
      (∫ x, x j * x k ∂μ + p.1 j * p.1 k) * hessF ε u (xp p) j k) iH0
      ((G4_BA.sum _ fun j _ => G4_BA.sum _ fun k _ =>
        ((G4_BA.const _).add ((hYp j).mul (hYp k))).mul (hhp j k)).const_mul _).integrable ?_
    intro y z
    rw [hH0]
    simp only
    have hq : ∀ j k, Integrable (fun y' : Fin d → ℝ => (y' j - y j) * (y' k - y k)) μ :=
      fun j k => ((((G4_BA_x μ B hbdd j).sub (G4_BA.const _)).mul ((G4_BA_x μ B hbdd k).sub
        (G4_BA.const _)))).integrable
    have e : ∀ j k, (fun y' : Fin d → ℝ => α * s * (y' j - y j) * (α * s * (y' k - y k)) *
        hessF ε u (xp (y, z)) j k) = fun y' => ((α * s) ^ 2 *
          hessF ε u (xp (y, z)) j k) * ((y' j - y j) * (y' k - y k)) := by
      intro j k; funext y'; ring
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => by
      rw [e]; exact (hq j k).const_mul _)]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ (fun k _ => by rw [e]; exact (hq j k).const_mul _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [e, integral_const_mul, G4_int_quad μ B hbdd hmean]
    ring
  have hT : ∫ q, G4_trapF ε u (xp (q.1.1, q.2)) ((α * s) • (q.1.2 - q.1.1)) ∂((μ.prod μ).prod κ) =
      ∫ q, G1 q ∂((μ.prod μ).prod κ) - ∫ q, G0 q ∂((μ.prod μ).prod κ) -
        (1 / 2) * (∫ q, H0 q ∂((μ.prod μ).prod κ) + ∫ q, H1 q ∂((μ.prod μ).prod κ)) := by
    simp only [htrap]
    rw [integral_sub (f := fun q => G1 q - G0 q) (g := fun q => 1 / 2 * (H0 q + H1 q))
      (iG1.sub iG0) ((iH0.add iH1).const_mul _), integral_sub iG1 iG0,
      integral_const_mul, integral_add iH0 iH1]
  have hneg : ∫ p, -(s * ∑ j, p.1 j * α * gradF ε u (xp p) j) ∂(μ.prod κ) =
      -∫ p, s * ∑ j, p.1 j * α * gradF ε u (xp p) j ∂(μ.prod κ) := integral_neg _
  rw [hT, sG, sH, fG0, fH0, hneg]
  ring
theorem G4_young_sum (x p q : Fin d → ℝ) (i j e : ℕ) (a b : ℝ) (hp : ∀ k, 0 ≤ p k)
    (hq : ∀ k, 0 ≤ q k) (hx : ∀ k, 0 ≤ x k)
    (hxy : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s ^ i * t ^ j ≤ a * s ^ e + b * t ^ e) :
    (∑ k, x k ^ i * p k) * (∑ l, x l ^ j * q l) ≤
      ∑ k, x k ^ e * (a * p k * (∑ l, q l) + b * q k * (∑ l, p l)) := by
  rw [Finset.sum_mul_sum]
  calc ∑ k, ∑ l, x k ^ i * p k * (x l ^ j * q l)
      ≤ ∑ k, ∑ l, (a * x k ^ e + b * x l ^ e) * (p k * q l) := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
        have := hxy (x k) (x l) (hx k) (hx l)
        have hpq : 0 ≤ p k * q l := mul_nonneg (hp k) (hq l)
        calc x k ^ i * p k * (x l ^ j * q l) = (x k ^ i * x l ^ j) * (p k * q l) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right this hpq
    _ = ∑ k, ∑ l, a * x k ^ e * p k * q l + ∑ k, ∑ l, b * x l ^ e * q l * p k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    _ = _ := by
        rw [Finset.sum_comm (f := fun k l => b * x l ^ e * q l * p k), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
noncomputable def G4_w (ℓ1 ℓ2 ℓ3 ℓ4 : Fin d → ℝ) (a : Fin d) : ℝ :=
  ℓ4 a + 3 * ℓ3 a * (∑ j, ℓ1 j) + ℓ1 a * (∑ j, ℓ3 j) + 3 * ℓ2 a * (∑ j, ℓ2 j)
    + 3 * ℓ2 a * (∑ j, ℓ1 j) ^ 2 + 3 * ℓ1 a * (∑ j, ℓ1 j) * (∑ j, ℓ2 j)
    + ℓ1 a * (∑ j, ℓ1 j) ^ 3
theorem G4_w_sum (ℓ1 ℓ2 ℓ3 ℓ4 : Fin d → ℝ) :
    ∑ a, G4_w ℓ1 ℓ2 ℓ3 ℓ4 a = (∑ j, ℓ1 j) ^ 4 + 6 * (∑ j, ℓ1 j) ^ 2 * (∑ j, ℓ2 j)
      + 3 * (∑ j, ℓ2 j) ^ 2 + 4 * (∑ j, ℓ1 j) * (∑ j, ℓ3 j) + (∑ j, ℓ4 j) := by
  simp only [G4_w, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring
theorem G4_w_nonneg (ℓ1 ℓ2 ℓ3 ℓ4 : Fin d → ℝ) (h1 : ∀ k, 0 ≤ ℓ1 k) (h2 : ∀ k, 0 ≤ ℓ2 k)
    (h3 : ∀ k, 0 ≤ ℓ3 k) (h4 : ∀ k, 0 ≤ ℓ4 k) (a : Fin d) : 0 ≤ G4_w ℓ1 ℓ2 ℓ3 ℓ4 a := by
  have s1 : 0 ≤ ∑ j, ℓ1 j := Finset.sum_nonneg fun j _ => h1 j
  have s2 : 0 ≤ ∑ j, ℓ2 j := Finset.sum_nonneg fun j _ => h2 j
  have s3 : 0 ≤ ∑ j, ℓ3 j := Finset.sum_nonneg fun j _ => h3 j
  have := h1 a; have := h2 a; have := h3 a; have := h4 a
  unfold G4_w; positivity
theorem G4_poly4_le (c ℓ1 ℓ2 ℓ3 ℓ4 : Fin d → ℝ) (h1 : ∀ k, 0 ≤ ℓ1 k) (h2 : ∀ k, 0 ≤ ℓ2 k)
    (h3 : ∀ k, 0 ≤ ℓ3 k) (h4 : ∀ k, 0 ≤ ℓ4 k) :
    poly4 c ℓ1 ℓ2 ℓ3 ℓ4 ≤ ∑ a, c a ^ 4 * G4_w ℓ1 ℓ2 ℓ3 ℓ4 a := by
  set x : Fin d → ℝ := fun k => |c k|
  have hx : ∀ k, 0 ≤ x k := fun k => abs_nonneg _
  have S1 : 0 ≤ ∑ j, ℓ1 j := Finset.sum_nonneg fun j _ => h1 j
  have S2 : 0 ≤ ∑ j, ℓ2 j := Finset.sum_nonneg fun j _ => h2 j
  have c4 : ∀ k, c k ^ 4 = x k ^ 4 := fun k => by simp [x, Even.pow_abs (by decide : Even 4)]
  have c2 : ∀ k, c k ^ 2 = x k ^ 2 := fun k => by simp [x, sq_abs]
  have T2 := G4_young_sum x ℓ3 ℓ1 3 1 4 (3 / 4) (1 / 4) h3 h1 hx (fun s t hs ht => by
    have : 3 * s ^ 4 + t ^ 4 - 4 * (s ^ 3 * t) = (s - t) ^ 2 * (3 * s ^ 2 + 2 * s * t + t ^ 2) := by
      ring
    nlinarith [mul_nonneg (sq_nonneg (s - t)) (by positivity : 0 ≤ 3 * s ^ 2 + 2 * s * t + t ^ 2)])
  have CS : ∀ (y p : Fin d → ℝ), (∀ k, 0 ≤ p k) → (∀ k, 0 ≤ y k) →
      (∑ k, y k * p k) ^ 2 ≤ (∑ l, p l) * ∑ k, y k ^ 2 * p k := by
    intro y p hp hy
    have := G4_young_sum y p p 1 1 2 (1 / 2) (1 / 2) hp hp hy (fun s t _ _ => by
      nlinarith [sq_nonneg (s - t)])
    simp only [pow_one] at this
    rw [sq]
    calc _ ≤ _ := this
      _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
  have T4a := G4_young_sum x ℓ2 ℓ1 2 2 4 (1 / 2) (1 / 2) h2 h1 hx (fun s t _ _ => by
    nlinarith [sq_nonneg (s ^ 2 - t ^ 2)])
  have CS1 := CS x ℓ1 h1 hx
  have CS2 := CS (fun k => x k ^ 2) ℓ1 h1 (fun k => by positivity)
  have CS3 := CS (fun k => x k ^ 2) ℓ2 h2 (fun k => by positivity)
  have e2 : ∀ k, (x k ^ 2) ^ 2 = x k ^ 4 := fun k => by ring
  simp only [e2] at CS2 CS3
  have hA1 : 0 ≤ ∑ k, x k * ℓ1 k := Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (h1 k)
  have hA2 : 0 ≤ ∑ k, x k ^ 2 * ℓ2 k := Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (h2 k)
  have hB1 : 0 ≤ ∑ k, x k ^ 2 * ℓ1 k := Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (h1 k)
  have P : poly4 c ℓ1 ℓ2 ℓ3 ℓ4 = (∑ k, x k ^ 4 * ℓ4 k) + 4 * ((∑ k, x k ^ 3 * ℓ3 k) * (∑ l, x l ^ 1 * ℓ1 l))
      + 3 * (∑ k, x k ^ 2 * ℓ2 k) ^ 2 + 6 * (∑ k, x k ^ 2 * ℓ2 k) * (∑ k, x k * ℓ1 k) ^ 2
      + ((∑ k, x k * ℓ1 k) ^ 2) ^ 2 := by
    simp only [poly4, c4, c2, pow_one]; ring
  have R : ∑ a, c a ^ 4 * G4_w ℓ1 ℓ2 ℓ3 ℓ4 a =
      (∑ k, x k ^ 4 * ℓ4 k)
      + 4 * (∑ k, x k ^ 4 * (3 / 4 * ℓ3 k * (∑ l, ℓ1 l) + 1 / 4 * ℓ1 k * (∑ l, ℓ3 l)))
      + 3 * ((∑ l, ℓ2 l) * ∑ k, x k ^ 4 * ℓ2 k)
      + 6 * (∑ l, ℓ1 l) * (∑ k, x k ^ 4 * (1 / 2 * ℓ2 k * (∑ l, ℓ1 l) + 1 / 2 * ℓ1 k * (∑ l, ℓ2 l)))
      + (∑ l, ℓ1 l) ^ 2 * ((∑ l, ℓ1 l) * ∑ k, x k ^ 4 * ℓ1 k) := by
    simp only [c4, G4_w]
    generalize (∑ j, ℓ1 j) = S1
    generalize (∑ j, ℓ2 j) = S2
    generalize (∑ j, ℓ3 j) = S3
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [P, R]
  have i1 : (∑ k, x k ^ 2 * ℓ2 k) * (∑ k, x k * ℓ1 k) ^ 2 ≤
      (∑ l, ℓ1 l) * ((∑ k, x k ^ 2 * ℓ2 k) * (∑ k, x k ^ 2 * ℓ1 k)) := by
    calc _ ≤ (∑ k, x k ^ 2 * ℓ2 k) * ((∑ l, ℓ1 l) * ∑ k, x k ^ 2 * ℓ1 k) :=
          mul_le_mul_of_nonneg_left CS1 hA2
      _ = _ := by ring
  have i2 : (∑ l, ℓ1 l) * ((∑ k, x k ^ 2 * ℓ2 k) * (∑ k, x k ^ 2 * ℓ1 k)) ≤
      (∑ l, ℓ1 l) * (∑ k, x k ^ 4 * (1 / 2 * ℓ2 k * (∑ l, ℓ1 l) + 1 / 2 * ℓ1 k * (∑ l, ℓ2 l))) :=
    mul_le_mul_of_nonneg_left T4a S1
  have i3 : ((∑ k, x k * ℓ1 k) ^ 2) ^ 2 ≤ ((∑ l, ℓ1 l) * ∑ k, x k ^ 2 * ℓ1 k) ^ 2 :=
    pow_le_pow_left₀ (by positivity) CS1 2
  have i4 : ((∑ l, ℓ1 l) * ∑ k, x k ^ 2 * ℓ1 k) ^ 2 ≤
      (∑ l, ℓ1 l) ^ 2 * ((∑ l, ℓ1 l) * ∑ k, x k ^ 4 * ℓ1 k) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left CS2 (by positivity)
  nlinarith [T2, CS3, i1, i2, i3, i4]
theorem G4_Lmaj_nonneg (k : ℕ) (η x : ℝ) (hη : 0 ≤ η) : 0 ≤ Lmaj k η x := by
  unfold Lmaj
  split_ifs with h
  · have := phi_pos (x - η)
    have : 0 ≤ 1 + x + η := by linarith
    positivity
  · positivity
theorem G4_meas_Lmaj (k : ℕ) (η : ℝ) : Measurable (Lmaj k η) := by
  unfold Lmaj
  refine Measurable.ite measurableSet_Ici ?_ ?_
  · have : Measurable phi := measurable_gaussianPDFReal 0 1
    fun_prop
  · fun_prop
theorem G4_quart (a b : ℝ) : (b - a) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h : 8 * (a ^ 4 + b ^ 4) - (b - a) ^ 4 = (a + b) ^ 2 * (7 * a ^ 2 - 10 * a * b + 7 * b ^ 2) := by
    ring
  have : 0 ≤ 7 * a ^ 2 - 10 * a * b + 7 * b ^ 2 := by nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
  nlinarith [mul_nonneg (sq_nonneg (a + b)) this]
noncomputable def G4_W (ε η : ℝ) (u y0 : Fin d → ℝ) (a : Fin d) : ℝ :=
  prodPhi (fun j => zv ε u y0 j + η) *
    G4_w (fun j => Lmaj 1 η (zv ε u y0 j)) (fun j => Lmaj 2 η (zv ε u y0 j))
      (fun j => Lmaj 3 η (zv ε u y0 j)) (fun j => Lmaj 4 η (zv ε u y0 j)) a
theorem G4_W_sum (ε η : ℝ) (u y0 : Fin d → ℝ) : ∑ a, G4_W ε η u y0 a = Q4 η (zv ε u y0) := by
  simp only [G4_W, ← Finset.mul_sum, G4_w_sum, Q4, aMaj]
theorem G4_W_nonneg (ε η : ℝ) (hη : 0 ≤ η) (u y0 : Fin d → ℝ) (a : Fin d) : 0 ≤ G4_W ε η u y0 a :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => (Phi_pos _).le)
    (G4_w_nonneg _ _ _ _ (fun _ => G4_Lmaj_nonneg _ _ _ hη) (fun _ => G4_Lmaj_nonneg _ _ _ hη)
      (fun _ => G4_Lmaj_nonneg _ _ _ hη) (fun _ => G4_Lmaj_nonneg _ _ _ hη) a)
theorem G4_meas_W (ε η : ℝ) (u : Fin d → ℝ) (a : Fin d) : Measurable (fun y0 => G4_W ε η u y0 a) := by
  have hz : ∀ j, Continuous (fun y0 : Fin d → ℝ => zv ε u y0 j) := fun j => by unfold zv; fun_prop
  have hL : ∀ k j, Measurable (fun y0 : Fin d → ℝ => Lmaj k η (zv ε u y0 j)) := fun k j =>
    (G4_meas_Lmaj k η).comp (hz j).measurable
  have hP : Measurable (fun y0 : Fin d → ℝ => prodPhi (fun j => zv ε u y0 j + η)) := by
    unfold prodPhi
    exact Finset.measurable_prod _ fun j _ =>
      (continuous_Phi.comp ((hz j).add continuous_const)).measurable
  unfold G4_W G4_w
  fun_prop
theorem G4_trap_pt (ε : ℝ) (hε : 0 < ε) (η : ℝ) (hη0 : 0 ≤ η) (u c0 v y y' : Fin d → ℝ)
    (α s B : ℝ) (hα : 0 ≤ α) (hs : 0 ≤ s) (hη : α * s * B ≤ η * ε)
    (hy : ∀ j, |y j| ≤ B) (hy' : ∀ j, |y' j| ≤ B) :
    |G4_trapF ε u (α • (s • y + v) + c0) ((α * s) • (y' - y))| ≤
      (1 / 12) * (α * s / ε) ^ 4 * ∑ a, (y' a - y a) ^ 4 * G4_W ε η u (α • v + c0) a := by
  have hT := trapezoid_bound ε hε u (α • (s • y + v) + c0) ((α * s) • (y' - y)) (α • v + c0) η hη0
    (fun t ht j => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      have e : α * (s * y j + v j) + c0 j + t * (α * s * (y' j - y j)) - (α * v j + c0 j)
          = α * s * ((1 - t) * y j + t * y' j) := by ring
      rw [e, abs_mul, abs_of_nonneg (mul_nonneg hα hs)]
      have h1 : |(1 - t) * y j + t * y' j| ≤ B := by
        calc _ ≤ |(1 - t) * y j| + |t * y' j| := abs_add_le _ _
          _ = (1 - t) * |y j| + t * |y' j| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
          _ ≤ (1 - t) * B + t * B := by
              gcongr
              · linarith [ht.2]
              · exact hy j
              · exact ht.1
              · exact hy' j
          _ = B := by ring
      calc α * s * |(1 - t) * y j + t * y' j| ≤ α * s * B :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hα hs)
        _ ≤ η * ε := hη)
  refine hT.trans ?_
  have hp := G4_poly4_le (fun j => ((α * s) • (y' - y)) j / ε)
    (fun j => Lmaj 1 η (zv ε u (α • v + c0) j)) (fun j => Lmaj 2 η (zv ε u (α • v + c0) j))
    (fun j => Lmaj 3 η (zv ε u (α • v + c0) j)) (fun j => Lmaj 4 η (zv ε u (α • v + c0) j))
    (fun _ => G4_Lmaj_nonneg _ _ _ hη0) (fun _ => G4_Lmaj_nonneg _ _ _ hη0)
    (fun _ => G4_Lmaj_nonneg _ _ _ hη0) (fun _ => G4_Lmaj_nonneg _ _ _ hη0)
  have hPm : 0 ≤ prodPhi (fun j => zv ε u (α • v + c0) j + η) :=
    Finset.prod_nonneg fun _ _ => (Phi_pos _).le
  calc (1 / 12) * prodPhi (fun j => zv ε u (α • v + c0) j + η) * poly4 _ _ _ _ _
      ≤ (1 / 12) * prodPhi (fun j => zv ε u (α • v + c0) j + η) *
          ∑ a, (((α * s) • (y' - y)) a / ε) ^ 4 * G4_w (fun j => Lmaj 1 η (zv ε u (α • v + c0) j))
            (fun j => Lmaj 2 η (zv ε u (α • v + c0) j)) (fun j => Lmaj 3 η (zv ε u (α • v + c0) j))
            (fun j => Lmaj 4 η (zv ε u (α • v + c0) j)) a :=
        mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by
        simp only [G4_W, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        field_simp
theorem G4_trap_bound (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (B : ℝ)
    (hbdd : ∀ᵐ x ∂μ, ∀ j, |x j| ≤ B) (κ : Measure Ω) [IsProbabilityMeasure κ]
    (V : Ω → Fin d → ℝ) (hV : Measurable V) (α s ε : ℝ) (hα : 0 ≤ α) (hs : 0 ≤ s) (hε : 0 < ε)
    (η : ℝ) (hη0 : 0 ≤ η) (hη : α * s * B ≤ η * ε) (u c0 : Fin d → ℝ) (M4 : ℝ)
    (hM4 : ∀ j, ∫ x, (x j) ^ 4 ∂μ ≤ M4) (CQ : ℝ) (hCQ : ∀ z : Fin d → ℝ, Q4 η z ≤ CQ) :
    |∫ q, G4_trapF ε u (α • (s • q.1.1 + V q.2) + c0) ((α * s) • (q.1.2 - q.1.1))
        ∂((μ.prod μ).prod κ)| ≤
      (1 / 12) * (α * s / ε) ^ 4 * (16 * M4) * ∫ z, Q4 η (zv ε u (α • V z + c0)) ∂κ := by
  have hae := G4_ae_fst μ κ B hbdd
  have hY : ∀ j, G4_BA ((μ.prod μ).prod κ) (fun q => q.1.1 j) := fun j =>
    G4_BA.of_meas (by fun_prop) B (hae.mono fun q hq => hq.1 j)
  have hY' : ∀ j, G4_BA ((μ.prod μ).prod κ) (fun q => q.1.2 j) := fun j =>
    G4_BA.of_meas (by fun_prop) B (hae.mono fun q hq => hq.2 j)
  have hWb : ∀ y0 a, |G4_W ε η u y0 a| ≤ CQ := fun y0 a => by
    rw [abs_of_nonneg (G4_W_nonneg ε η hη0 u y0 a)]
    calc G4_W ε η u y0 a ≤ ∑ a', G4_W ε η u y0 a' :=
          Finset.single_le_sum (f := fun a' => G4_W ε η u y0 a')
            (fun a' _ => G4_W_nonneg ε η hη0 u y0 a') (Finset.mem_univ a)
      _ = Q4 η (zv ε u y0) := G4_W_sum ε η u y0
      _ ≤ CQ := hCQ _
  have hmy : Measurable (fun z : Ω => α • V z + c0) := by fun_prop
  have hWBA : ∀ a, G4_BA ((μ.prod μ).prod κ) (fun q => G4_W ε η u (α • V q.2 + c0) a) := fun a =>
    G4_BA.of_meas ((G4_meas_W ε η u a).comp (hmy.comp measurable_snd)) CQ
      (ae_of_all _ fun q => hWb _ a)
  have iR : Integrable (fun q : ((Fin d → ℝ) × (Fin d → ℝ)) × Ω => (1 / 12) * (α * s / ε) ^ 4 *
      ∑ a, (q.1.2 a - q.1.1 a) ^ 4 * G4_W ε η u (α • V q.2 + c0) a) ((μ.prod μ).prod κ) :=
    ((G4_BA.sum _ fun a _ => (((hY' a).sub (hY a)).pow 4).mul (hWBA a)).const_mul _).integrable
  have step1 := norm_integral_le_of_norm_le iR (by
    filter_upwards [hae] with q hq
    rw [Real.norm_eq_abs]
    exact G4_trap_pt ε hε η hη0 u c0 (V q.2) q.1.1 q.1.2 α s B hα hs hη hq.1 hq.2)
  rw [Real.norm_eq_abs] at step1
  refine step1.trans ?_
  have hae2 : ∀ᵐ yy ∂(μ.prod μ), (∀ j, |yy.1 j| ≤ B) ∧ (∀ j, |yy.2 j| ≤ B) := by
    filter_upwards [(measurePreserving_fst (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hbdd,
      (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hbdd] with yy a b
    exact ⟨a, b⟩
  have hM : ∀ a, ∫ yy, (yy.2 a - yy.1 a) ^ 4 ∂(μ.prod μ) ≤ 16 * M4 := fun a => by
    have i1 : G4_BA (μ.prod μ) (fun yy : (Fin d → ℝ) × (Fin d → ℝ) => yy.1 a) :=
      G4_BA.of_meas (by fun_prop) B (hae2.mono fun q hq => hq.1 a)
    have i2 : G4_BA (μ.prod μ) (fun yy : (Fin d → ℝ) × (Fin d → ℝ) => yy.2 a) :=
      G4_BA.of_meas (by fun_prop) B (hae2.mono fun q hq => hq.2 a)
    calc ∫ yy, (yy.2 a - yy.1 a) ^ 4 ∂(μ.prod μ)
        ≤ ∫ yy, 8 * ((yy.1 a) ^ 4 + (yy.2 a) ^ 4) ∂(μ.prod μ) :=
          integral_mono ((i2.sub i1).pow 4).integrable
            (((i1.pow 4).add (i2.pow 4)).const_mul 8).integrable fun yy => G4_quart _ _
      _ = 8 * (∫ x, (x a) ^ 4 ∂μ + ∫ x, (x a) ^ 4 ∂μ) := by
          rw [integral_const_mul, integral_add (i1.pow 4).integrable (i2.pow 4).integrable]
          rw [integral_fun_fst (f := fun x : Fin d → ℝ => (x a) ^ 4),
            integral_fun_snd (f := fun x : Fin d → ℝ => (x a) ^ 4)]
          simp
      _ ≤ 8 * (M4 + M4) := by gcongr <;> exact hM4 a
      _ = 16 * M4 := by ring
  have hI : ∀ a, 0 ≤ ∫ z, G4_W ε η u (α • V z + c0) a ∂κ := fun a =>
    integral_nonneg fun z => G4_W_nonneg ε η hη0 u _ a
  have hWκ : ∀ a, Integrable (fun z => G4_W ε η u (α • V z + c0) a) κ := fun a =>
    (G4_BA.of_meas ((G4_meas_W ε η u a).comp hmy) CQ (ae_of_all _ fun z => hWb _ a)).integrable
  rw [integral_const_mul, integral_finsetSum _ (fun a _ =>
    ((((hY' a).sub (hY a)).pow 4).mul (hWBA a)).integrable)]
  have hsplit : ∀ a, ∫ q, (q.1.2 a - q.1.1 a) ^ 4 * G4_W ε η u (α • V q.2 + c0) a ∂((μ.prod μ).prod κ)
      = (∫ yy, (yy.2 a - yy.1 a) ^ 4 ∂(μ.prod μ)) * ∫ z, G4_W ε η u (α • V z + c0) a ∂κ := fun a =>
    integral_prod_mul (f := fun yy : (Fin d → ℝ) × (Fin d → ℝ) => (yy.2 a - yy.1 a) ^ 4)
      (g := fun z => G4_W ε η u (α • V z + c0) a)
  simp only [hsplit]
  have hQ4 : ∫ z, Q4 η (zv ε u (α • V z + c0)) ∂κ = ∑ a, ∫ z, G4_W ε η u (α • V z + c0) a ∂κ := by
    rw [← integral_finsetSum _ (fun a _ => hWκ a)]
    simp only [G4_W_sum]
  rw [hQ4, Finset.mul_sum, Finset.mul_sum]
  have hc : 0 ≤ (1 / 12) * (α * s / ε) ^ 4 := by positivity
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mul_assoc _ (16 * M4)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM a) (hI a)) hc
theorem G4_sumW_insert {m : ℕ} (i : Fin (m + 1)) (y : Fin d → ℝ) (Z : Fin m → Fin d → ℝ) :
    sumW (Fin.insertNth i y Z) =
      (1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) • y + (1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) • ∑ l, Z l := by
  ext j
  simp only [sumW, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same]
  simp only [Fin.insertNth_apply_succAbove]
  ring
theorem stein_bound {d n : ℕ} (hn : 1 ≤ n) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (B : ℝ) (hB : 0 ≤ B) (hbdd : ∀ᵐ x ∂μ, ∀ j, |x j| ≤ B) (hmean : ∀ j, ∫ x, x j ∂μ = 0)
    (S : Matrix (Fin d) (Fin d) ℝ) (Δ0 : ℝ) (hΔ0 : ∀ j k, |S j k - ∫ x, x j * x k ∂μ| ≤ Δ0)
    (M4 : ℝ) (hM4 : ∀ j, ∫ x, (x j) ^ 4 ∂μ ≤ M4)
    (α ε η : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) (hη0 : 0 ≤ η)
    (hη : α * B / Real.sqrt n ≤ η * ε) (u c0 : Fin d → ℝ) (Q2bd : ℝ)
    (hQ2 : ∀ z : Fin d → ℝ, Q2 z ≤ Q2bd) (hd : 2 ≤ d) :
    |∫ X, ((∑ j, ∑ k, S j k * α ^ 2 * hessF ε u (α • sumW X + c0) j k)
        - ∑ j, sumW X j * α * gradF ε u (α • sumW X + c0) j) ∂(iidLaw n μ)| ≤
      α ^ 2 / ε ^ 2 * Q2bd * (Δ0 + (1 / 2) * ∫ X, (⨆ jk : Fin d × Fin d,
          |(∑ i, X i jk.1 * X i jk.2) / n - ∫ x, x jk.1 * x jk.2 ∂μ|) ∂(iidLaw n μ))
      + α ^ 4 / ε ^ 4 * (16 * M4 / n) / 12 *
          ∫ X, Q4 η (zv ε u (α • (sumW X - (1 / Real.sqrt n) • X ⟨0, hn⟩) + c0)) ∂(iidLaw n μ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hN : (0:ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hsq : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 hN
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hsdef]
  have hs0 : 0 ≤ s := by rw [hsdef]; positivity
  have hs2 : s ^ 2 = 1 / ((m + 1 : ℕ) : ℝ) := by
    rw [hsdef, div_pow, Real.sq_sqrt hN.le]; ring
  have hNs : ((m + 1 : ℕ) : ℝ) * s ^ 2 = 1 := by rw [hs2]; field_simp
  have : IsProbabilityMeasure (iidLaw m μ) := by unfold iidLaw; infer_instance
  have : IsProbabilityMeasure (iidLaw (m + 1) μ) := by unfold iidLaw; infer_instance
  have hd0 : 0 < d := by omega
  have : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
  obtain ⟨V, hVdef⟩ : ∃ V : (Fin m → Fin d → ℝ) → Fin d → ℝ, V = fun Z => s • ∑ l, Z l := ⟨_, rfl⟩
  have hV : Measurable V := by
    rw [hVdef]
    exact (Finset.measurable_sum _ fun l _ => measurable_pi_apply l).const_smul s
  have hsumW : ∀ (i : Fin (m + 1)) y Z, sumW (Fin.insertNth i y Z) = s • y + V Z := by
    intro i y Z; simp only [G4_sumW_insert, hVdef, hsdef]
  have htr : ∀ (i : Fin (m + 1)) (f : (Fin (m + 1) → Fin d → ℝ) → ℝ),
      ∫ X, f X ∂(iidLaw (m + 1) μ) = ∫ p, f (Fin.insertNth i p.1 p.2) ∂(μ.prod (iidLaw m μ)) := by
    intro i f
    have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin d → ℝ) i)
        (iidLaw (m + 1) μ) (μ.prod (iidLaw m μ)) := measurePreserving_piFinSuccAbove (fun _ => μ) i
    exact (hmp.symm.integral_comp' f).symm
  have haeX : ∀ᵐ X ∂(iidLaw (m + 1) μ), ∀ i j, |X i j| ≤ B := by
    rw [ae_all_iff]; intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin (m + 1) => μ) (i := i)).eventually hbdd
  have hXij : ∀ i j, G4_BA (iidLaw (m + 1) μ) (fun X => X i j) := fun i j =>
    G4_BA.of_meas (by fun_prop) B (haeX.mono fun X hX => hX i j)
  have hmxX : Measurable (fun X : Fin (m + 1) → Fin d → ℝ => α • sumW X + c0) := by
    unfold sumW; fun_prop
  have hgb : ∀ x j, |gradF ε u x j| ≤ 1 / ε := fun x j => abs_gradF_le ε hε u x j
  have hhb : ∀ x j k, |hessF ε u x j k| ≤ Q2bd / ε ^ 2 := fun x j k =>
    (G4_abs_hessF_le ε hε u x j k).trans (div_le_div_of_nonneg_right (hQ2 _) (by positivity))
  have hgX : ∀ j, G4_BA (iidLaw (m + 1) μ) (fun X => gradF ε u (α • sumW X + c0) j) := fun j =>
    G4_BA.of_meas ((continuous_gradF ε hε u j).measurable.comp hmxX) _ (ae_of_all _ fun X => hgb _ j)
  have hhX : ∀ j k, G4_BA (iidLaw (m + 1) μ) (fun X => hessF ε u (α • sumW X + c0) j k) :=
    fun j k => G4_BA.of_meas ((continuous_hessF ε hε u j k).measurable.comp hmxX) _
      (ae_of_all _ fun X => hhb _ j k)
  set Sx : Fin d → Fin d → ℝ := fun j k => ∫ x, x j * x k ∂μ with hSx
  obtain ⟨trapI, htrapI⟩ : ∃ t : ℝ, t = ∫ q, G4_trapF ε u (α • (s • q.1.1 + V q.2) + c0)
      ((α * s) • (q.1.2 - q.1.1)) ∂((μ.prod μ).prod (iidLaw m μ)) := ⟨_, rfl⟩
  have hA : ∀ i : Fin (m + 1), ∫ X, s * ∑ j, X i j * α * gradF ε u (α • sumW X + c0) j
      ∂(iidLaw (m + 1) μ) = (1 / 2) * trapI + (1 / 2) * (α ^ 2 * s ^ 2) *
        ∫ X, ∑ j, ∑ k, (Sx j k + X i j * X i k) * hessF ε u (α • sumW X + c0) j k
          ∂(iidLaw (m + 1) μ) := by
    intro i
    rw [htr i, htr i]
    simp only [Fin.insertNth_apply_same, hsumW]
    rw [G4_core μ B hbdd hmean (iidLaw m μ) V hV α s ε hε u c0 Q2bd hQ2, htrapI]
  have hpt : ∀ X : Fin (m + 1) → Fin d → ℝ,
      ∑ j, sumW X j * α * gradF ε u (α • sumW X + c0) j =
        ∑ i, s * ∑ j, X i j * α * gradF ε u (α • sumW X + c0) j := by
    intro X
    simp only [sumW, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_div, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsdef]; ring
  have iA : ∀ i, Integrable (fun X : Fin (m + 1) → Fin d → ℝ =>
      s * ∑ j, X i j * α * gradF ε u (α • sumW X + c0) j) (iidLaw (m + 1) μ) := fun i =>
    ((G4_BA.sum _ fun j _ => ((hXij i j).mul (G4_BA.const α)).mul (hgX j)).const_mul s).integrable
  have iS : Integrable (fun X : Fin (m + 1) → Fin d → ℝ =>
      ∑ j, ∑ k, S j k * α ^ 2 * hessF ε u (α • sumW X + c0) j k) (iidLaw (m + 1) μ) :=
    (G4_BA.sum _ fun j _ => G4_BA.sum _ fun k _ => (G4_BA.const _).mul (hhX j k)).integrable
  have iK : ∀ i, Integrable (fun X : Fin (m + 1) → Fin d → ℝ =>
      ∑ j, ∑ k, (Sx j k + X i j * X i k) * hessF ε u (α • sumW X + c0) j k) (iidLaw (m + 1) μ) :=
    fun i => (G4_BA.sum _ fun j _ => G4_BA.sum _ fun k _ =>
      ((G4_BA.const _).add ((hXij i j).mul (hXij i k))).mul (hhX j k)).integrable
  have hT : ∫ X, ((∑ j, ∑ k, S j k * α ^ 2 * hessF ε u (α • sumW X + c0) j k)
        - ∑ j, sumW X j * α * gradF ε u (α • sumW X + c0) j) ∂(iidLaw (m + 1) μ) =
      ∫ X, ((∑ j, ∑ k, S j k * α ^ 2 * hessF ε u (α • sumW X + c0) j k)
        - (1 / 2) * α ^ 2 * ∑ i, s ^ 2 *
          ∑ j, ∑ k, (Sx j k + X i j * X i k) * hessF ε u (α • sumW X + c0) j k) ∂(iidLaw (m + 1) μ)
        - ((m + 1 : ℕ) : ℝ) / 2 * trapI := by
    simp only [hpt]
    rw [integral_sub iS (integrable_finsetSum _ fun i _ => iA i), integral_finsetSum _ fun i _ => iA i]
    simp only [hA]
    rw [integral_sub iS ((integrable_finsetSum _ fun i _ => (iK i).const_mul (s ^ 2)).const_mul _),
      integral_const_mul, integral_finsetSum _ fun i _ => (iK i).const_mul (s ^ 2)]
    simp only [integral_const_mul]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
    have key : ∀ f : Fin (m + 1) → ℝ, ∑ i, 1 / 2 * (α ^ 2 * s ^ 2) * f i =
        ∑ i, 1 / 2 * α ^ 2 * (s ^ 2 * f i) := fun f => Finset.sum_congr rfl fun i _ => by ring
    rw [key]
    push_cast
    ring
  set Mx : (Fin (m + 1) → Fin d → ℝ) → ℝ := fun X => ⨆ jk : Fin d × Fin d,
      |(∑ i, X i jk.1 * X i jk.2) / ((m + 1 : ℕ) : ℝ) - ∫ x, x jk.1 * x jk.2 ∂μ| with hMx
  have hMle : ∀ X j k, |(∑ i, X i j * X i k) / ((m + 1 : ℕ) : ℝ) - Sx j k| ≤ Mx X := fun X j k =>
    le_ciSup (f := fun jk : Fin d × Fin d =>
      |(∑ i, X i jk.1 * X i jk.2) / ((m + 1 : ℕ) : ℝ) - ∫ x, x jk.1 * x jk.2 ∂μ|)
      (Set.finite_range _).bddAbove (j, k)
  have hΔ0n : 0 ≤ Δ0 := (abs_nonneg _).trans (hΔ0 ⟨0, hd0⟩ ⟨0, hd0⟩)
  have hMn : ∀ X, 0 ≤ Mx X := fun X => (abs_nonneg _).trans (hMle X ⟨0, hd0⟩ ⟨0, hd0⟩)
  have hSxb : ∀ j k, |Sx j k| ≤ B ^ 2 := fun j k => by
    have := norm_integral_le_of_norm_le (integrable_const (B ^ 2)) (hbdd.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (hx j) (hx k) (abs_nonneg _) hB)
    simpa [Real.norm_eq_abs] using this
  have iM : Integrable Mx (iidLaw (m + 1) μ) := by
    refine (G4_BA.of_meas ?_ (2 * B ^ 2) ?_).integrable
    · rw [hMx]
      refine Measurable.iSup fun jk => ?_
      fun_prop
    · filter_upwards [haeX] with X hX
      rw [abs_of_nonneg (hMn X)]
      refine ciSup_le fun jk => ?_
      have h1 : |∑ i, X i jk.1 * X i jk.2| ≤ ((m + 1 : ℕ) : ℝ) * B ^ 2 := by
        calc _ ≤ ∑ i, |X i jk.1 * X i jk.2| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin (m + 1), B ^ 2 := Finset.sum_le_sum fun i _ => by
              rw [abs_mul, sq]; exact mul_le_mul (hX i _) (hX i _) (abs_nonneg _) hB
          _ = _ := by simp
      have h2 : |(∑ i, X i jk.1 * X i jk.2) / ((m + 1 : ℕ) : ℝ)| ≤ B ^ 2 := by
        rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]; linarith
      calc _ ≤ |(∑ i, X i jk.1 * X i jk.2) / ((m + 1 : ℕ) : ℝ)| + |∫ x, x jk.1 * x jk.2 ∂μ| :=
            abs_sub _ _
        _ ≤ B ^ 2 + B ^ 2 := add_le_add h2 (hSxb jk.1 jk.2)
        _ = 2 * B ^ 2 := by ring
  have hD : ∀ X : Fin (m + 1) → Fin d → ℝ,
      |(∑ j, ∑ k, S j k * α ^ 2 * hessF ε u (α • sumW X + c0) j k)
        - (1 / 2) * α ^ 2 * ∑ i, s ^ 2 *
          ∑ j, ∑ k, (Sx j k + X i j * X i k) * hessF ε u (α • sumW X + c0) j k| ≤
        α ^ 2 / ε ^ 2 * Q2bd * (Δ0 + (1 / 2) * Mx X) := by
    intro X
    set z := zv ε u (α • sumW X + c0)
    have inner : ∑ i, s ^ 2 * ∑ j, ∑ k, (Sx j k + X i j * X i k) * hessF ε u (α • sumW X + c0) j k
        = ∑ j, ∑ k, (Sx j k + (∑ i, X i j * X i k) / ((m + 1 : ℕ) : ℝ)) *
            hessF ε u (α • sumW X + c0) j k := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : ∑ i : Fin (m + 1), s ^ 2 * ((Sx j k + X i j * X i k) * hessF ε u (α • sumW X + c0) j k)
          = (((m + 1 : ℕ) : ℝ) * s ^ 2 * Sx j k + s ^ 2 * ∑ i, X i j * X i k) *
              hessF ε u (α • sumW X + c0) j k := by
        calc ∑ i : Fin (m + 1), s ^ 2 * ((Sx j k + X i j * X i k) * hessF ε u (α • sumW X + c0) j k)
            = ∑ i : Fin (m + 1), (s ^ 2 * Sx j k * hessF ε u (α • sumW X + c0) j k
                + s ^ 2 * (X i j * X i k) * hessF ε u (α • sumW X + c0) j k) :=
              Finset.sum_congr rfl fun i _ => by ring
          _ = ((m + 1 : ℕ) : ℝ) * (s ^ 2 * Sx j k * hessF ε u (α • sumW X + c0) j k)
                + ∑ i : Fin (m + 1), s ^ 2 * (X i j * X i k) * hessF ε u (α • sumW X + c0) j k := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
          _ = _ := by rw [add_mul, Finset.mul_sum, Finset.sum_mul]; ring
      rw [this, hNs, hs2]
      ring
    have e : (∑ j, ∑ k, S j k * α ^ 2 * hessF ε u (α • sumW X + c0) j k)
        - (1 / 2) * α ^ 2 * ∑ i, s ^ 2 *
          ∑ j, ∑ k, (Sx j k + X i j * X i k) * hessF ε u (α • sumW X + c0) j k =
        α ^ 2 * (∑ j, ∑ k, (S j k - Sx j k) * hessF ε u (α • sumW X + c0) j k)
        + (1 / 2) * α ^ 2 * (∑ j, ∑ k, (Sx j k - (∑ i, X i j * X i k) / ((m + 1 : ℕ) : ℝ)) *
            hessF ε u (α • sumW X + c0) j k) := by
      rw [inner]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [e]
    have h1 := hess_sum_le ε hε u (α • sumW X + c0) (fun j k => S j k - Sx j k) Δ0 (fun j k => hΔ0 j k)
    have h2 := hess_sum_le ε hε u (α • sumW X + c0)
      (fun j k => Sx j k - (∑ i, X i j * X i k) / ((m + 1 : ℕ) : ℝ)) (Mx X)
      (fun j k => by rw [abs_sub_comm]; exact hMle X j k)
    have hq := hQ2 z
    have hq0 := Q2_nonneg z
    have hα2 : 0 ≤ α ^ 2 := by positivity
    calc |α ^ 2 * (∑ j, ∑ k, (S j k - Sx j k) * hessF ε u (α • sumW X + c0) j k)
          + (1 / 2) * α ^ 2 * (∑ j, ∑ k, (Sx j k - (∑ i, X i j * X i k) / ((m + 1 : ℕ) : ℝ)) *
            hessF ε u (α • sumW X + c0) j k)|
        ≤ α ^ 2 * (Δ0 * Q2 z / ε ^ 2) + (1 / 2) * α ^ 2 * (Mx X * Q2 z / ε ^ 2) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_nonneg hα2]; exact mul_le_mul_of_nonneg_left h1 hα2
          · rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = α ^ 2 / ε ^ 2 * Q2 z * (Δ0 + (1 / 2) * Mx X) := by ring
      _ ≤ α ^ 2 / ε ^ 2 * Q2bd * (Δ0 + (1 / 2) * Mx X) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith [hMn X])
          exact mul_le_mul_of_nonneg_left hq (by positivity)
  rw [hT]
  have iD : Integrable (fun X : Fin (m + 1) → Fin d → ℝ =>
      α ^ 2 / ε ^ 2 * Q2bd * (Δ0 + (1 / 2) * Mx X)) (iidLaw (m + 1) μ) :=
    ((integrable_const Δ0).add (iM.const_mul (1 / 2))).const_mul _
  have hDint := norm_integral_le_of_norm_le iD (ae_of_all _ fun X => by
    rw [Real.norm_eq_abs]; exact hD X)
  rw [Real.norm_eq_abs, integral_const_mul, integral_add (integrable_const Δ0) (iM.const_mul (1 / 2)),
    integral_const, integral_const_mul] at hDint
  simp only [probReal_univ, one_smul] at hDint
  obtain ⟨CQ0, -, hQ4le⟩ := Q4_le (η * Real.sqrt (Real.log d)) (by positivity)
  have hlog : 0 < Real.sqrt (Real.log d) := Real.sqrt_pos.2 (Real.log_pos (by exact_mod_cast hd))
  have hCQ : ∀ z : Fin d → ℝ, Q4 η z ≤ CQ0 * Real.log d ^ 2 := fun z =>
    hQ4le d hd η hη0 (by rw [mul_div_assoc, div_self hlog.ne', mul_one]) z
  have hη' : α * s * B ≤ η * ε := by
    calc α * s * B = α * B / Real.sqrt ((m + 1 : ℕ) : ℝ) := by rw [hsdef]; ring
      _ ≤ η * ε := hη
  have htb := G4_trap_bound μ B hbdd (iidLaw m μ) V hV α s ε hα.le hs0 hε η hη0 hη' u c0 M4 hM4 _ hCQ
  rw [← htrapI] at htb
  have hQ4tr : ∫ X, Q4 η (zv ε u (α • (sumW X - s • X ⟨0, hn⟩) + c0)) ∂(iidLaw (m + 1) μ) =
      ∫ z, Q4 η (zv ε u (α • V z + c0)) ∂(iidLaw m μ) := by
    rw [htr 0]
    have h0 : (⟨0, hn⟩ : Fin (m + 1)) = 0 := rfl
    simp only [h0, Fin.insertNth_apply_same, hsumW, add_sub_cancel_left]
    rw [integral_fun_snd (f := fun z => Q4 η (zv ε u (α • V z + c0)))]
    simp
  rw [hQ4tr]
  have hI : 0 ≤ ∫ z, Q4 η (zv ε u (α • V z + c0)) ∂(iidLaw m μ) :=
    integral_nonneg fun z => Q4_nonneg η hη0 _
  have hM40 : 0 ≤ M4 := le_trans (integral_nonneg fun x => by positivity) (hM4 ⟨0, hd0⟩)
  have hs4 : s ^ 4 = 1 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]; ring
  set I := ∫ z, Q4 η (zv ε u (α • V z + c0)) ∂(iidLaw m μ)
  set Dint := ∫ X, ((∑ j, ∑ k, S j k * α ^ 2 * hessF ε u (α • sumW X + c0) j k)
        - (1 / 2) * α ^ 2 * ∑ i, s ^ 2 *
          ∑ j, ∑ k, (Sx j k + X i j * X i k) * hessF ε u (α • sumW X + c0) j k) ∂(iidLaw (m + 1) μ)
  have hfin : ((m + 1 : ℕ) : ℝ) / 2 * ((1 / 12) * (α * s / ε) ^ 4 * (16 * M4) * I) ≤
      α ^ 4 / ε ^ 4 * (16 * M4 / ((m + 1 : ℕ) : ℝ)) / 12 * I := by
    rw [div_pow, mul_pow, hs4]
    have hε4 : 0 < ε ^ 4 := by positivity
    have e1 : ((m + 1 : ℕ) : ℝ) / 2 * ((1 / 12) * (α ^ 4 * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) / ε ^ 4) *
        (16 * M4) * I) = (1 / 2) * (α ^ 4 / ε ^ 4 * (16 * M4 / ((m + 1 : ℕ) : ℝ)) / 12 * I) := by
      field_simp
    rw [e1]
    have : 0 ≤ α ^ 4 / ε ^ 4 * (16 * M4 / ((m + 1 : ℕ) : ℝ)) / 12 * I := by positivity
    linarith
  calc |Dint - ((m + 1 : ℕ) : ℝ) / 2 * trapI|
      ≤ |Dint| + ((m + 1 : ℕ) : ℝ) / 2 * |trapI| := by
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < ((m + 1 : ℕ) : ℝ) / 2)]
    _ ≤ α ^ 2 / ε ^ 2 * Q2bd * (Δ0 + (1 / 2) * ∫ X, Mx X ∂(iidLaw (m + 1) μ))
        + ((m + 1 : ℕ) : ℝ) / 2 * ((1 / 12) * (α * s / ε) ^ 4 * (16 * M4) * I) := by
        refine add_le_add hDint ?_
        exact mul_le_mul_of_nonneg_left htb (by positivity)
    _ ≤ _ := by linarith [hfin]

end OPI
end
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
namespace OPI
lemma G5_abs_mul_phi_le (z : ℝ) : |z * phi z| ≤ 1 := by
  rw [phi_eq]
  have h1 : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.one_le_sqrt]; nlinarith [Real.pi_gt_three]
  have h2 : |z| * Real.exp (-z ^ 2 / 2) ≤ 1 := by
    rw [show -z ^ 2 / 2 = -(z ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_one (Real.exp_pos _)]
    nlinarith [Real.add_one_le_exp (z ^ 2 / 2), sq_abs z, abs_nonneg z, sq_nonneg (|z| - 1)]
  rw [abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : (0:ℝ) < Real.sqrt (2 * Real.pi))]
  calc |z| * (Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi))
      = (|z| * Real.exp (-z ^ 2 / 2)) / Real.sqrt (2 * Real.pi) := by ring
    _ ≤ 1 / 1 := by
        apply div_le_div₀ zero_le_one h2 zero_lt_one h1
    _ = 1 := by norm_num
lemma G5_prod_Phi_mem {d : ℕ} (s : Finset (Fin d)) (z : Fin d → ℝ) :
    0 ≤ ∏ k ∈ s, Phi (z k) ∧ ∏ k ∈ s, Phi (z k) ≤ 1 :=
  ⟨Finset.prod_nonneg fun k _ => (Phi_pos _).le,
    Finset.prod_le_one (fun k _ => (Phi_pos _).le) fun k _ => (Phi_lt_one _).le⟩
lemma G5_gradF_eq {d : ℕ} (ε : ℝ) (u x : Fin d → ℝ) (j : Fin d) :
    gradF ε u x j = -((∏ k ∈ Finset.univ.erase j, Phi (zv ε u x k)) * phi (zv ε u x j)) / ε := by
  have hP := (Phi_pos (zv ε u x j)).ne'
  simp only [gradF, orthF, prodPhi, L1, lam]
  rw [← Finset.mul_prod_erase Finset.univ (fun k => Phi (zv ε u x k)) (Finset.mem_univ j)]
  field_simp
lemma G5_hessF_diag {d : ℕ} (ε : ℝ) (u x : Fin d → ℝ) (j : Fin d) :
    hessF ε u x j j = gradF ε u x j * zv ε u x j / ε := by
  simp only [hessF, gradF, L1, L2, ↓reduceIte]
  rcases eq_or_ne ε 0 with h | h
  · subst h; simp
  · field_simp; ring
lemma G5_abs_gradF_z_le {d : ℕ} (ε : ℝ) (hε : 0 < ε) (u x : Fin d → ℝ) (j : Fin d) :
    |gradF ε u x j * zv ε u x j| ≤ 1 / ε := by
  rw [G5_gradF_eq]
  obtain ⟨h0, h1⟩ := G5_prod_Phi_mem (Finset.univ.erase j) (zv ε u x)
  have := G5_abs_mul_phi_le (zv ε u x j)
  rw [show -((∏ k ∈ Finset.univ.erase j, Phi (zv ε u x k)) * phi (zv ε u x j)) / ε * zv ε u x j
      = -((∏ k ∈ Finset.univ.erase j, Phi (zv ε u x k)) * (zv ε u x j * phi (zv ε u x j))) / ε by ring,
    abs_div, abs_neg, abs_mul, abs_of_pos hε, abs_of_nonneg h0]
  apply div_le_div_of_nonneg_right _ hε.le
  exact (mul_le_mul h1 this (abs_nonneg _) zero_le_one).trans (by norm_num)
lemma G5_abs_hessF_le {d : ℕ} (ε : ℝ) (hε : 0 < ε) (u x : Fin d → ℝ) (j k : Fin d) :
    |hessF ε u x j k| ≤ 1 / ε ^ 2 := by
  by_cases hjk : j = k
  · subst hjk
    rw [G5_hessF_diag, abs_div, abs_of_pos hε, div_le_iff₀ hε,
      show 1 / ε ^ 2 * ε = 1 / ε by field_simp]
    exact G5_abs_gradF_z_le ε hε u x j
  · have hk : k ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨Ne.symm hjk, Finset.mem_univ _⟩
    obtain ⟨h0, h1⟩ := G5_prod_Phi_mem ((Finset.univ.erase j).erase k) (zv ε u x)
    have e : hessF ε u x j k =
        (∏ i ∈ (Finset.univ.erase j).erase k, Phi (zv ε u x i)) * phi (zv ε u x j)
          * phi (zv ε u x k) / ε ^ 2 := by
      have hPj := (Phi_pos (zv ε u x j)).ne'
      have hPk := (Phi_pos (zv ε u x k)).ne'
      simp only [hessF, orthF, prodPhi, if_neg hjk, L1, lam, add_zero]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => Phi (zv ε u x i)) (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ (fun i => Phi (zv ε u x i)) hk]
      field_simp
    rw [e, abs_div, abs_of_pos (by positivity : 0 < ε ^ 2)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_pos (phi_pos _), abs_of_pos (phi_pos _)]
    have := phi_le (zv ε u x j); have := phi_le (zv ε u x k)
    have := phi_pos (zv ε u x j); have := phi_pos (zv ε u x k)
    have h2 : (∏ i ∈ (Finset.univ.erase j).erase k, Phi (zv ε u x i)) * phi (zv ε u x j)
        ≤ 1 * (1 / 2) := mul_le_mul h1 (by linarith) (by linarith) zero_le_one
    nlinarith
lemma G5_hasDerivAt_z (b w a uj s : ℝ) (hb : 0 < b) (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (fun s => (uj - (Real.sqrt (1 - s) * w + Real.sqrt s * a)) / Real.sqrt (s * b))
      (-(-w * (1 / (2 * Real.sqrt (1 - s))) + a * (1 / (2 * Real.sqrt s))
        + b * ((uj - (Real.sqrt (1 - s) * w + Real.sqrt s * a)) / Real.sqrt (s * b))
          * (1 / (2 * Real.sqrt (s * b)))) / Real.sqrt (s * b)) s := by
  have h1 := ((hasDerivAt_id' s).const_sub 1).sqrt (by linarith : (1:ℝ) - s ≠ 0)
  have h2 := (hasDerivAt_id' s).sqrt hs0.ne'
  have h3 := ((hasDerivAt_id' s).mul_const b).sqrt (by positivity : s * b ≠ 0)
  have hz := ((hasDerivAt_const s uj).sub ((h1.mul_const w).add (h2.mul_const a))).div h3
    (by positivity : Real.sqrt (s * b) ≠ 0)
  refine hz.congr_deriv ?_
  have e1 : 0 < Real.sqrt (1 - s) := Real.sqrt_pos.2 (by linarith)
  have e2 : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  have e3 : 0 < Real.sqrt (s * b) := Real.sqrt_pos.2 (by positivity)
  simp only [Pi.sub_apply, Pi.add_apply]
  field_simp
  ring
noncomputable def G5_Fd {d : ℕ} (b : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (u w v : Fin d → ℝ)
    (s : ℝ) : ℝ :=
  ∑ j, (-(gradF (Real.sqrt (s * b)) u (Real.sqrt (1 - s) • w + Real.sqrt s • A.mulVec v) j * w j)
      * (1 / (2 * Real.sqrt (1 - s)))
    + gradF (Real.sqrt (s * b)) u (Real.sqrt (1 - s) • w + Real.sqrt s • A.mulVec v) j
      * A.mulVec v j * (1 / (2 * Real.sqrt s))
    + b * (gradF (Real.sqrt (s * b)) u (Real.sqrt (1 - s) • w + Real.sqrt s • A.mulVec v) j
      * zv (Real.sqrt (s * b)) u (Real.sqrt (1 - s) • w + Real.sqrt s • A.mulVec v) j)
      * (1 / (2 * Real.sqrt (s * b))))
lemma G5_hasDerivAt_pt {d : ℕ} (b : ℝ) (hb : 0 < b) (A : Matrix (Fin d) (Fin d) ℝ)
    (u w v : Fin d → ℝ) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (fun s => orthF (Real.sqrt (s * b)) u
      (Real.sqrt (1 - s) • w + Real.sqrt s • A.mulVec v)) (G5_Fd b A u w v s) s := by
  have key : (fun s => orthF (Real.sqrt (s * b)) u
      (Real.sqrt (1 - s) • w + Real.sqrt s • A.mulVec v)) = fun s => ∏ j,
        Phi ((u j - (Real.sqrt (1 - s) * w j + Real.sqrt s * A.mulVec v j)) / Real.sqrt (s * b)) := by
    funext s; simp [orthF, prodPhi, zv]
  rw [key]
  have hf : ∀ j ∈ (Finset.univ : Finset (Fin d)), HasDerivAt
      (fun s => Phi ((u j - (Real.sqrt (1 - s) * w j + Real.sqrt s * A.mulVec v j))
        / Real.sqrt (s * b)))
      (phi ((u j - (Real.sqrt (1 - s) * w j + Real.sqrt s * A.mulVec v j)) / Real.sqrt (s * b)) *
        (-(-w j * (1 / (2 * Real.sqrt (1 - s))) + A.mulVec v j * (1 / (2 * Real.sqrt s))
        + b * ((u j - (Real.sqrt (1 - s) * w j + Real.sqrt s * A.mulVec v j)) / Real.sqrt (s * b))
          * (1 / (2 * Real.sqrt (s * b)))) / Real.sqrt (s * b))) s :=
    fun j _ => (hasDerivAt_Phi _).comp s (G5_hasDerivAt_z b (w j) (A.mulVec v j) (u j) s hb hs0 hs1)
  refine (HasDerivAt.fun_finsetProd hf).congr_deriv ?_
  unfold G5_Fd
  apply Finset.sum_congr rfl
  intro j _
  rw [G5_gradF_eq]
  simp only [zv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e3 : 0 < Real.sqrt (s * b) := Real.sqrt_pos.2 (by positivity)
  field_simp
  ring
lemma G5_gaussianPDF_hasDerivAt (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have h := ((((hasDerivAt_id x).pow 2).neg.div_const 2).exp).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  have heq : gaussianPDFReal 0 1 = fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(y ^ 2) / 2) := by
    ext y
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [heq]
  convert h using 1 <;> (try simp only [id_eq, Pi.pow_apply, Pi.neg_apply,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]) <;> (first | ring | rfl)
lemma G5_gaussian_weight_integrable {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun x => gaussianPDFReal 0 1 x * f x) := by
  rw [gaussianReal_of_var_ne_zero _ (one_ne_zero : (1 : NNReal) ≠ 0)] at hf
  have := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp hf
  simpa only [toReal_gaussianPDF, smul_eq_mul] using this
lemma G5_gaussian_ibp {f f' : ℝ → ℝ}
    (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hf : Integrable f (gaussianReal 0 1))
    (hf' : Integrable f' (gaussianReal 0 1))
    (hxf : Integrable (fun x => x * f x) (gaussianReal 0 1)) :
    (∫ x, f' x ∂gaussianReal 0 1) =
      ∫ x, x * f x ∂gaussianReal 0 1 := by
  have hi1 : Integrable (fun x => f x * (-x * gaussianPDFReal 0 1 x)) := by
    convert (G5_gaussian_weight_integrable hxf).neg using 1
    ext x
    simp only [Pi.neg_apply]
    ring
  have hi2 : Integrable (fun x => f' x * gaussianPDFReal 0 1 x) := by
    simpa only [mul_comm] using G5_gaussian_weight_integrable hf'
  have hi0 : Integrable (fun x => f x * gaussianPDFReal 0 1 x) := by
    simpa only [mul_comm] using G5_gaussian_weight_integrable hf
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => hderiv x) (fun x _ => G5_gaussianPDF_hasDerivAt x) hi1 hi2 hi0
  rw [integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : NNReal) ≠ 0),
    integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : NNReal) ≠ 0)]
  simp only [smul_eq_mul]
  have h1 : (∫ x : ℝ, f x * (-x * gaussianPDFReal 0 1 x)) =
      -(∫ x : ℝ, gaussianPDFReal 0 1 x * (x * f x)) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  rw [h1] at h
  have h2 : (∫ x : ℝ, f' x * gaussianPDFReal 0 1 x) =
      ∫ x : ℝ, gaussianPDFReal 0 1 x * f' x := by
    simp only [mul_comm]
  rw [h2] at h
  linarith
lemma G5_gaussian_pi_ibp {n : ℕ} (i : Fin (n + 1))
    {f df : (Fin (n + 1) → ℝ) → ℝ}
    (hderiv : ∀ (x : Fin (n + 1) → ℝ) (t : ℝ),
      HasDerivAt (fun y => f (Function.update x i y)) (df (Function.update x i t)) t)
    (hf : Integrable f (Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)))
    (hdf : Integrable df (Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)))
    (hxf : Integrable (fun x => x i * f x)
      (Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1))) :
    (∫ x, df x ∂Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)) =
      ∫ x, x i * f x ∂Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have hp : MeasurePreserving e
      ((gaussianReal 0 1).prod (Measure.pi (fun _ : Fin n => gaussianReal 0 1)))
      (Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) i).symm
  have hfi := (hp.integrable_comp_emb e.measurableEmbedding).mpr hf
  have hdfi := (hp.integrable_comp_emb e.measurableEmbedding).mpr hdf
  have hxfi := (hp.integrable_comp_emb e.measurableEmbedding).mpr hxf
  rw [← hp.integral_comp' df, ← hp.integral_comp' (fun x => x i * f x)]
  simp only [Function.comp_def] at hfi hdfi hxfi
  rw [integral_prod_symm _ hdfi, integral_prod_symm _ hxfi]
  apply integral_congr_ae
  filter_upwards [hfi.prod_left_ae, hdfi.prod_left_ae, hxfi.prod_left_ae]
    with y hy hyd hyx
  have he (t : ℝ) : e (t, y) = i.insertNth t y := rfl
  simp only [he, Fin.insertNth_apply_same] at hy hyd hyx ⊢
  apply G5_gaussian_ibp (f := fun t => f (i.insertNth t y))
    (f' := fun t => df (i.insertNth t y)) _ hy hyd hyx
  intro t
  have h := hderiv (i.insertNth 0 y) t
  simpa only [Fin.update_insertNth] using h
lemma G5_int_coord {d : ℕ} (l : Fin d) : Integrable (fun v : Fin d → ℝ => v l) (stdG d) := by
  unfold stdG
  exact ((measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) l).integrable_comp
    aestronglyMeasurable_id).2 IsGaussian.integrable_id
lemma G5_ibp_coord {d : ℕ} (l : Fin d) (g dg : (Fin d → ℝ) → ℝ) (hg : Continuous g)
    (hdg : Continuous dg) (C D : ℝ) (hC : ∀ v, |g v| ≤ C) (hD : ∀ v, |dg v| ≤ D)
    (hderiv : ∀ (x : Fin d → ℝ) (t : ℝ),
      HasDerivAt (fun y => g (Function.update x l y)) (dg (Function.update x l t)) t) :
    ∫ v, v l * g v ∂stdG d = ∫ v, dg v ∂stdG d := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := l.pos; omega⟩
  have hgi : Integrable g (stdG (n + 1)) :=
    (integrable_const C).mono' hg.aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs]; exact hC v)
  have hdgi : Integrable dg (stdG (n + 1)) :=
    (integrable_const D).mono' hdg.aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs]; exact hD v)
  have hxg : Integrable (fun v : Fin (n + 1) → ℝ => v l * g v) (stdG (n + 1)) :=
    ((G5_int_coord l).abs.mul_const C).mono'
      (((continuous_apply l).mul hg).aestronglyMeasurable) (ae_of_all _ fun v => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hC v) (abs_nonneg _))
  exact (G5_gaussian_pi_ibp l hderiv hgi hdgi hxg).symm
lemma G5_update_eq {d : ℕ} (x : Fin d → ℝ) (l : Fin d) (y : ℝ) :
    Function.update x l y = Function.update x l 0 + y • Pi.single l 1 := by
  funext k
  by_cases h : k = l
  · subst h; simp
  · simp [h]
lemma G5_ibp_lin {d : ℕ} (E : ℝ) (hE : 0 < E) (u c0 : Fin d → ℝ) (Ss : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    ∫ v, gradF E u (c0 + Ss • A.mulVec v) j * A.mulVec v j ∂stdG d =
      Ss * ∫ v, ∑ k, (A * A.transpose) j k * hessF E u (c0 + Ss • A.mulVec v) j k ∂stdG d := by
  have hcx : Continuous fun v : Fin d → ℝ => c0 + Ss • A.mulVec v :=
    continuous_const.add ((continuous_const.matrix_mulVec continuous_id).const_smul Ss)
  set g : (Fin d → ℝ) → ℝ := fun v => gradF E u (c0 + Ss • A.mulVec v) j with hg_def
  set dg : Fin d → (Fin d → ℝ) → ℝ :=
    fun l v => ∑ k, Ss * A k l * hessF E u (c0 + Ss • A.mulVec v) j k with hdg_def
  have hgc : Continuous g := (continuous_gradF E hE u j).comp hcx
  have hdgc : ∀ l, Continuous (dg l) := fun l =>
    continuous_finsetSum _ fun k _ => continuous_const.mul ((continuous_hessF E hE u j k).comp hcx)
  have hgb : ∀ v, |g v| ≤ 1 / E := fun v => abs_gradF_le E hE u _ j
  have hdgb : ∀ l v, |dg l v| ≤ ∑ k, |Ss * A k l| * (1 / E ^ 2) := fun l v => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (G5_abs_hessF_le E hE u _ j k) (abs_nonneg _)
  have hder : ∀ l (x : Fin d → ℝ) (t : ℝ),
      HasDerivAt (fun y => g (Function.update x l y)) (dg l (Function.update x l t)) t := by
    intro l x t
    have hline : ∀ y : ℝ, c0 + Ss • A.mulVec (Function.update x l y) =
        (c0 + Ss • A.mulVec (Function.update x l 0)) + y • (Ss • A.mulVec (Pi.single l 1)) := by
      intro y
      rw [G5_update_eq x l y, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_comm Ss y,
        add_assoc]
    have h := gradF_line_deriv E hE u (c0 + Ss • A.mulVec (Function.update x l 0))
      (Ss • A.mulVec (Pi.single l 1)) j t
    show HasDerivAt (fun y => gradF E u (c0 + Ss • A.mulVec (Function.update x l y)) j)
      (∑ k, Ss * A k l * hessF E u (c0 + Ss • A.mulVec (Function.update x l t)) j k) t
    rw [show (fun y => gradF E u (c0 + Ss • A.mulVec (Function.update x l y)) j) = fun y =>
        gradF E u ((c0 + Ss • A.mulVec (Function.update x l 0)) + y • (Ss • A.mulVec (Pi.single l 1))) j
        from funext fun y => by rw [hline y], hline t]
    refine h.congr_deriv ?_
    apply Finset.sum_congr rfl
    intro k _
    simp [Matrix.col_apply]
  have hibp : ∀ l, ∫ v, v l * g v ∂stdG d = ∫ v, dg l v ∂stdG d := fun l =>
    G5_ibp_coord l g (dg l) hgc (hdgc l) _ _ hgb (hdgb l) (hder l)
  have hint1 : ∀ l, Integrable (fun v : Fin d → ℝ => A j l * (v l * g v)) (stdG d) := fun l =>
    (((G5_int_coord l).abs.mul_const (1 / E)).mono'
      (((continuous_apply l).mul hgc).aestronglyMeasurable) (ae_of_all _ fun v => by
        show |v l * g v| ≤ _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hgb v) (abs_nonneg _))).const_mul _
  have hint2 : ∀ l, Integrable (fun v => A j l * dg l v) (stdG d) := fun l =>
    ((integrable_const (∑ k, |Ss * A k l| * (1 / E ^ 2))).mono' (hdgc l).aestronglyMeasurable
      (ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact hdgb l v)).const_mul _
  calc ∫ v, gradF E u (c0 + Ss • A.mulVec v) j * A.mulVec v j ∂stdG d
      = ∫ v, ∑ l, A j l * (v l * g v) ∂stdG d := by
        apply integral_congr_ae; refine ae_of_all _ fun v => ?_
        simp only [g, Matrix.mulVec, dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro l _; ring
    _ = ∑ l, A j l * ∫ v, v l * g v ∂stdG d := by
        rw [integral_finsetSum _ fun l _ => hint1 l]
        apply Finset.sum_congr rfl; intro l _; rw [integral_const_mul]
    _ = ∑ l, ∫ v, A j l * dg l v ∂stdG d := by
        apply Finset.sum_congr rfl; intro l _; rw [hibp l, integral_const_mul]
    _ = ∫ v, ∑ l, A j l * dg l v ∂stdG d := (integral_finsetSum _ fun l _ => hint2 l).symm
    _ = Ss * ∫ v, ∑ k, (A * A.transpose) j k * hessF E u (c0 + Ss • A.mulVec v) j k ∂stdG d := by
        rw [← integral_const_mul]
        apply integral_congr_ae; refine ae_of_all _ fun v => ?_
        simp only [dg, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro l _
        ring
lemma G5_cont_orthF {d : ℕ} (ε : ℝ) (u : Fin d → ℝ) : Continuous (orthF ε u) := by
  unfold orthF prodPhi zv
  exact continuous_finsetProd _ fun j _ =>
    continuous_Phi.comp (by fun_prop)
lemma G5_cont_xmap {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (c1 c2 : ℝ) :
    Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) => c1 • p.1 + c2 • A.mulVec p.2 :=
  (continuous_fst.const_smul c1).add ((continuous_const.matrix_mulVec continuous_snd).const_smul c2)
lemma G5_term_bound (g gz w a S1 Ss E E0 b k1 k2 : ℝ) (hg : |g| ≤ 1 / E) (hgz : |gz| ≤ 1 / E)
    (hE0 : 0 < E0) (hE : E0 ≤ E) (hS1 : 0 < S1) (hSs : 0 < Ss) (hk1 : 1 / (2 * S1) ≤ k1)
    (hk2 : 1 / (2 * Ss) ≤ k2) (hb : 0 ≤ b) :
    |-(g * w) * (1 / (2 * S1)) + g * a * (1 / (2 * Ss)) + b * gz * (1 / (2 * E))| ≤
      1 / E0 * k1 * |w| + 1 / E0 * k2 * |a| + b / (2 * E0 ^ 2) := by
  have hE' : 0 < E := lt_of_lt_of_le hE0 hE
  have hiE : 1 / E ≤ 1 / E0 := one_div_le_one_div_of_le hE0 hE
  have hgE : |g| ≤ 1 / E0 := hg.trans hiE
  have hgzE : |gz| ≤ 1 / E0 := hgz.trans hiE
  have t1 : |-(g * w) * (1 / (2 * S1))| ≤ 1 / E0 * k1 * |w| := by
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * S1))]
    calc |g| * |w| * (1 / (2 * S1)) ≤ 1 / E0 * |w| * k1 := by gcongr
      _ = _ := by ring
  have t2 : |g * a * (1 / (2 * Ss))| ≤ 1 / E0 * k2 * |a| := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * Ss))]
    calc |g| * |a| * (1 / (2 * Ss)) ≤ 1 / E0 * |a| * k2 := by gcongr
      _ = _ := by ring
  have t3 : |b * gz * (1 / (2 * E))| ≤ b / (2 * E0 ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * E))]
    have h2 : 1 / (2 * E) ≤ 1 / (2 * E0) := one_div_le_one_div_of_le (by positivity) (by linarith)
    calc b * |gz| * (1 / (2 * E)) ≤ b * (1 / E0) * (1 / (2 * E0)) := by gcongr
      _ = b / (2 * E0 ^ 2) := by field_simp
  calc _ ≤ |-(g * w) * (1 / (2 * S1)) + g * a * (1 / (2 * Ss))| + |b * gz * (1 / (2 * E))| :=
        abs_add_le _ _
    _ ≤ |-(g * w) * (1 / (2 * S1))| + |g * a * (1 / (2 * Ss))| + |b * gz * (1 / (2 * E))| := by
        gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith
lemma G5_real_prod_symm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (S : Set (α × β))
    (hS : MeasurableSet S) : (μ.prod ν).real S = ∫ y, μ.real {x | (x, y) ∈ S} ∂ν := by
  rw [← integral_indicator_one hS, integral_prod_symm]
  · apply integral_congr_ae; refine ae_of_all _ fun y => ?_
    show ∫ x, S.indicator 1 (x, y) ∂μ = μ.real ((fun x => (x, y)) ⁻¹' S)
    rw [← integral_indicator_one (measurable_prodMk_right hS)]
    rfl
  · exact (integrable_const (1 : ℝ)).indicator hS
lemma G5_real_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (S : Set (α × β))
    (hS : MeasurableSet S) : (μ.prod ν).real S = ∫ x, ν.real {y | (x, y) ∈ S} ∂μ := by
  rw [← integral_indicator_one hS, integral_prod]
  · apply integral_congr_ae; refine ae_of_all _ fun x => ?_
    show ∫ y, S.indicator 1 (x, y) ∂ν = ν.real (Prod.mk x ⁻¹' S)
    rw [← integral_indicator_one (measurable_prodMk_left hS)]
    rfl
  · exact (integrable_const (1 : ℝ)).indicator hS
lemma G5_meas_set {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {d : ℕ} (f : Fin d → α → ℝ) (hf : ∀ j, Continuous (f j)) (u : Fin d → ℝ) :
    MeasurableSet {p | ∀ j, f j p ≤ u j} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le (hf j).measurable measurable_const
lemma G5_int_mulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    Integrable (fun v : Fin d → ℝ => A.mulVec v j) (stdG d) := by
  have : (fun v : Fin d → ℝ => A.mulVec v j) = fun v => ∑ l, A j l * v l := by
    funext v; simp [Matrix.mulVec, dotProduct]
  rw [this]
  exact integrable_finsetSum _ fun l _ => (G5_int_coord l).const_mul _
lemma G5_tcov_sum {d : ℕ} (b : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (h : Fin d → Fin d → ℝ)
    (j : Fin d) :
    ∑ k, tcov b A j k * h j k = b * h j j + ∑ k, (A * A.transpose) j k * h j k := by
  simp only [tcov, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
lemma G5_integral_core {d : ℕ} (μW : Measure (Fin d → ℝ)) [IsProbabilityMeasure μW]
    (hint : ∀ j, Integrable (fun w : Fin d → ℝ => w j) μW) (b : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (E S1 Ss : ℝ) (hE : 0 < E) (hSs : 0 < Ss) :
    ∫ p, ∑ j, (-(gradF E u (S1 • p.1 + Ss • A.mulVec p.2) j * p.1 j) * (1 / (2 * S1))
      + gradF E u (S1 • p.1 + Ss • A.mulVec p.2) j * A.mulVec p.2 j * (1 / (2 * Ss))
      + b * (gradF E u (S1 • p.1 + Ss • A.mulVec p.2) j * zv E u (S1 • p.1 + Ss • A.mulVec p.2) j)
        * (1 / (2 * E))) ∂(μW.prod (stdG d)) =
    (1 / 2) * ∫ p, ((∑ j, ∑ k, tcov b A j k * hessF E u (S1 • p.1 + Ss • A.mulVec p.2) j k)
      - (1 / S1) * ∑ j, p.1 j * gradF E u (S1 • p.1 + Ss • A.mulVec p.2) j) ∂(μW.prod (stdG d)) := by
  have hxc := G5_cont_xmap A S1 Ss
  have Ih : ∀ j k, Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      hessF E u (S1 • p.1 + Ss • A.mulVec p.2) j k) (μW.prod (stdG d)) := fun j k =>
    (integrable_const (1 / E ^ 2)).mono' ((continuous_hessF E hE u j k).comp hxc).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact G5_abs_hessF_le E hE u _ j k)
  have Iwg : ∀ j, Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      p.1 j * gradF E u (S1 • p.1 + Ss • A.mulVec p.2) j) (μW.prod (stdG d)) := fun j =>
    (((hint j).abs.mul_const (1 / E)).comp_fst (stdG d)).mono'
      (((continuous_apply j).comp continuous_fst).mul
        ((continuous_gradF E hE u j).comp hxc)).aestronglyMeasurable
      (ae_of_all _ fun p => by
        show |p.1 j * gradF E u (S1 • p.1 + Ss • A.mulVec p.2) j| ≤ |p.1 j| * (1 / E)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_gradF_le E hE u _ j) (abs_nonneg _))
  have Iga : ∀ j, Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      gradF E u (S1 • p.1 + Ss • A.mulVec p.2) j * A.mulVec p.2 j) (μW.prod (stdG d)) := fun j =>
    (((G5_int_mulVec A j).abs.const_mul (1 / E)).comp_snd μW).mono'
      (((continuous_gradF E hE u j).comp hxc).mul
        ((continuous_apply j).comp (continuous_const.matrix_mulVec continuous_snd))).aestronglyMeasurable
      (ae_of_all _ fun p => by
        show |gradF E u (S1 • p.1 + Ss • A.mulVec p.2) j * A.mulVec p.2 j| ≤ 1 / E * |A.mulVec p.2 j|
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_gradF_le E hE u _ j) (abs_nonneg _))
  have IMh : ∀ j, Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      ∑ k, (A * A.transpose) j k * hessF E u (S1 • p.1 + Ss • A.mulVec p.2) j k)
      (μW.prod (stdG d)) := fun j =>
    integrable_finsetSum _ fun k _ => (Ih j k).const_mul _
  have Ipsi : ∀ j, Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      ∑ k, tcov b A j k * hessF E u (S1 • p.1 + Ss • A.mulVec p.2) j k
        - (1 / S1) * (p.1 j * gradF E u (S1 • p.1 + Ss • A.mulVec p.2) j)) (μW.prod (stdG d)) :=
    fun j => (integrable_finsetSum _ fun k _ => (Ih j k).const_mul _).sub ((Iwg j).const_mul _)
  have IR : ∀ j, Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      (1 / (2 * Ss)) * (gradF E u (S1 • p.1 + Ss • A.mulVec p.2) j * A.mulVec p.2 j)
        - (1 / 2) * ∑ k, (A * A.transpose) j k * hessF E u (S1 • p.1 + Ss • A.mulVec p.2) j k)
      (μW.prod (stdG d)) :=
    fun j => ((Iga j).const_mul _).sub ((IMh j).const_mul _)
  have hibp : ∀ j, ∫ p, gradF E u (S1 • p.1 + Ss • A.mulVec p.2) j * A.mulVec p.2 j
      ∂(μW.prod (stdG d)) = Ss * ∫ p, ∑ k, (A * A.transpose) j k *
        hessF E u (S1 • p.1 + Ss • A.mulVec p.2) j k ∂(μW.prod (stdG d)) := fun j => by
    rw [integral_prod _ (Iga j), integral_prod _ (IMh j), ← integral_const_mul]
    congr 1; funext w
    exact G5_ibp_lin E hE u (S1 • w) Ss A j
  have hR : ∀ j, ∫ p, ((1 / (2 * Ss)) * (gradF E u (S1 • p.1 + Ss • A.mulVec p.2) j * A.mulVec p.2 j)
        - (1 / 2) * ∑ k, (A * A.transpose) j k * hessF E u (S1 • p.1 + Ss • A.mulVec p.2) j k)
      ∂(μW.prod (stdG d)) = 0 := fun j => by
    rw [integral_sub ((Iga j).const_mul _) ((IMh j).const_mul _), integral_const_mul,
      integral_const_mul, hibp j]
    field_simp
    ring
  calc _ = ∫ p, ∑ j, ((1 / 2) * (∑ k, tcov b A j k * hessF E u (S1 • p.1 + Ss • A.mulVec p.2) j k
        - (1 / S1) * (p.1 j * gradF E u (S1 • p.1 + Ss • A.mulVec p.2) j))
        + ((1 / (2 * Ss)) * (gradF E u (S1 • p.1 + Ss • A.mulVec p.2) j * A.mulVec p.2 j)
        - (1 / 2) * ∑ k, (A * A.transpose) j k * hessF E u (S1 • p.1 + Ss • A.mulVec p.2) j k))
        ∂(μW.prod (stdG d)) := by
        congr 1; funext p
        apply Finset.sum_congr rfl; intro j _
        rw [G5_tcov_sum b A (fun j k => hessF E u (S1 • p.1 + Ss • A.mulVec p.2) j k) j,
          G5_hessF_diag]
        ring
    _ = ∑ j, ((1 / 2) * ∫ p, (∑ k, tcov b A j k * hessF E u (S1 • p.1 + Ss • A.mulVec p.2) j k
        - (1 / S1) * (p.1 j * gradF E u (S1 • p.1 + Ss • A.mulVec p.2) j)) ∂(μW.prod (stdG d))) := by
        rw [integral_finsetSum]
        · apply Finset.sum_congr rfl; intro j _
          rw [integral_add ((Ipsi j).const_mul _) (IR j), hR j, integral_const_mul, add_zero]
        · intro j _; exact ((Ipsi j).const_mul _).add (IR j)
    _ = _ := by
        rw [← Finset.mul_sum, ← integral_finsetSum _ fun j _ => Ipsi j]
        congr 2; funext p
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
noncomputable def psiInterp {d : ℕ} (μW : Measure (Fin d → ℝ)) (b : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (s : ℝ) : ℝ :=
  ∫ p, orthF (Real.sqrt (s * b)) u (Real.sqrt (1 - s) • p.1 + Real.sqrt s • A.mulVec p.2)
    ∂(μW.prod (stdG d))
noncomputable def psiDeriv {d : ℕ} (μW : Measure (Fin d → ℝ)) (b : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (s : ℝ) : ℝ :=
  (1 / 2) * ∫ p, ((∑ j, ∑ k, tcov b A j k *
      hessF (Real.sqrt (s * b)) u (Real.sqrt (1 - s) • p.1 + Real.sqrt s • A.mulVec p.2) j k)
    - (1 / Real.sqrt (1 - s)) * ∑ j, p.1 j *
      gradF (Real.sqrt (s * b)) u (Real.sqrt (1 - s) • p.1 + Real.sqrt s • A.mulVec p.2) j)
    ∂(μW.prod (stdG d))
theorem psiInterp_hasDerivAt {d : ℕ} (μW : Measure (Fin d → ℝ)) [IsProbabilityMeasure μW]
    (hint : ∀ j, Integrable (fun w : Fin d → ℝ => w j) μW) (b : ℝ) (hb : 0 < b)
    (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (psiInterp μW b A u) (psiDeriv μW b A u s) s := by
  have hE0 : 0 < Real.sqrt (s / 2 * b) := Real.sqrt_pos.2 (by positivity)
  have hmin : 0 < min s (1 - s) := lt_min hs0 (by linarith)
  have hδ : 0 < min s (1 - s) / 2 := by positivity
  have hball : ∀ s' ∈ Metric.ball s (min s (1 - s) / 2), s / 2 ≤ s' ∧ (1 - s) / 2 ≤ 1 - s' := by
    intro s' hs'
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs'
    have h1 := min_le_left s (1 - s)
    have h2 := min_le_right s (1 - s)
    constructor <;> linarith
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μW.prod (stdG d))
    (F := fun s p => orthF (Real.sqrt (s * b)) u
      (Real.sqrt (1 - s) • p.1 + Real.sqrt s • A.mulVec p.2))
    (F' := fun s p => G5_Fd b A u p.1 p.2 s)
    (bound := fun p => ∑ j, (1 / Real.sqrt (s / 2 * b) * (1 / (2 * Real.sqrt ((1 - s) / 2)))
      * |p.1 j| + 1 / Real.sqrt (s / 2 * b) * (1 / (2 * Real.sqrt (s / 2))) * |A.mulVec p.2 j|
      + b / (2 * Real.sqrt (s / 2 * b) ^ 2)))
    (Metric.ball_mem_nhds s hδ) ?_ ?_ ?_ ?_ ?_ ?_
  · refine hmain.2.congr_deriv ?_
    have hE : 0 < Real.sqrt (s * b) := Real.sqrt_pos.2 (mul_pos hs0 hb)
    unfold psiDeriv G5_Fd
    exact G5_integral_core μW hint b A u _ _ _ hE (Real.sqrt_pos.2 hs0)
  · exact Filter.Eventually.of_forall fun s' =>
      ((G5_cont_orthF _ u).comp (G5_cont_xmap A _ _)).aestronglyMeasurable
  · exact (integrable_const (1 : ℝ)).mono'
      ((G5_cont_orthF _ u).comp (G5_cont_xmap A _ _)).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (orthF_nonneg _ _ _)]; exact orthF_le_one _ _ _)
  · have hE : 0 < Real.sqrt (s * b) := Real.sqrt_pos.2 (mul_pos hs0 hb)
    have hx := G5_cont_xmap A (Real.sqrt (1 - s)) (Real.sqrt s)
    have hg := fun j => (continuous_gradF _ hE u j).comp hx
    have hz : ∀ j, Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        zv (Real.sqrt (s * b)) u (Real.sqrt (1 - s) • p.1 + Real.sqrt s • A.mulVec p.2) j :=
      fun j => by
        unfold zv
        exact (continuous_const.sub ((continuous_apply j).comp hx)).div_const _
    have ha : ∀ j, Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) => A.mulVec p.2 j :=
      fun j => (continuous_apply j).comp (continuous_const.matrix_mulVec continuous_snd)
    have hw : ∀ j, Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 j :=
      fun j => (continuous_apply j).comp continuous_fst
    refine Continuous.aestronglyMeasurable ?_
    unfold G5_Fd
    exact continuous_finsetSum _ fun j _ =>
      (((((hg j).mul (hw j)).neg.mul continuous_const).add
        (((hg j).mul (ha j)).mul continuous_const)).add
        ((continuous_const.mul ((hg j).mul (hz j))).mul continuous_const))
  · refine ae_of_all _ fun p s' hs' => ?_
    obtain ⟨h1, h2⟩ := hball s' hs'
    have hs'0 : 0 < s' := by linarith
    have hs'1 : 0 < 1 - s' := by linarith
    have hE : 0 < Real.sqrt (s' * b) := Real.sqrt_pos.2 (mul_pos hs'0 hb)
    rw [Real.norm_eq_abs]
    unfold G5_Fd
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact G5_term_bound _ _ _ _ _ _ _ _ b _ _ (abs_gradF_le _ hE u _ j)
      (G5_abs_gradF_z_le _ hE u _ j) hE0
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h1 hb.le))
      (Real.sqrt_pos.2 hs'1) (Real.sqrt_pos.2 hs'0)
      (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (by norm_num)))
      (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) (by norm_num))) hb.le
  · exact integrable_finsetSum _ fun j _ =>
      (((((hint j).abs.const_mul _).comp_fst (stdG d))).add
        ((((G5_int_mulVec A j).abs.const_mul _).comp_snd μW))).add (integrable_const _)
  · refine ae_of_all _ fun p s' hs' => ?_
    obtain ⟨h1, h2⟩ := hball s' hs'
    exact G5_hasDerivAt_pt b hb A u p.1 p.2 s' (by linarith) (by linarith)
theorem psiInterp_continuousOn {d : ℕ} (μW : Measure (Fin d → ℝ)) [IsProbabilityMeasure μW]
    (b : ℝ) (hb : 0 < b) (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (t : ℝ) (ht : 0 < t) :
    ContinuousOn (psiInterp μW b A u) (Set.Icc t 1) := by
  unfold psiInterp
  refine continuousOn_of_dominated (bound := fun _ => (1 : ℝ)) (fun s _ => ?_) (fun s _ => ?_)
    (integrable_const _) (ae_of_all _ fun p => ?_)
  · exact ((G5_cont_orthF _ u).comp (G5_cont_xmap A _ _)).aestronglyMeasurable
  · refine ae_of_all _ fun p => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (orthF_nonneg _ _ _)]
    exact orthF_le_one _ _ _
  · have key : (fun s => orthF (Real.sqrt (s * b)) u
        (Real.sqrt (1 - s) • p.1 + Real.sqrt s • A.mulVec p.2)) = fun s => ∏ j,
          Phi ((u j - (Real.sqrt (1 - s) * p.1 j + Real.sqrt s * A.mulVec p.2 j))
            / Real.sqrt (s * b)) := by
      funext s; simp [orthF, prodPhi, zv]
    rw [key]
    refine continuousOn_finsetProd _ fun j _ => continuous_Phi.comp_continuousOn ?_
    refine ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun s hs => ?_
    have : 0 < s * b := mul_pos (lt_of_lt_of_le ht hs.1) hb
    exact (Real.sqrt_pos.2 this).ne'
theorem psiInterp_one {d : ℕ} (μW : Measure (Fin d → ℝ)) [IsProbabilityMeasure μW]
    (b : ℝ) (hb : 0 < b) (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    psiInterp μW b A u 1 = gaussOrth b A u := by
  have hS : MeasurableSet {p : (Fin d → ℝ) × (Fin d → ℝ) |
      ∀ j, Real.sqrt b * p.1 j + (A.mulVec p.2) j ≤ u j} :=
    G5_meas_set (fun j (p : (Fin d → ℝ) × (Fin d → ℝ)) => Real.sqrt b * p.1 j + (A.mulVec p.2) j) (fun j => by fun_prop) u
  calc psiInterp μW b A u 1
      = ∫ p, orthF (Real.sqrt b) u (A.mulVec p.2) ∂(μW.prod (stdG d)) := by
        unfold psiInterp; simp
    _ = ∫ v, orthF (Real.sqrt b) u (A.mulVec v) ∂(stdG d) := by
        rw [integral_fun_snd (fun v => orthF (Real.sqrt b) u (A.mulVec v))]; simp
    _ = ∫ v, (stdG d).real {g | ∀ j, A.mulVec v j + Real.sqrt b * g j ≤ u j} ∂(stdG d) := by
        congr 1; funext v; rw [stdG_orthF _ (Real.sqrt_pos.2 hb)]
    _ = gaussOrth b A u := by
        unfold gaussOrth; rw [G5_real_prod_symm _ _ _ hS]
        congr 1; funext v; congr 1; ext g
        simp only [Set.mem_ofPred_eq]
        exact forall_congr' fun j => by rw [add_comm]
theorem psiInterp_eq {d : ℕ} (μW : Measure (Fin d → ℝ)) [IsProbabilityMeasure μW]
    (b : ℝ) (hb : 0 < b) (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (t : ℝ) (ht0 : 0 < t)
    (ht1 : t ≤ 1) :
    psiInterp μW b A u t = ((μW.prod (stdG d)).prod (stdG d)).real
      {p | ∀ j, Real.sqrt (1 - t) * p.1.1 j + Real.sqrt t * (Real.sqrt b * p.1.2 j + (A.mulVec p.2) j)
        ≤ u j} := by
  have hε : 0 < Real.sqrt (t * b) := Real.sqrt_pos.2 (mul_pos ht0 hb)
  set S' : Set (((Fin d → ℝ) × (Fin d → ℝ)) × (Fin d → ℝ)) := {r | ∀ j, Real.sqrt (1 - t) * r.1.1 j
      + Real.sqrt t * (Real.sqrt b * r.2 j + (A.mulVec r.1.2) j) ≤ u j} with hS'def
  have hS' : MeasurableSet S' := G5_meas_set _ (fun j => by fun_prop) u
  have hp1 := measurePreserving_prodAssoc μW (stdG d) (stdG d)
  have hp2 : MeasurePreserving (Prod.map id Prod.swap) (μW.prod ((stdG d).prod (stdG d)))
      (μW.prod ((stdG d).prod (stdG d))) :=
    (MeasurePreserving.id μW).prod (Measure.measurePreserving_swap)
  have hp3 := MeasurePreserving.symm _ (measurePreserving_prodAssoc μW (stdG d) (stdG d))
  have hp := hp3.comp (hp2.comp hp1)
  have hpre := hp.measureReal_preimage hS'.nullMeasurableSet
  calc psiInterp μW b A u t
      = ∫ p, (stdG d).real {g | ∀ j, (Real.sqrt (1 - t) • p.1 + Real.sqrt t • A.mulVec p.2) j
          + Real.sqrt (t * b) * g j ≤ u j} ∂(μW.prod (stdG d)) := by
        unfold psiInterp; congr 1; funext p; rw [stdG_orthF _ hε]
    _ = ((μW.prod (stdG d)).prod (stdG d)).real S' := by
        rw [G5_real_prod _ _ _ hS']
        congr 1; funext p; congr 1; ext g
        simp only [Set.mem_ofPred_eq, hS'def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine forall_congr' fun j => ?_
        rw [Real.sqrt_mul ht0.le]
        constructor <;> intro h <;> linarith
    _ = _ := by
        rw [← hpre]
        rfl
end OPI
end


