-- Prove2me | Definitions.hex_20.hex_75.Def_HTrap41_U1
-- name    : HTrap41_U1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T15:11:35.902135+00:00
-- url     : https://prove2.me/theorems/2075ea5a-df69-5e6c-8c38-651d4c8fed02
-- title:
--   Gradient-only trapping algorithm for Theorem 4.1: foundations and algorithm
-- statement:
--   Library unit 1 of the proof of Theorem 4.1 (higher-order gradient-only trapping). It defines and verifies: one-dimensional Lagrange interpolation at $m+1$ equispaced nodes (exactness on polynomials, Lebesgue-constant bounds, Lipschitz bounds); the Hölder–Taylor remainder on a line; tensor-product Lagrange models and their error $\\le t_E\\,M\\,W^{m+\\beta}$; deterministic composite quadrature and its randomized control-variate version with a counting form of Hoeffding's inequality; line integration of gradients; the variational-inequality geometry behind Lemma 3.5 and the stationarity conclusions; a round-machine wrapper for `HOTrap.BatchAlg`; and the trapping algorithm itself (trisection, multilevel separator grids, buffered pivot update, terminal tensor model of $\\nabla f$) with its well-formedness lemmas.
-- source:
--   Zhou–Sugiyama–Suzuki, Finding Stationary Points under Higher-Order Smoothness: Trapping Algorithms and First-Order Lower Bounds, arXiv:2610.02791, Section 4 (Theorem 4.1, Algorithms 1–2, Lemma 4.2) and Appendix A

import Mathlib
import Definitions.hex_82.hex_b7.Def_GeomDRSub_cube
import Definitions.hex_fe.hex_3d.Def_HOTrap_BatchAlg_numQueries
import Definitions.hex_ac.hex_62.Def_HOTrap_BatchAlg_run
import Definitions.hex_4f.hex_d4.Def_HOTrap_HolderClass
import Definitions.hex_fb.hex_10.Def_HOTrap_projGrad
namespace HT
open Finset
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
noncomputable def nd (m s : ℕ) : ℝ := if m = 0 then 0 else (s : ℝ) / m
noncomputable def lag (m : ℕ) (s : Fin (m + 1)) (t : ℝ) : ℝ :=
  ∏ r ∈ univ.filter (fun r : Fin (m + 1) => r ≠ s), (t - nd m r) / (nd m s - nd m r)
noncomputable def lagC (m : ℕ) : ℝ := ((m : ℝ) + 1) * (m : ℝ) ^ m
noncomputable def lagD (m : ℕ) : ℝ := ((m : ℝ) + 1) * (m : ℝ) ^ (m + 1)
noncomputable def lagW (m : ℕ) (s : Fin (m + 1)) : ℝ := ∫ t in (0 : ℝ)..1, lag m s t
noncomputable def tmodel {k : ℕ} (m : ℕ) (a w : Fin k → ℝ) (data : (Fin k → Fin (m + 1)) → ℝ)
    (z : Fin k → ℝ) : ℝ :=
  ∑ s : Fin k → Fin (m + 1), data s * ∏ i, lag m (s i) ((z i - a i) / w i)
noncomputable def tnode {k : ℕ} (m : ℕ) (a w : Fin k → ℝ) (s : Fin k → Fin (m + 1)) : Fin k → ℝ :=
  fun i => a i + w i * nd m (s i)
noncomputable def tE (k m : ℕ) : ℝ := (k : ℝ) * lagC m ^ k * (1 + lagC m) / (m.factorial : ℝ)
noncomputable def qnode (m n i : ℕ) (s : Fin (m + 1)) : ℝ := ((i : ℝ) + nd m s) / n
noncomputable def qsamp (n K i c : ℕ) : ℝ := ((i : ℝ) + (c : ℝ) / K) / n
noncomputable def qdet (m n : ℕ) (vals : Fin n → Fin (m + 1) → ℝ) : ℝ :=
  ∑ i, ∑ s, vals i s * lagW m s / n
noncomputable def qpoly (m n : ℕ) (vals : Fin n → Fin (m + 1) → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  ∑ s, vals i s * lag m s ((n : ℝ) * t - i)
noncomputable def qrand (m n K : ℕ) (vals : Fin n → Fin (m + 1) → ℝ) (svals : Fin n → ℝ)
    (u : Fin n → Fin K) : ℝ :=
  qdet m n vals + ∑ i, (svals i - qpoly m n vals i (qsamp n K i (u i))) / n
noncomputable def qD (m n : ℕ) (β M : ℝ) : ℝ :=
  (1 + lagC m) * M * (1 / (n : ℝ)) ^ ((m : ℝ) + β) / (m.factorial : ℝ)
noncomputable def qbias (m n K : ℕ) (β M : ℝ) : ℝ :=
  if m = 0 then M * (1 / ((n : ℝ) * K)) ^ β
  else M * (1 / (n : ℝ)) ^ ((m : ℝ) - 1 + β) *
    (1 / ((m - 1).factorial : ℝ) + lagD m / (m.factorial : ℝ)) / ((n : ℝ) * K)
noncomputable def qdev (m n : ℕ) (β M ϑ : ℝ) : ℝ :=
  qD m n β M * Real.sqrt (2 * Real.log (2 / ϑ) / n)
end HT
namespace HT
open Finset
theorem nd_mem (m : ℕ) (s : Fin (m + 1)) : nd m s ∈ Set.Icc (0 : ℝ) 1 := by
  unfold nd
  split_ifs with hm
  · simp
  · have hmpos : (0 : ℝ) < m := by positivity
    have hs : ((s : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp s.isLt
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hmpos]; exact hs
theorem one_le_lagC (m : ℕ) : 1 ≤ lagC m := by
  unfold lagC
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h1 : (1 : ℝ) ≤ (m : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast hm)
    nlinarith
theorem lagD_nonneg (m : ℕ) : 0 ≤ lagD m := by
  unfold lagD; positivity
theorem lag_continuous (m : ℕ) (s : Fin (m + 1)) : Continuous (lag m s) := by
  unfold lag
  fun_prop
theorem lag_aux_card (m : ℕ) (s : Fin (m + 1)) :
    (univ.filter (fun r : Fin (m + 1) => r ≠ s)).card = m := by
  rw [Finset.filter_ne', card_erase_of_mem (mem_univ _)]; simp
theorem lag_aux_div_le (m : ℕ) (s r : Fin (m + 1)) (hrs : r ≠ s) (x : ℝ) :
    |x / (nd m s - nd m r)| ≤ m * |x| := by
  have hm : m ≠ 0 := by
    rintro rfl; exact hrs (Fin.ext (by have := r.isLt; have := s.isLt; omega))
  have hmpos : (0 : ℝ) < m := by positivity
  have h1 : (1 : ℝ) ≤ |((s : ℕ) : ℝ) - ((r : ℕ) : ℝ)| := by
    have hne : ((s : ℕ) : ℤ) ≠ ((r : ℕ) : ℤ) := by
      intro h; exact hrs (Fin.ext (by omega))
    have : (1 : ℤ) ≤ |((s : ℕ) : ℤ) - ((r : ℕ) : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne)
    have h2 : ((|((s : ℕ) : ℤ) - ((r : ℕ) : ℤ)| : ℤ) : ℝ) = |((s : ℕ) : ℝ) - ((r : ℕ) : ℝ)| := by
      push_cast; rfl
    rw [← h2]; exact_mod_cast this
  have hd : nd m s - nd m r = (((s : ℕ) : ℝ) - ((r : ℕ) : ℝ)) / m := by
    simp only [nd, hm, if_false]; ring
  rw [hd, abs_div, abs_div, abs_of_pos hmpos, div_div_eq_mul_div,
    div_le_iff₀ (lt_of_lt_of_le one_pos h1)]
  nlinarith [mul_nonneg (mul_nonneg hmpos.le (abs_nonneg x)) (sub_nonneg.2 h1)]
theorem lag_aux_factor_le (m : ℕ) (s r : Fin (m + 1)) (hrs : r ≠ s) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : |(t - nd m r) / (nd m s - nd m r)| ≤ m := by
  have h := lag_aux_div_le m s r hrs (t - nd m r)
  have hr := nd_mem m r
  have : |t - nd m r| ≤ 1 := by
    rw [abs_sub_le_iff]; constructor <;> linarith [ht.1, ht.2, hr.1, hr.2]
  calc _ ≤ _ := h
    _ ≤ (m : ℝ) * 1 := by gcongr
    _ = m := mul_one _
theorem lag_abs_le (m : ℕ) (s : Fin (m + 1)) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |lag m s t| ≤ (m : ℝ) ^ m := by
  unfold lag
  rw [abs_prod]
  calc _ ≤ ∏ r ∈ univ.filter (fun r : Fin (m + 1) => r ≠ s), (m : ℝ) :=
        prod_le_prod (fun _ _ => abs_nonneg _)
          (fun r hr => lag_aux_factor_le m s r (mem_filter.mp hr).2 t ht)
    _ = _ := by rw [prod_const, lag_aux_card]
theorem lag_sum_abs_le (m : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ s, |lag m s t| ≤ lagC m := by
  calc _ ≤ ∑ _s : Fin (m + 1), (m : ℝ) ^ m := sum_le_sum (fun s _ => lag_abs_le m s t ht)
    _ = lagC m := by simp [lagC]
theorem lag_aux_eq_basis (m : ℕ) (s : Fin (m + 1)) (t : ℝ) :
    lag m s t = (Lagrange.basis univ (fun r : Fin (m + 1) => nd m r) s).eval t := by
  unfold lag
  rw [Lagrange.basis, Polynomial.eval_prod, Finset.filter_ne']
  refine prod_congr rfl (fun r _ => ?_)
  simp [Lagrange.basisDivisor, div_eq_inv_mul]
theorem lag_aux_inj (m : ℕ) : Set.InjOn (fun r : Fin (m + 1) => nd m r) ((univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))) := by
  intro r _ s _ h
  by_contra hrs
  have hm : m ≠ 0 := by
    rintro rfl; exact hrs (Fin.ext (by have := r.isLt; have := s.isLt; omega))
  have hmpos : (0 : ℝ) < m := by positivity
  simp only [nd, hm, if_false] at h
  rw [div_left_inj' hmpos.ne'] at h
  exact hrs (Fin.ext (by exact_mod_cast h))
theorem lag_exact (m : ℕ) (P : Polynomial ℝ) (hP : P.natDegree ≤ m) (t : ℝ) :
    ∑ s : Fin (m + 1), P.eval (nd m s) * lag m s t = P.eval t := by
  have hdeg : P.degree < (univ : Finset (Fin (m + 1))).card := by
    refine (Polynomial.degree_le_of_natDegree_le hP).trans_lt ?_
    simp only [card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_self m
  have h := Lagrange.eq_interpolate (lag_aux_inj m) hdeg
  conv_rhs => rw [h]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine sum_congr rfl (fun s _ => ?_)
  rw [Polynomial.eval_mul, Polynomial.eval_C, lag_aux_eq_basis]
theorem lag_sum_one (m : ℕ) (t : ℝ) : ∑ s : Fin (m + 1), lag m s t = 1 := by
  have := lag_exact m 1 (by simp) t
  simpa using this
theorem lag_aux_prod_sub_le {ι : Type*} (S : Finset ι) (a b : ι → ℝ) (K δ : ℝ) (hK : 0 ≤ K)
    (hδ : 0 ≤ δ) (ha : ∀ i ∈ S, |a i| ≤ K) (hb : ∀ i ∈ S, |b i| ≤ K)
    (hab : ∀ i ∈ S, |a i - b i| ≤ K * δ) :
    |∏ i ∈ S, a i - ∏ i ∈ S, b i| ≤ S.card * K ^ S.card * δ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [prod_insert hj, prod_insert hj, card_insert_of_notMem hj]
    have ih' := ih (fun i hi => ha i (mem_insert_of_mem hi)) (fun i hi => hb i (mem_insert_of_mem hi))
      (fun i hi => hab i (mem_insert_of_mem hi))
    have hbS : |∏ i ∈ S, b i| ≤ K ^ S.card := by
      rw [abs_prod]
      calc _ ≤ ∏ _i ∈ S, K :=
            prod_le_prod (fun _ _ => abs_nonneg _) (fun i hi => hb i (mem_insert_of_mem hi))
        _ = _ := prod_const _
    have haj := ha j (mem_insert_self _ _)
    have habj := hab j (mem_insert_self _ _)
    have e : a j * ∏ i ∈ S, a i - b j * ∏ i ∈ S, b i
        = a j * (∏ i ∈ S, a i - ∏ i ∈ S, b i) + (a j - b j) * ∏ i ∈ S, b i := by ring
    rw [e]
    calc _ ≤ |a j| * |∏ i ∈ S, a i - ∏ i ∈ S, b i| + |a j - b j| * |∏ i ∈ S, b i| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ K * (S.card * K ^ S.card * δ) + K * δ * K ^ S.card := by
          apply add_le_add
          · exact mul_le_mul haj ih' (abs_nonneg _) hK
          · exact mul_le_mul habj hbS (abs_nonneg _) (by positivity)
      _ = _ := by push_cast; ring
theorem lag_aux_sub_le (m : ℕ) (s : Fin (m + 1)) (t t' : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (ht' : t' ∈ Set.Icc (0 : ℝ) 1) :
    |lag m s t - lag m s t'| ≤ (m : ℝ) ^ (m + 1) * |t - t'| := by
  unfold lag
  have h := lag_aux_prod_sub_le (univ.filter (fun r : Fin (m + 1) => r ≠ s))
    (fun r => (t - nd m r) / (nd m s - nd m r)) (fun r => (t' - nd m r) / (nd m s - nd m r))
    m |t - t'| (by positivity) (abs_nonneg _)
    (fun r hr => lag_aux_factor_le m s r (mem_filter.mp hr).2 t ht)
    (fun r hr => lag_aux_factor_le m s r (mem_filter.mp hr).2 t' ht')
    (fun r hr => by
      have := lag_aux_div_le m s r (mem_filter.mp hr).2 (t - t')
      rw [← sub_div]; convert this using 3; ring)
  rw [lag_aux_card] at h
  calc _ ≤ _ := h
    _ = _ := by ring
theorem lag_lipschitz (m : ℕ) (c : Fin (m + 1) → ℝ) (C : ℝ) (hc : ∀ s, |c s| ≤ C) (t t' : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (ht' : t' ∈ Set.Icc (0 : ℝ) 1) :
    |∑ s, c s * lag m s t - ∑ s, c s * lag m s t'| ≤ lagD m * C * |t - t'| := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hc 0)
  rw [← sum_sub_distrib]
  calc _ ≤ ∑ s, |c s * lag m s t - c s * lag m s t'| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Fin (m + 1), C * ((m : ℝ) ^ (m + 1) * |t - t'|) := by
        refine sum_le_sum (fun s _ => ?_)
        rw [← mul_sub, abs_mul]
        exact mul_le_mul (hc s) (lag_aux_sub_le m s t t' ht ht') (abs_nonneg _) hC
    _ = _ := by simp [lagD]; ring
end HT
namespace HT
open Finset
theorem taylor_holder (m : ℕ) (β M : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hM : 0 ≤ M) (h : ℝ → ℝ)
    (hh : ContDiff ℝ m h) (a t : ℝ)
    (hH : ∀ x ∈ Set.uIcc a t, |iteratedDeriv m h x - iteratedDeriv m h a| ≤ M * |x - a| ^ β) :
    |h t - ∑ k ∈ range (m + 1), iteratedDeriv k h a * (t - a) ^ k / (k.factorial : ℝ)| ≤
      M * |t - a| ^ ((m : ℝ) + β) / (m.factorial : ℝ) := by
  by_cases hta : t = a
  · subst hta
    have : ∑ k ∈ range (m + 1), iteratedDeriv k h t * (t - t) ^ k / (k.factorial : ℝ) = h t := by
      rw [sum_range_succ']
      simp
    rw [this, sub_self, abs_zero]
    positivity
  have hne : a ≠ t := fun e => hta e.symm
  have hpos : 0 < |t - a| := abs_pos.2 (sub_ne_zero.2 hta)
  cases m with
  | zero =>
    have := hH t Set.right_mem_uIcc
    simpa using this
  | succ n =>
    have hf : ContDiffOn ℝ (n + 1) h (Set.uIcc a t) := by
      have := hh.contDiffOn (s := Set.uIcc a t)
      exact_mod_cast this
    obtain ⟨ξ, hξ, heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hf
    have hu : UniqueDiffOn ℝ (Set.uIcc a t) := uniqueDiffOn_uIcc hne
    have htay : taylorWithinEval h n (Set.uIcc a t) a t =
        ∑ k ∈ range (n + 1), iteratedDeriv k h a * (t - a) ^ k / (k.factorial : ℝ) := by
      rw [taylor_within_apply]
      refine sum_congr rfl (fun k hk => ?_)
      have hk' : k ≤ n + 1 := by have := mem_range.mp hk; omega
      rw [iteratedDerivWithin_eq_iteratedDeriv hu
        (hh.contDiffAt.of_le (by exact_mod_cast hk')) Set.left_mem_uIcc, smul_eq_mul]
      ring
    rw [htay] at heq
    have hξ' : ξ ∈ Set.uIcc a t := Set.uIoo_subset_uIcc_self hξ
    have hξa : |ξ - a| ≤ |t - a| := Set.abs_sub_left_of_mem_uIcc hξ'
    have key : h t - ∑ k ∈ range (n + 1 + 1), iteratedDeriv k h a * (t - a) ^ k / (k.factorial : ℝ)
        = (iteratedDeriv (n + 1) h ξ - iteratedDeriv (n + 1) h a) * (t - a) ^ (n + 1)
          / ((n + 1).factorial : ℝ) := by
      rw [sum_range_succ, ← sub_sub, heq]; ring
    rw [key, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    have hfac : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
    rw [div_le_div_iff_of_pos_right hfac]
    have e : |t - a| ^ (((n + 1 : ℕ) : ℝ) + β) = |t - a| ^ β * |t - a| ^ (n + 1) := by
      rw [Real.rpow_add hpos, Real.rpow_natCast, mul_comm]
    rw [e, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc _ ≤ M * |ξ - a| ^ β := hH ξ hξ'
      _ ≤ M * |t - a| ^ β := by
        gcongr
theorem interp_err (m : ℕ) (β M : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hM : 0 ≤ M) (h : ℝ → ℝ)
    (hh : ContDiff ℝ m h) (a w : ℝ) (hw : 0 < w)
    (hH : ∀ x ∈ Set.Icc a (a + w), ∀ y ∈ Set.Icc a (a + w),
      |iteratedDeriv m h x - iteratedDeriv m h y| ≤ M * |x - y| ^ β)
    (t : ℝ) (ht : t ∈ Set.Icc a (a + w)) :
    |∑ s : Fin (m + 1), h (a + w * nd m s) * lag m s ((t - a) / w) - h t| ≤
      (1 + lagC m) * M * w ^ ((m : ℝ) + β) / (m.factorial : ℝ) := by
  set T : ℝ → ℝ := fun x => ∑ k ∈ range (m + 1), iteratedDeriv k h a * (x - a) ^ k /
    (k.factorial : ℝ) with hT
  set B : ℝ := M * w ^ ((m : ℝ) + β) / (m.factorial : ℝ) with hB
  have hB0 : 0 ≤ B := by positivity
  have hbd : ∀ x ∈ Set.Icc a (a + w), |h x - T x| ≤ B := by
    intro x hx
    have ha : a ∈ Set.Icc a (a + w) := ⟨le_rfl, by linarith⟩
    have h1 := taylor_holder m β M hβ0 hβ1 hM h hh a x (fun y hy => by
      rw [Set.uIcc_of_le hx.1] at hy
      exact hH y ⟨hy.1, hy.2.trans hx.2⟩ a ha)
    refine h1.trans ?_
    rw [hB]
    have hxa : |x - a| ≤ w := by
      rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
    gcongr
  set P : Polynomial ℝ := ∑ k ∈ range (m + 1),
    Polynomial.C (iteratedDeriv k h a / (k.factorial : ℝ) * w ^ k) * Polynomial.X ^ k with hP
  have hPdeg : P.natDegree ≤ m := by
    rw [hP]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun k hk => ?_)
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have := mem_range.mp hk; omega
  have hPeval : ∀ τ, P.eval τ = T (a + w * τ) := by
    intro τ
    rw [hP, Polynomial.eval_finsetSum, hT]
    refine sum_congr rfl (fun k _ => ?_)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      add_sub_cancel_left, mul_pow]
    ring
  have hex := lag_exact m P hPdeg ((t - a) / w)
  simp only [hPeval] at hex
  have hτ : a + w * ((t - a) / w) = t := by field_simp; ring
  rw [hτ] at hex
  have hτmem : (t - a) / w ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (by linarith [ht.1]) hw.le
    · rw [div_le_one hw]; linarith [ht.2]
  have hnode : ∀ s : Fin (m + 1), a + w * nd m s ∈ Set.Icc a (a + w) := by
    intro s
    have := nd_mem m s
    constructor
    · nlinarith [this.1]
    · nlinarith [this.2]
  have split : ∑ s : Fin (m + 1), h (a + w * nd m s) * lag m s ((t - a) / w) - h t =
      ∑ s : Fin (m + 1), (h (a + w * nd m s) - T (a + w * nd m s)) * lag m s ((t - a) / w)
        + (T t - h t) := by
    rw [← hex, sub_eq_add_neg, sub_eq_add_neg]
    simp only [sub_mul, sum_sub_distrib]
    ring
  rw [split]
  have hL := lag_sum_abs_le m ((t - a) / w) hτmem
  calc _ ≤ |∑ s : Fin (m + 1), (h (a + w * nd m s) - T (a + w * nd m s)) * lag m s ((t - a) / w)|
        + |T t - h t| := abs_add_le _ _
    _ ≤ ∑ s : Fin (m + 1), B * |lag m s ((t - a) / w)| + B := by
        apply add_le_add
        · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun s _ => ?_))
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hbd _ (hnode s)) (abs_nonneg _)
        · rw [abs_sub_comm]; exact hbd t ht
    _ = B * ∑ s : Fin (m + 1), |lag m s ((t - a) / w)| + B := by rw [mul_sum]
    _ ≤ B * lagC m + B := by gcongr
    _ = _ := by rw [hB]; ring
end HT
namespace HT
open Finset
theorem tmodel_sub {k : ℕ} (m : ℕ) (a w : Fin k → ℝ) (d1 d2 : (Fin k → Fin (m + 1)) → ℝ)
    (z : Fin k → ℝ) :
    tmodel m a w (fun s => d1 s - d2 s) z = tmodel m a w d1 z - tmodel m a w d2 z := by
  unfold tmodel
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring
theorem tmodel_stab {k : ℕ} (m : ℕ) (a w : Fin k → ℝ) (hw : ∀ i, 0 < w i)
    (data : (Fin k → Fin (m + 1)) → ℝ) (C : ℝ) (hC : ∀ s, |data s| ≤ C) (z : Fin k → ℝ)
    (hz : ∀ i, a i ≤ z i ∧ z i ≤ a i + w i) :
    |tmodel m a w data z| ≤ lagC m ^ k * C := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC fun _ => 0)
  have hτ : ∀ i, (z i - a i) / w i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    have := hw i; have := hz i
    constructor
    · exact div_nonneg (by linarith) (hw i).le
    · rw [div_le_one (hw i)]; linarith
  unfold tmodel
  calc |∑ s : Fin k → Fin (m + 1), data s * ∏ i, lag m (s i) ((z i - a i) / w i)|
      ≤ ∑ s : Fin k → Fin (m + 1), |data s * ∏ i, lag m (s i) ((z i - a i) / w i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : Fin k → Fin (m + 1), C * ∏ i, |lag m (s i) ((z i - a i) / w i)| := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [abs_mul, Finset.abs_prod]
        exact mul_le_mul_of_nonneg_right (hC s) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    _ = C * ∏ i, ∑ j : Fin (m + 1), |lag m j ((z i - a i) / w i)| := by
        rw [← Finset.mul_sum, Fintype.prod_sum (fun i j => |lag m j ((z i - a i) / w i)|)]
    _ ≤ C * ∏ _i : Fin k, lagC m := by
        refine mul_le_mul_of_nonneg_left ?_ hC0
        exact Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (fun i _ => lag_sum_abs_le m _ (hτ i))
    _ = lagC m ^ k * C := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
theorem tensor_sum_cons {k : ℕ} {β : Type*} [Fintype β] (g : (Fin (k + 1) → β) → ℝ) :
    ∑ s, g s = ∑ s0 : β, ∑ t : Fin k → β, g (Fin.cons s0 t) := by
  rw [← (Fin.consEquiv fun _ => β).sum_comp, Fintype.sum_prod_type]
  rfl
theorem tensor_tmodel_succ {k : ℕ} (m : ℕ) (a w : Fin (k + 1) → ℝ)
    (data : (Fin (k + 1) → Fin (m + 1)) → ℝ) (z : Fin (k + 1) → ℝ) :
    tmodel m a w data z = ∑ s0 : Fin (m + 1), lag m s0 ((z 0 - a 0) / w 0) *
      tmodel m (Fin.tail a) (Fin.tail w) (fun t => data (Fin.cons s0 t)) (Fin.tail z) := by
  unfold tmodel
  rw [tensor_sum_cons]
  refine Finset.sum_congr rfl fun s0 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
  ring
theorem tensor_tnode_cons {k : ℕ} (m : ℕ) (a w : Fin (k + 1) → ℝ) (s0 : Fin (m + 1))
    (t : Fin k → Fin (m + 1)) :
    tnode m a w (Fin.cons s0 t) =
      Fin.cons (a 0 + w 0 * nd m s0) (tnode m (Fin.tail a) (Fin.tail w) t) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [tnode]
  · simp [tnode, Fin.tail]
theorem tensor_err_aux (m : ℕ) (β M W : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hM : 0 ≤ M) :
    ∀ (k : ℕ) (a w : Fin k → ℝ) (hw : ∀ i, 0 < w i) (hW : ∀ i, w i ≤ W) (F : (Fin k → ℝ) → ℝ)
    (hF : ∀ (i : Fin k) (z : Fin k → ℝ), ContDiff ℝ m (fun s => F (Function.update z i s)) ∧
      ∀ x y, |iteratedDeriv m (fun s => F (Function.update z i s)) x -
        iteratedDeriv m (fun s => F (Function.update z i s)) y| ≤ M * |x - y| ^ β)
    (z : Fin k → ℝ) (hz : ∀ i, a i ≤ z i ∧ z i ≤ a i + w i),
    |tmodel m a w (fun s => F (tnode m a w s)) z - F z| ≤
      (∑ i ∈ range k, lagC m ^ i) *
        ((1 + lagC m) * M * W ^ ((m : ℝ) + β) / (m.factorial : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro a w hw hW F hF z hz
    simp [tmodel]
    rw [sub_eq_zero]; exact congrArg F (Subsingleton.elim _ _)
  | succ k ih =>
    intro a w hw hW F hF z hz
    set D := (1 + lagC m) * M * W ^ ((m : ℝ) + β) / (m.factorial : ℝ) with hD
    have hW0 : 0 < W := lt_of_lt_of_le (hw 0) (hW 0)
    have hL1 := one_le_lagC m
    have hD0 : 0 ≤ D := by
      rw [hD]
      have := Real.rpow_nonneg hW0.le ((m : ℝ) + β)
      have : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
      positivity
    have hS0 : 0 ≤ ∑ i ∈ range k, lagC m ^ i :=
      Finset.sum_nonneg fun i _ => pow_nonneg (by linarith) i
    have hτ : (z 0 - a 0) / w 0 ∈ Set.Icc (0 : ℝ) 1 := by
      have := hw 0; have := hz 0
      constructor
      · exact div_nonneg (by linarith) (hw 0).le
      · rw [div_le_one (hw 0)]; linarith
    let c : Fin (m + 1) → ℝ := fun s0 => a 0 + w 0 * nd m s0
    let G : Fin (m + 1) → (Fin k → ℝ) → ℝ := fun s0 y => F (Fin.cons (c s0) y)
    have hslice : ∀ s0, |tmodel m (Fin.tail a) (Fin.tail w)
        (fun t => G s0 (tnode m (Fin.tail a) (Fin.tail w) t)) (Fin.tail z) - G s0 (Fin.tail z)|
        ≤ (∑ i ∈ range k, lagC m ^ i) * D := by
      intro s0
      refine ih (Fin.tail a) (Fin.tail w) (fun i => hw i.succ) (fun i => hW i.succ) (G s0) ?_
        (Fin.tail z) (fun i => hz i.succ)
      intro i y
      have hfun : (fun s => G s0 (Function.update y i s)) =
          (fun s => F (Function.update (Fin.cons (c s0) y : Fin (k + 1) → ℝ) i.succ s)) := by
        funext s
        simp only [G, Fin.cons_update]
      rw [hfun]
      exact hF i.succ _
    have hdecomp : tmodel m a w (fun s => F (tnode m a w s)) z =
        ∑ s0 : Fin (m + 1), lag m s0 ((z 0 - a 0) / w 0) *
          tmodel m (Fin.tail a) (Fin.tail w)
            (fun t => G s0 (tnode m (Fin.tail a) (Fin.tail w) t)) (Fin.tail z) := by
      rw [tensor_tmodel_succ]
      refine Finset.sum_congr rfl fun s0 _ => ?_
      simp only [tensor_tnode_cons, G, c]
    let h : ℝ → ℝ := fun s => F (Function.update z 0 s)
    have hupd : ∀ s, Function.update z 0 s = Fin.cons s (Fin.tail z) := by
      intro s
      conv_lhs => rw [← Fin.cons_self_tail z]
      rw [Fin.update_cons_zero]
    have h1d : |∑ s0 : Fin (m + 1), h (a 0 + w 0 * nd m s0) * lag m s0 ((z 0 - a 0) / w 0) - h (z 0)|
        ≤ (1 + lagC m) * M * w 0 ^ ((m : ℝ) + β) / (m.factorial : ℝ) := by
      refine interp_err m β M hβ0 hβ1 hM h (hF 0 z).1 (a 0) (w 0) (hw 0) ?_ (z 0) ⟨(hz 0).1, (hz 0).2⟩
      intro x _ y _
      exact (hF 0 z).2 x y
    have hwW : (1 + lagC m) * M * w 0 ^ ((m : ℝ) + β) / (m.factorial : ℝ) ≤ D := by
      rw [hD]
      have hp : w 0 ^ ((m : ℝ) + β) ≤ W ^ ((m : ℝ) + β) :=
        Real.rpow_le_rpow (hw 0).le (hW 0) (by positivity)
      have : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
      gcongr
    have hhz : h (z 0) = F z := by simp [h]
    have hhc : ∀ s0 : Fin (m + 1), h (a 0 + w 0 * nd m s0) = G s0 (Fin.tail z) := by
      intro s0; simp only [h, G, c, hupd]
    rw [hhz] at h1d
    simp only [hhc] at h1d
    rw [hdecomp]
    set T : Fin (m + 1) → ℝ := fun s0 => tmodel m (Fin.tail a) (Fin.tail w)
      (fun t => G s0 (tnode m (Fin.tail a) (Fin.tail w) t)) (Fin.tail z) with hT
    have hsplit : ∑ s0, lag m s0 ((z 0 - a 0) / w 0) * T s0 - F z =
        ∑ s0, lag m s0 ((z 0 - a 0) / w 0) * (T s0 - G s0 (Fin.tail z)) +
        (∑ s0, G s0 (Fin.tail z) * lag m s0 ((z 0 - a 0) / w 0) - F z) := by
      rw [← sub_eq_zero]
      simp only [mul_sub, Finset.sum_sub_distrib]
      have : ∑ s0, G s0 (Fin.tail z) * lag m s0 ((z 0 - a 0) / w 0) =
          ∑ s0, lag m s0 ((z 0 - a 0) / w 0) * G s0 (Fin.tail z) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [this]; ring
    rw [hsplit]
    have hA : |∑ s0, lag m s0 ((z 0 - a 0) / w 0) * (T s0 - G s0 (Fin.tail z))| ≤
        lagC m * ((∑ i ∈ range k, lagC m ^ i) * D) := by
      calc _ ≤ ∑ s0, |lag m s0 ((z 0 - a 0) / w 0) * (T s0 - G s0 (Fin.tail z))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s0, |lag m s0 ((z 0 - a 0) / w 0)| * ((∑ i ∈ range k, lagC m ^ i) * D) := by
            refine Finset.sum_le_sum fun s0 _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hslice s0) (abs_nonneg _)
        _ = (∑ s0, |lag m s0 ((z 0 - a 0) / w 0)|) * ((∑ i ∈ range k, lagC m ^ i) * D) := by
            rw [← Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (lag_sum_abs_le m _ hτ) (mul_nonneg hS0 hD0)
    have hgeo : (∑ i ∈ range (k + 1), lagC m ^ i) = lagC m * (∑ i ∈ range k, lagC m ^ i) + 1 := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp [pow_succ, mul_comm]
    rw [hgeo]
    calc _ ≤ |∑ s0, lag m s0 ((z 0 - a 0) / w 0) * (T s0 - G s0 (Fin.tail z))| +
          |∑ s0, G s0 (Fin.tail z) * lag m s0 ((z 0 - a 0) / w 0) - F z| := abs_add_le _ _
      _ ≤ lagC m * ((∑ i ∈ range k, lagC m ^ i) * D) + D := add_le_add hA (h1d.trans hwW)
      _ = _ := by ring
theorem tmodel_err {k : ℕ} (m : ℕ) (β M W : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hM : 0 ≤ M)
    (a w : Fin k → ℝ) (hw : ∀ i, 0 < w i) (hW : ∀ i, w i ≤ W) (F : (Fin k → ℝ) → ℝ)
    (hF : ∀ (i : Fin k) (z : Fin k → ℝ), ContDiff ℝ m (fun s => F (Function.update z i s)) ∧
      ∀ x y, |iteratedDeriv m (fun s => F (Function.update z i s)) x -
        iteratedDeriv m (fun s => F (Function.update z i s)) y| ≤ M * |x - y| ^ β)
    (z : Fin k → ℝ) (hz : ∀ i, a i ≤ z i ∧ z i ≤ a i + w i) :
    |tmodel m a w (fun s => F (tnode m a w s)) z - F z| ≤ tE k m * M * W ^ ((m : ℝ) + β) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp [tmodel, tE]
    rw [sub_eq_zero]; exact congrArg F (Subsingleton.elim _ _)
  have hW0 : 0 < W := lt_of_lt_of_le (hw ⟨0, hk⟩) (hW ⟨0, hk⟩)
  have hL1 := one_le_lagC m
  have hmain := tensor_err_aux m β M W hβ0 hβ1 hM k a w hw hW F hF z hz
  refine hmain.trans ?_
  have hgeo : ∑ i ∈ range k, lagC m ^ i ≤ (k : ℝ) * lagC m ^ k := by
    calc ∑ i ∈ range k, lagC m ^ i ≤ ∑ _i ∈ range k, lagC m ^ k :=
          Finset.sum_le_sum fun i hi =>
            pow_le_pow_right₀ hL1 (Finset.mem_range.mp hi).le
      _ = (k : ℝ) * lagC m ^ k := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hD0 : 0 ≤ (1 + lagC m) * M * W ^ ((m : ℝ) + β) / (m.factorial : ℝ) := by
    have := Real.rpow_nonneg hW0.le ((m : ℝ) + β)
    have : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    have : 0 ≤ 1 + lagC m := by linarith
    positivity
  calc (∑ i ∈ range k, lagC m ^ i) * ((1 + lagC m) * M * W ^ ((m : ℝ) + β) / (m.factorial : ℝ))
      ≤ ((k : ℝ) * lagC m ^ k) * ((1 + lagC m) * M * W ^ ((m : ℝ) + β) / (m.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hgeo hD0
    _ = tE k m * M * W ^ ((m : ℝ) + β) := by unfold tE; ring
end HT
namespace HT
open Finset MeasureTheory ProbabilityTheory
theorem quad_card_eq (n K : ℕ) (hK : 0 < K) (S : Finset (Fin n → Fin K)) :
    have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    (MeasureTheory.Measure.pi (fun _ : Fin n => (PMF.uniformOfFintype (Fin K)).toMeasure)).real (S : Set _)
      = (S.card : ℝ) / (K : ℝ) ^ n := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  set μ := MeasureTheory.Measure.pi (fun _ : Fin n => (PMF.uniformOfFintype (Fin K)).toMeasure)
  have hsing : ∀ u : Fin n → Fin K, μ {u} = ((K : ENNReal) ^ n)⁻¹ := by
    intro u
    have : ({u} : Set (Fin n → Fin K)) = Set.univ.pi (fun i => {u i}) := by
      ext v; simp [funext_iff]
    rw [this, MeasureTheory.Measure.pi_pi]
    simp [PMF.uniformOfFintype_apply, ENNReal.inv_pow]
  show μ.real (S : Set _) = _
  rw [measureReal_def, ← sum_measure_singleton]
  simp only [hsing, Finset.sum_const, nsmul_eq_mul]
  rw [ENNReal.toReal_mul]
  simp [div_eq_mul_inv]
theorem quad_hoeff (n K : ℕ) (hK : 0 < K) (f : Fin n → Fin K → ℝ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ i c, |f i c| ≤ B) (ε : ℝ) (hε : 0 ≤ ε) :
    ((univ.filter (fun u : Fin n → Fin K =>
        ε < |∑ i, f i (u i) - ∑ i, (∑ c, f i c) / K|)).card : ℝ)
      ≤ 2 * Real.exp (-ε ^ 2 / (2 * (n * B ^ 2))) * (K : ℝ) ^ n := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  set ν := (PMF.uniformOfFintype (Fin K)).toMeasure with hν
  set μ := MeasureTheory.Measure.pi (fun _ : Fin n => ν) with hμ
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hmean : ∀ i, ∫ u, f i (u i) ∂μ = (∑ c, f i c) / K := by
    intro i
    rw [hμ, integral_comp_eval (μ := fun _ : Fin n => ν) (i := i) (f := f i)
      (Measurable.aestronglyMeasurable (measurable_of_countable _))]
    rw [hν, PMF.integral_eq_sum]
    simp [PMF.uniformOfFintype_apply, Finset.mul_sum, div_eq_inv_mul]
  set Y : Fin n → (Fin n → Fin K) → ℝ := fun i u => f i (u i) - (∑ c, f i c) / K with hY
  have hsub : ∀ i, HasSubgaussianMGF (Y i) (((‖B - (-B)‖₊ / 2) ^ 2)) μ := by
    intro i
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := fun u => f i (u i)) (a := -B) (b := B)
      (Measurable.aemeasurable (measurable_of_countable _))
      (ae_of_all _ (fun u => abs_le.mp (hB i (u i))))
    simpa [hmean i, hY] using h
  have hind : iIndepFun Y μ := by
    have := iIndepFun_pi (μ := fun _ : Fin n => ν)
      (X := fun i (c : Fin K) => f i c - (∑ c, f i c) / K)
      (fun i => Measurable.aemeasurable (measurable_of_countable _))
    simpa [hY] using this
  have hind' : iIndepFun (fun i u => -Y i u) μ := by
    have := iIndepFun_pi (μ := fun _ : Fin n => ν)
      (X := fun i (c : Fin K) => -(f i c - (∑ c, f i c) / K))
      (fun i => Measurable.aemeasurable (measurable_of_countable _))
    simpa [hY] using this
  have h1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (s := univ) (fun i _ => hsub i) hε
  have h2 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind' (s := univ) (fun i _ => (hsub i).neg) hε
  have hc : ((∑ i : Fin n, ((‖B - (-B)‖₊ / 2) ^ 2 : NNReal) : NNReal) : ℝ) = n * B ^ 2 := by
    push_cast
    simp [Finset.sum_const, Finset.card_univ]
    left
    rw [abs_of_nonneg (by linarith)]
    ring
  rw [hc] at h1 h2
  set S := univ.filter (fun u : Fin n → Fin K => ε < |∑ i, f i (u i) - ∑ i, (∑ c, f i c) / K|)
  have hsub' : (S : Set (Fin n → Fin K)) ⊆
      {ω | ε ≤ ∑ i, Y i ω} ∪ {ω | ε ≤ ∑ i, (fun i u => -Y i u) i ω} := by
    intro u hu
    simp only [S, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu
    simp only [Set.mem_union, Set.mem_ofPred_eq, hY, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rcases lt_abs.mp hu with h | h
    · left; linarith
    · right; linarith
  have hμS : μ.real (S : Set _) ≤ 2 * Real.exp (-ε ^ 2 / (2 * (n * B ^ 2))) := by
    calc μ.real (S : Set _) ≤ μ.real ({ω | ε ≤ ∑ i, Y i ω} ∪ {ω | ε ≤ ∑ i, (fun i u => -Y i u) i ω}) :=
          measureReal_mono hsub'
      _ ≤ μ.real {ω | ε ≤ ∑ i, Y i ω} + μ.real {ω | ε ≤ ∑ i, (fun i u => -Y i u) i ω} :=
          measureReal_union_le _ _
      _ ≤ _ := by linarith
  rw [quad_card_eq n K hK S] at hμS
  have hKn : (0 : ℝ) < (K : ℝ) ^ n := by positivity
  rwa [div_le_iff₀ hKn] at hμS
theorem quad_loc_err (m n : ℕ) (hn : 0 < n) (β M : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hM : 0 ≤ M)
    (g : ℝ → ℝ) (hg : ContDiff ℝ m g)
    (hH : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv m g x - iteratedDeriv m g y| ≤ M * |x - y| ^ β)
    (i : Fin n) (t : ℝ) (ht : t ∈ Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n)) :
    |qpoly m n (fun i s => g (qnode m n i s)) i t - g t| ≤ qD m n β M := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hi1 : ((i : ℝ) + 1) ≤ n := by exact_mod_cast i.isLt
  have hsub : Set.Icc ((i : ℝ) / n) ((i : ℝ) / n + 1 / n) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    constructor
    · exact le_trans (by positivity) hx.1
    · calc x ≤ (i : ℝ) / n + 1 / n := hx.2
        _ = ((i : ℝ) + 1) / n := by ring
        _ ≤ 1 := by rw [div_le_one hnr]; exact hi1
  have key := interp_err m β M hβ0 hβ1 hM g hg ((i : ℝ) / n) (1 / n) (by positivity)
    (fun x hx y hy => hH x (hsub hx) y (hsub hy)) t (by
      rw [show (i : ℝ) / n + 1 / n = ((i : ℝ) + 1) / n by ring]; exact ht)
  have e1 : ∀ s : Fin (m + 1), (i : ℝ) / n + 1 / n * nd m s = qnode m n i s := by
    intro s; unfold qnode; field_simp
  have e2 : (t - (i : ℝ) / n) / (1 / n) = (n : ℝ) * t - i := by field_simp
  simp only [e1, e2] at key
  unfold qpoly qD
  exact key
theorem quad_int_poly (m n : ℕ) (hn : 0 < n) (vals : Fin n → Fin (m + 1) → ℝ) (i : Fin n) :
    ∫ t in ((i : ℝ) / n)..(((i : ℝ) + 1) / n), qpoly m n vals i t = ∑ s, vals i s * lagW m s / n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  unfold qpoly
  rw [intervalIntegral.integral_finsetSum (f := fun s t => vals i s * lag m s ((n : ℝ) * t - i))
    (fun s _ => (continuous_const.mul ((lag_continuous m s).comp
      ((continuous_const.mul continuous_id).sub continuous_const))).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_sub (lag m s)
    (ne_of_gt hnr)]
  have h0 : (n : ℝ) * ((i : ℝ) / n) - i = 0 := by field_simp; ring
  have h1 : (n : ℝ) * (((i : ℝ) + 1) / n) - i = 1 := by field_simp; ring
  rw [h0, h1, lagW, smul_eq_mul]
  field_simp
theorem quad_int_split (n : ℕ) (hn : 0 < n) (F : ℝ → ℝ) (hF : Continuous F) :
    ∫ t in (0 : ℝ)..1, F t = ∑ i : Fin n, ∫ t in ((i : ℝ) / n)..(((i : ℝ) + 1) / n), F t := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
    (f := F) (a := fun k : ℕ => (k : ℝ) / n) (n := n)
    (fun k _ => hF.intervalIntegrable _ _)
  simp only [Nat.cast_zero, zero_div, Nat.cast_add, Nat.cast_one] at this
  rw [div_self (ne_of_gt hnr)] at this
  rw [← this, Fin.sum_univ_eq_sum_range (fun k : ℕ => ∫ t in ((k : ℝ) / n)..(((k : ℝ) + 1) / n), F t)]
theorem quad_cell (F : ℝ → ℝ) (hF : Continuous F) (x0 x1 B : ℝ) (h01 : x0 ≤ x1)
    (hB : ∀ x ∈ Set.Icc x0 x1, |F x0 - F x| ≤ B) :
    |(x1 - x0) * F x0 - ∫ x in x0..x1, F x| ≤ B * (x1 - x0) := by
  have : (x1 - x0) * F x0 - ∫ x in x0..x1, F x = ∫ x in x0..x1, (F x0 - F x) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hF.intervalIntegrable _ _)]
    simp
  rw [this]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x0) (b := x1) (C := B)
    (f := fun x => F x0 - F x) (fun x hx => by
      rw [Set.uIoc_of_le h01] at hx
      exact hB x ⟨hx.1.le, hx.2⟩)
  rwa [abs_of_nonneg (sub_nonneg.mpr h01)] at this
noncomputable def quad_ts (m : ℕ) (h : ℝ → ℝ) (a t : ℝ) : ℝ :=
  ∑ k ∈ range (m + 1), iteratedDeriv k h a * (t - a) ^ k / (k.factorial : ℝ)
theorem quad_ts_deriv (m : ℕ) (h : ℝ → ℝ) (a t : ℝ) :
    HasDerivAt (fun t => quad_ts (m + 1) h a t) (quad_ts m (deriv h) a t) t := by
  unfold quad_ts
  have hd : ∀ k ∈ range (m + 1 + 1), HasDerivAt
      (fun t => iteratedDeriv k h a * (t - a) ^ k / (k.factorial : ℝ))
      (iteratedDeriv k h a * ((k : ℝ) * (t - a) ^ (k - 1) * 1) / (k.factorial : ℝ)) t :=
    fun k _ => ((((hasDerivAt_id t).sub_const a).pow k).const_mul _).div_const _
  have := HasDerivAt.fun_sum hd
  refine this.congr_deriv ?_
  rw [Finset.sum_range_succ' _ (m + 1)]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [iteratedDeriv_succ', Nat.factorial_succ]
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp
theorem quad_holder_sub (n i : ℕ) (hn : 0 < n) (hi : i < n) (x y : ℝ)
    (hx : x ∈ Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n))
    (hy : y ∈ Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n)) :
    x ∈ Set.Icc (0 : ℝ) 1 ∧ |x - y| ≤ 1 / n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hi1 : ((i : ℝ) + 1) ≤ n := by exact_mod_cast hi
  refine ⟨⟨le_trans (by positivity) hx.1, le_trans hx.2 (by rw [div_le_one hnr]; exact hi1)⟩, ?_⟩
  rw [abs_le]
  have : ((i : ℝ) + 1) / n = (i : ℝ) / n + 1 / n := by ring
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
theorem quad_cell_zero (n K : ℕ) (hn : 0 < n) (_hK : 0 < K) (β M : ℝ) (hβ0 : 0 < β) (hM : 0 ≤ M)
    (g : ℝ → ℝ)
    (hH : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv 0 g x - iteratedDeriv 0 g y| ≤ M * |x - y| ^ β)
    (i : Fin n) (x y : ℝ) (hx : x ∈ Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n))
    (hy : y ∈ Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n)) (hxy : |x - y| ≤ 1 / ((n : ℝ) * K)) :
    |(g x - qpoly 0 n (fun i s => g (qnode 0 n i s)) i x) -
      (g y - qpoly 0 n (fun i s => g (qnode 0 n i s)) i y)| ≤ qbias 0 n K β M := by
  have hl : ∀ t, lag 0 0 t = 1 := by
    intro t; unfold lag
    rw [Finset.prod_eq_one]
    intro r hr
    simp at hr
  have hq : ∀ t, qpoly 0 n (fun i s => g (qnode 0 n i s)) i t = g (qnode 0 n i 0) := by
    intro t; unfold qpoly; simp [hl]
  rw [hq, hq, sub_sub_sub_cancel_right]
  have h := hH x (quad_holder_sub n i hn i.isLt x y hx hy).1 y
    (quad_holder_sub n i hn i.isLt y x hy hx).1
  simp only [iteratedDeriv_zero] at h
  unfold qbias
  simp only [if_true]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hM)
  exact Real.rpow_le_rpow (abs_nonneg _) hxy hβ0.le
theorem quad_ts_interp (m n : ℕ) (hn : 0 < n) (g : ℝ → ℝ) (i : Fin n) (x : ℝ) :
    ∑ s, quad_ts m g ((i : ℝ) / n) (qnode m n i s) * lag m s ((n : ℝ) * x - i) =
      quad_ts m g ((i : ℝ) / n) x := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set a := (i : ℝ) / n
  set Q : Polynomial ℝ := ∑ k ∈ range (m + 1),
    Polynomial.C (iteratedDeriv k g a / (k.factorial : ℝ) * (1 / (n : ℝ)) ^ k) * Polynomial.X ^ k
  have hQ : ∀ τ, Q.eval τ = ∑ k ∈ range (m + 1),
      iteratedDeriv k g a / (k.factorial : ℝ) * (1 / (n : ℝ)) ^ k * τ ^ k := by
    intro τ; simp [Q, Polynomial.eval_finsetSum]
  have hdeg : Q.natDegree ≤ m := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro k hk
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finset.mem_range.mp hk; omega
  have hTQ : ∀ x, quad_ts m g a x = Q.eval ((n : ℝ) * x - i) := by
    intro x
    rw [hQ]; unfold quad_ts
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have : x - a = 1 / (n : ℝ) * ((n : ℝ) * x - i) := by simp only [a]; field_simp
    rw [this, mul_pow]; ring
  have hnode : ∀ s : Fin (m + 1), quad_ts m g a (qnode m n i s) = Q.eval (nd m s) := by
    intro s
    rw [hTQ]; congr 1; unfold qnode; field_simp; ring
  simp only [hnode]
  rw [lag_exact m Q hdeg, hTQ]
theorem quad_cell_succ (m n K : ℕ) (hn : 0 < n) (hK : 0 < K) (β M : ℝ) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hM : 0 ≤ M)
    (g : ℝ → ℝ) (hg : ContDiff ℝ (m + 1 : ℕ) g)
    (hH : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv (m + 1) g x - iteratedDeriv (m + 1) g y| ≤ M * |x - y| ^ β)
    (i : Fin n) (x y : ℝ) (hx : x ∈ Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n))
    (hy : y ∈ Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n)) (hxy : |x - y| ≤ 1 / ((n : ℝ) * K)) :
    |(g x - qpoly (m + 1) n (fun i s => g (qnode (m + 1) n i s)) i x) -
      (g y - qpoly (m + 1) n (fun i s => g (qnode (m + 1) n i s)) i y)| ≤
        qbias (m + 1) n K β M := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  set a := (i : ℝ) / n with ha
  set J := Set.Icc a (((i : ℝ) + 1) / n) with hJ
  have haJ : a ∈ J := ⟨le_rfl, by apply div_le_div_of_nonneg_right _ hnr.le; linarith⟩
  have hJ01 : ∀ t ∈ J, t ∈ Set.Icc (0 : ℝ) 1 := fun t ht =>
    (quad_holder_sub n i hn i.isLt t a ht haJ).1
  have hJa : ∀ t ∈ J, |t - a| ≤ 1 / n := fun t ht =>
    (quad_holder_sub n i hn i.isLt t a ht haJ).2
  have huJ : ∀ t ∈ J, Set.uIcc a t ⊆ J := fun t ht =>
    Set.uIcc_subset_Icc haJ ht
  set L1 := M * (1 / (n : ℝ)) ^ ((m : ℝ) + β) / (m.factorial : ℝ) with hL1
  set C := M * (1 / (n : ℝ)) ^ (((m + 1 : ℕ) : ℝ) + β) / ((m + 1).factorial : ℝ) with hC
  set R : ℝ → ℝ := fun t => g t - quad_ts (m + 1) g a t with hR
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hdg : ContDiff ℝ m (deriv g) := by
    have := (contDiff_succ_iff_deriv (n := (m : WithTop ℕ∞)) (f := g)).mp (by exact_mod_cast hg)
    exact this.2.2
  have hRlip : ∀ u ∈ J, ∀ v ∈ J, |R u - R v| ≤ L1 * |u - v| := by
    intro u hu v hv
    have := (convex_Icc a (((i : ℝ) + 1) / n)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := R) (f' := fun t => deriv g t - quad_ts m (deriv g) a t) (C := L1)
      (fun t _ => ((hgd t).hasDerivAt.sub (quad_ts_deriv m g a t)).hasDerivWithinAt)
      (fun t ht => by
        have hT := taylor_holder m β M hβ0 hβ1 hM (deriv g) hdg a t (fun z hz => by
          rw [← iteratedDeriv_succ']
          exact hH z (hJ01 z (huJ t ht hz)) a (hJ01 a haJ))
        rw [Real.norm_eq_abs]
        unfold quad_ts
        refine hT.trans ?_
        rw [hL1]
        gcongr
        exact hJa t ht) hv hu
    simpa [Real.norm_eq_abs] using this
  have hc : ∀ s : Fin (m + 1 + 1), |R (qnode (m + 1) n i s)| ≤ C := by
    intro s
    have hq : qnode (m + 1) n i s ∈ J := by
      have := nd_mem (m + 1) s
      unfold qnode
      constructor
      · apply div_le_div_of_nonneg_right _ hnr.le; linarith [this.1]
      · apply div_le_div_of_nonneg_right _ hnr.le; linarith [this.2]
    have hT := taylor_holder (m + 1) β M hβ0 hβ1 hM g hg a (qnode (m + 1) n i s) (fun z hz =>
      hH z (hJ01 z (huJ _ hq hz)) a (hJ01 a haJ))
    simp only [hR]
    unfold quad_ts
    refine hT.trans ?_
    rw [hC]
    gcongr
    exact hJa _ hq
  have hdec : ∀ t, g t - qpoly (m + 1) n (fun i s => g (qnode (m + 1) n i s)) i t =
      R t - ∑ s, R (qnode (m + 1) n i s) * lag (m + 1) s ((n : ℝ) * t - i) := by
    intro t
    have := quad_ts_interp (m + 1) n hn g i t
    simp only [hR, qpoly, sub_mul, Finset.sum_sub_distrib]
    rw [this]; ring
  rw [hdec, hdec]
  have hmem : ∀ t ∈ J, (n : ℝ) * t - i ∈ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    have h1 := ht.1; have h2 := ht.2
    rw [ha, div_le_iff₀ hnr] at h1
    rw [le_div_iff₀ hnr] at h2
    constructor <;> nlinarith
  have hlip := lag_lipschitz (m + 1) (fun s => R (qnode (m + 1) n i s)) C hc _ _ (hmem x hx) (hmem y hy)
  have hRxy := hRlip x hx y hy
  have hxy' : |((n : ℝ) * x - i) - ((n : ℝ) * y - i)| = n * |x - y| := by
    rw [show ((n : ℝ) * x - i) - ((n : ℝ) * y - i) = n * (x - y) by ring, abs_mul, abs_of_pos hnr]
  rw [hxy'] at hlip
  have hL1n : 0 ≤ L1 := by positivity
  have hCn : 0 ≤ C := by positivity
  have hD := lagD_nonneg (m + 1)
  have hbias : qbias (m + 1) n K β M = (L1 + lagD (m + 1) * C * n) * (1 / ((n : ℝ) * K)) := by
    unfold qbias
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    rw [hL1, hC]
    have e1 : ((m + 1 : ℕ) : ℝ) - 1 + β = (m : ℝ) + β := by push_cast; ring
    have e2 : ((m + 1 : ℕ) : ℝ) + β = ((m : ℝ) + β) + 1 := by push_cast; ring
    rw [e1, e2, Real.rpow_add_one (by positivity)]
    field_simp
  rw [hbias]
  calc _ ≤ |R x - R y| + |∑ s, R (qnode (m + 1) n i s) * lag (m + 1) s ((n : ℝ) * x - i) -
          ∑ s, R (qnode (m + 1) n i s) * lag (m + 1) s ((n : ℝ) * y - i)| := by
          rw [show ∀ p q r w : ℝ, (p - q) - (r - w) = (p - r) - (q - w) by intros; ring]
          exact abs_sub _ _
    _ ≤ L1 * |x - y| + lagD (m + 1) * C * (n * |x - y|) := add_le_add hRxy hlip
    _ = (L1 + lagD (m + 1) * C * n) * |x - y| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hxy (by positivity)
theorem qdet_err (m n : ℕ) (hn : 0 < n) (β M : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hM : 0 ≤ M)
    (g : ℝ → ℝ) (hg : ContDiff ℝ m g)
    (hH : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv m g x - iteratedDeriv m g y| ≤ M * |x - y| ^ β) :
    |qdet m n (fun i s => g (qnode m n i s)) - ∫ t in (0 : ℝ)..1, g t| ≤ qD m n β M := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set vals : Fin n → Fin (m + 1) → ℝ := fun i s => g (qnode m n i s)
  have hP : ∀ i, Continuous (qpoly m n vals i) := fun i => by
    unfold qpoly
    exact continuous_finsetSum _ (fun s _ => continuous_const.mul ((lag_continuous m s).comp
      ((continuous_const.mul continuous_id).sub continuous_const)))
  have hgc : Continuous g := hg.continuous
  have h1 : qdet m n vals - ∫ t in (0 : ℝ)..1, g t =
      ∑ i : Fin n, ∫ t in ((i : ℝ) / n)..(((i : ℝ) + 1) / n), (qpoly m n vals i t - g t) := by
    rw [quad_int_split n hn g hgc, qdet, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [intervalIntegral.integral_sub ((hP i).intervalIntegrable _ _) (hgc.intervalIntegrable _ _),
      quad_int_poly m n hn vals i]
  rw [h1]
  calc |∑ i : Fin n, ∫ t in ((i : ℝ) / n)..(((i : ℝ) + 1) / n), (qpoly m n vals i t - g t)|
      ≤ ∑ i : Fin n, |∫ t in ((i : ℝ) / n)..(((i : ℝ) + 1) / n), (qpoly m n vals i t - g t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, qD m n β M * (1 / n) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hle : ((i : ℝ) / n) ≤ (((i : ℝ) + 1) / n) := by
          apply div_le_div_of_nonneg_right _ hnr.le; linarith
        have := intervalIntegral.norm_integral_le_of_norm_le_const (C := qD m n β M)
          (f := fun t => qpoly m n vals i t - g t) (fun x hx => by
            rw [Set.uIoc_of_le hle] at hx
            exact quad_loc_err m n hn β M hβ0 hβ1 hM g hg hH i x ⟨hx.1.le, hx.2⟩)
        rw [Real.norm_eq_abs] at this
        refine this.trans (le_of_eq ?_)
        congr 1
        rw [abs_of_nonneg (by linarith)]
        field_simp; ring
    _ = qD m n β M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
theorem quad_det_decomp (m n : ℕ) (hn : 0 < n) (g : ℝ → ℝ) (hgc : Continuous g) :
    qdet m n (fun i s => g (qnode m n i s)) - ∫ t in (0 : ℝ)..1, g t =
      ∑ i : Fin n, ∫ t in ((i : ℝ) / n)..(((i : ℝ) + 1) / n),
        (qpoly m n (fun i s => g (qnode m n i s)) i t - g t) := by
  set vals : Fin n → Fin (m + 1) → ℝ := fun i s => g (qnode m n i s)
  have hP : ∀ i, Continuous (qpoly m n vals i) := fun i => by
    unfold qpoly
    exact continuous_finsetSum _ (fun s _ => continuous_const.mul ((lag_continuous m s).comp
      ((continuous_const.mul continuous_id).sub continuous_const)))
  rw [quad_int_split n hn g hgc, qdet, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [intervalIntegral.integral_sub ((hP i).intervalIntegrable _ _) (hgc.intervalIntegrable _ _),
    quad_int_poly m n hn vals i]
theorem quad_cell_all (m n K : ℕ) (hn : 0 < n) (hK : 0 < K) (β M : ℝ) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hM : 0 ≤ M) (g : ℝ → ℝ) (hg : ContDiff ℝ m g)
    (hH : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv m g x - iteratedDeriv m g y| ≤ M * |x - y| ^ β)
    (i : Fin n) (x y : ℝ) (hx : x ∈ Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n))
    (hy : y ∈ Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n)) (hxy : |x - y| ≤ 1 / ((n : ℝ) * K)) :
    |(g x - qpoly m n (fun i s => g (qnode m n i s)) i x) -
      (g y - qpoly m n (fun i s => g (qnode m n i s)) i y)| ≤ qbias m n K β M := by
  cases m with
  | zero => exact quad_cell_zero n K hn hK β M hβ0 hM g hH i x y hx hy hxy
  | succ m => exact quad_cell_succ m n K hn hK β M hβ0 hβ1 hM g hg hH i x y hx hy hxy
theorem quad_bias_i (m n K : ℕ) (hn : 0 < n) (hK : 0 < K) (β M : ℝ) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hM : 0 ≤ M) (g : ℝ → ℝ) (hg : ContDiff ℝ m g)
    (hH : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv m g x - iteratedDeriv m g y| ≤ M * |x - y| ^ β) (i : Fin n) :
    |(∑ c : Fin K, (g (qsamp n K i c) - qpoly m n (fun i s => g (qnode m n i s)) i
        (qsamp n K i c)) / n) / K -
      ∫ t in ((i : ℝ) / n)..(((i : ℝ) + 1) / n),
        (g t - qpoly m n (fun i s => g (qnode m n i s)) i t)| ≤ qbias m n K β M / n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  set vals : Fin n → Fin (m + 1) → ℝ := fun i s => g (qnode m n i s)
  set e : ℝ → ℝ := fun t => g t - qpoly m n vals i t with he
  have hec : Continuous e := by
    refine hg.continuous.sub ?_
    unfold qpoly
    exact continuous_finsetSum _ (fun s _ => continuous_const.mul ((lag_continuous m s).comp
      ((continuous_const.mul continuous_id).sub continuous_const)))
  set p : ℕ → ℝ := fun c => qsamp n K i c with hp
  have hp0 : p 0 = (i : ℝ) / n := by simp [hp, qsamp]
  have hpK : p K = ((i : ℝ) + 1) / n := by simp [hp, qsamp, div_self (ne_of_gt hKr)]
  have hstep : ∀ c : ℕ, p (c + 1) - p c = 1 / ((n : ℝ) * K) := by
    intro c; simp only [hp, qsamp]; push_cast; field_simp; ring
  have hpJ : ∀ c : ℕ, c ≤ K → p c ∈ Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n) := by
    intro c hc
    have hcK : (c : ℝ) / K ≤ 1 := by
      rw [div_le_one hKr]; exact_mod_cast hc
    simp only [hp, qsamp]
    constructor
    · apply div_le_div_of_nonneg_right _ hnr.le; have : (0 : ℝ) ≤ c / K := by positivity
      linarith
    · apply div_le_div_of_nonneg_right _ hnr.le; linarith
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
    (f := e) (a := p) (n := K) (fun k _ => hec.intervalIntegrable _ _)
  rw [hp0, hpK] at hsplit
  rw [← hsplit]
  have hsum : (∑ c : Fin K, e (qsamp n K i c) / n) / K =
      ∑ c ∈ range K, (p (c + 1) - p c) * e (p c) := by
    rw [Fin.sum_univ_eq_sum_range (fun c => e (qsamp n K i c) / n) K, Finset.sum_div]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [hstep]; simp only [hp]; field_simp
  rw [hsum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ c ∈ range K, |(p (c + 1) - p c) * e (p c) - ∫ x in p c..p (c + 1), e x|
      ≤ ∑ c ∈ range K, qbias m n K β M * (p (c + 1) - p c) := by
        refine Finset.sum_le_sum (fun c hc => ?_)
        have hcK := Finset.mem_range.mp hc
        refine quad_cell e hec (p c) (p (c + 1)) _ (by rw [← sub_nonneg, hstep]; positivity)
          (fun x hx => ?_)
        have hxJ : x ∈ Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n) :=
          ⟨le_trans (hpJ c hcK.le).1 hx.1, le_trans hx.2 (hpJ (c + 1) hcK).2⟩
        refine quad_cell_all m n K hn hK β M hβ0 hβ1 hM g hg hH i (p c) x (hpJ c hcK.le) hxJ ?_
        rw [abs_le]
        have := hstep c
        constructor <;> linarith [hx.1, hx.2]
    _ = qbias m n K β M / n := by
        simp only [hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
theorem qrand_count (m n K : ℕ) (hn : 0 < n) (hK : 0 < K) (β M ϑ : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hM : 0 ≤ M) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (g : ℝ → ℝ) (hg : ContDiff ℝ m g)
    (hH : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv m g x - iteratedDeriv m g y| ≤ M * |x - y| ^ β) :
    ((univ.filter (fun u : Fin n → Fin K => qbias m n K β M + qdev m n β M ϑ <
        |qrand m n K (fun i s => g (qnode m n i s)) (fun i => g (qsamp n K i (u i))) u -
          ∫ t in (0 : ℝ)..1, g t|)).card : ℝ) ≤ ϑ * (K : ℝ) ^ n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  set vals : Fin n → Fin (m + 1) → ℝ := fun i s => g (qnode m n i s) with hvals
  set e : Fin n → ℝ → ℝ := fun i t => g t - qpoly m n vals i t with he
  set f : Fin n → Fin K → ℝ := fun i c => e i (qsamp n K i c) / n with hf
  set D := qD m n β M with hD
  set I : ℝ := ∑ i : Fin n, ∫ t in ((i : ℝ) / n)..(((i : ℝ) + 1) / n), e i t with hI
  have hD0 : 0 ≤ D := by unfold D qD; have := one_le_lagC m; positivity
  have hfb : ∀ i c, |f i c| ≤ D / n := by
    intro i c
    have hc : ((c : ℕ) : ℝ) / K ≤ 1 := by rw [div_le_one hKr]; exact_mod_cast c.isLt.le
    have hmem : qsamp n K i c ∈ Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n) := by
      unfold qsamp
      constructor
      · apply div_le_div_of_nonneg_right _ hnr.le
        have : (0 : ℝ) ≤ ((c : ℕ) : ℝ) / K := by positivity
        linarith
      · apply div_le_div_of_nonneg_right _ hnr.le; linarith
    have := quad_loc_err m n hn β M hβ0 hβ1 hM g hg hH i _ hmem
    simp only [hf, he, abs_div, abs_of_pos hnr]
    rw [abs_sub_comm]
    exact div_le_div_of_nonneg_right this hnr.le
  have hbias : |∑ i, (∑ c, f i c) / K - I| ≤ qbias m n K β M := by
    rw [hI, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin n, |(∑ c, f i c) / K - ∫ t in ((i : ℝ) / n)..(((i : ℝ) + 1) / n), e i t|
        ≤ ∑ _i : Fin n, qbias m n K β M / n :=
          Finset.sum_le_sum (fun i _ => quad_bias_i m n K hn hK β M hβ0 hβ1 hM g hg hH i)
      _ = qbias m n K β M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have herr : ∀ u : Fin n → Fin K,
      qrand m n K vals (fun i => g (qsamp n K i (u i))) u - ∫ t in (0 : ℝ)..1, g t =
        ∑ i, f i (u i) - I := by
    intro u
    unfold qrand
    have hd := quad_det_decomp m n hn g hg.continuous
    rw [← hvals] at hd
    rw [show ∀ a b c : ℝ, a + b - c = (a - c) + b by intros; ring, hd, hI]
    have hneg : ∀ i : Fin n, ∫ t in ((i : ℝ) / n)..(((i : ℝ) + 1) / n),
        (qpoly m n vals i t - g t) = -∫ t in ((i : ℝ) / n)..(((i : ℝ) + 1) / n), e i t := by
      intro i
      rw [← intervalIntegral.integral_neg]
      simp only [he, neg_sub]
    rw [Finset.sum_congr rfl (fun i _ => hneg i), Finset.sum_neg_distrib]
    have hS : ∑ i : Fin n, (g (qsamp n K i (u i)) - qpoly m n vals i (qsamp n K i (u i))) / n =
        ∑ i, f i (u i) := rfl
    rw [hS]; ring
  have hsubset : univ.filter (fun u : Fin n → Fin K => qbias m n K β M + qdev m n β M ϑ <
        |qrand m n K vals (fun i => g (qsamp n K i (u i))) u - ∫ t in (0 : ℝ)..1, g t|) ⊆
      univ.filter (fun u : Fin n → Fin K =>
        qdev m n β M ϑ < |∑ i, f i (u i) - ∑ i, (∑ c, f i c) / K|) := by
    intro u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    rw [herr u] at h
    have : |∑ i, f i (u i) - I| ≤ |∑ i, f i (u i) - ∑ i, (∑ c, f i c) / K| +
        |∑ i, (∑ c, f i c) / K - I| := abs_sub_le _ _ _
    linarith
  refine (Nat.cast_le.mpr (Finset.card_le_card hsubset)).trans ?_
  by_cases hDz : D = 0
  · have hf0 : ∀ i c, f i c = 0 := fun i c => by
      have := hfb i c; rw [hDz, zero_div] at this; exact abs_nonpos_iff.mp this
    have hdev : qdev m n β M ϑ = 0 := by unfold qdev; rw [← hD, hDz, zero_mul]
    simp only [hf0, Finset.sum_const_zero, zero_div, sub_zero, abs_zero, hdev, lt_irrefl,
      Finset.filter_false, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hDp : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hDz)
    have hlog : 0 < Real.log (2 / ϑ) := Real.log_pos (by rw [lt_div_iff₀ hϑ0]; linarith)
    have hdev0 : 0 ≤ qdev m n β M ϑ := by unfold qdev; rw [← hD]; positivity
    have hh := quad_hoeff n K hK f (D / n) (by positivity) hfb _ hdev0
    refine hh.trans (le_of_eq ?_)
    have hsq : qdev m n β M ϑ ^ 2 = D ^ 2 * (2 * Real.log (2 / ϑ) / n) := by
      unfold qdev; rw [← hD, mul_pow, Real.sq_sqrt (by positivity)]
    have hex : -qdev m n β M ϑ ^ 2 / (2 * (n * (D / n) ^ 2)) = -Real.log (2 / ϑ) := by
      rw [hsq]; field_simp
    rw [hex, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
end HT
namespace HT
open HOTrap
theorem line_iter {d : ℕ} (p : ℕ) (g : E d → ℝ) (hg : ContDiff ℝ p g) (u w : E d) (s : ℝ) :
    iteratedDeriv p (fun s : ℝ => g (u + s • w)) s =
      iteratedFDeriv ℝ p g (u + s • w) (fun _ => w) := by
  have h1 : (fun s : ℝ => g (u + s • w)) =
      (fun v => g (u + v)) ∘ (ContinuousLinearMap.toSpanSingleton ℝ w) := by
    ext s; simp [ContinuousLinearMap.toSpanSingleton_apply]
  have hg' : ContDiff ℝ p (fun v => g (u + v)) := hg.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv, h1,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ hg' _ le_rfl]
  simp [iteratedFDeriv_comp_add_left, ContinuousLinearMap.toSpanSingleton_apply]
theorem line_aux {d : ℕ} (p : ℕ) (β K : ℝ) (hβ0 : 0 < β) (g : E d → ℝ) (hg : ContDiff ℝ p g)
    (hK : ∀ x y, ‖iteratedFDeriv ℝ p g x - iteratedFDeriv ℝ p g y‖ ≤ K * ‖x - y‖ ^ β)
    (u w : E d) :
    ContDiff ℝ p (fun s : ℝ => g (u + s • w)) ∧
      ∀ x y : ℝ, |iteratedDeriv p (fun s : ℝ => g (u + s • w)) x -
        iteratedDeriv p (fun s : ℝ => g (u + s • w)) y| ≤ K * ‖w‖ ^ ((p : ℝ) + β) * |x - y| ^ β := by
  refine ⟨hg.comp (contDiff_const.add (contDiff_id.smul contDiff_const)), fun x y => ?_⟩
  rw [line_iter p g hg, line_iter p g hg, ← sub_apply, ← Real.norm_eq_abs]
  have h1 := (iteratedFDeriv ℝ p g (u + x • w) - iteratedFDeriv ℝ p g (u + y • w)).le_opNorm
    (fun _ => w)
  have h2 := hK (u + x • w) (u + y • w)
  have h3 : u + x • w - (u + y • w) = (x - y) • w := by rw [sub_smul]; abel
  rw [h3, norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)] at h2
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  have hp : ‖w‖ ^ ((p : ℝ) + β) = ‖w‖ ^ p * ‖w‖ ^ β := by
    rw [Real.rpow_add' (norm_nonneg _) (by positivity), Real.rpow_natCast]
  rw [hp]
  calc _ ≤ _ := h1
    _ ≤ K * (|x - y| ^ β * ‖w‖ ^ β) * ‖w‖ ^ p := by gcongr
    _ = _ := by ring
theorem line_holder {d : ℕ} (p : ℕ) (β L : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 ≤ L)
    (f : E d → ℝ) (hf : HolderClass p β L f) (u w : E d) :
    ContDiff ℝ p (fun s : ℝ => f (u + s • w)) ∧
      ∀ x y : ℝ, |iteratedDeriv p (fun s : ℝ => f (u + s • w)) x -
        iteratedDeriv p (fun s : ℝ => f (u + s • w)) y| ≤ L * ‖w‖ ^ ((p : ℝ) + β) * |x - y| ^ β :=
  line_aux p β L hβ0 f hf.1 hf.2 u w
theorem line_inner_grad {d : ℕ} (f : E d → ℝ) (x c : E d) :
    inner ℝ (gradient f x) c = fderiv ℝ f x c := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]
theorem gline_holder {d : ℕ} (m : ℕ) (β L : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 ≤ L)
    (f : E d → ℝ) (hf : HolderClass (m + 1) β L f) (u w c : E d) :
    ContDiff ℝ m (fun s : ℝ => inner ℝ (gradient f (u + s • w)) c) ∧
      ∀ x y : ℝ, |iteratedDeriv m (fun s : ℝ => inner ℝ (gradient f (u + s • w)) c) x -
        iteratedDeriv m (fun s : ℝ => inner ℝ (gradient f (u + s • w)) c) y| ≤
          L * ‖c‖ * ‖w‖ ^ ((m : ℝ) + β) * |x - y| ^ β := by
  simp only [line_inner_grad]
  set A : (E d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ c with hA
  have hfd : ContDiff ℝ m (fun x => fderiv ℝ f x) := hf.1.fderiv_right (by push_cast; exact le_rfl)
  have hg : ContDiff ℝ m (fun x => fderiv ℝ f x c) := A.contDiff.comp hfd
  have hcomp : (fun x => fderiv ℝ f x c) = A ∘ (fun x => fderiv ℝ f x) := rfl
  have hiter : ∀ x, iteratedFDeriv ℝ m (fun x => fderiv ℝ f x c) x =
      A.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fun x => fderiv ℝ f x) x) := by
    intro x
    rw [hcomp, A.iteratedFDeriv_comp_left hfd.contDiffAt le_rfl]
  have hK : ∀ x y, ‖iteratedFDeriv ℝ m (fun x => fderiv ℝ f x c) x -
      iteratedFDeriv ℝ m (fun x => fderiv ℝ f x c) y‖ ≤ (L * ‖c‖) * ‖x - y‖ ^ β := by
    intro x y
    rw [hiter, hiter]
    have e1 : A.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fun x => fderiv ℝ f x) x) -
        A.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fun x => fderiv ℝ f x) y) =
        A.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fun x => fderiv ℝ f x) x -
          iteratedFDeriv ℝ m (fun x => fderiv ℝ f x) y) := by
      ext v; simp
    rw [e1]
    have hnA : ‖A‖ ≤ ‖c‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T => ?_
      simp only [hA, ContinuousLinearMap.apply_apply]
      calc ‖T c‖ ≤ ‖T‖ * ‖c‖ := T.le_opNorm c
        _ = ‖c‖ * ‖T‖ := mul_comm _ _
    have hD : ‖iteratedFDeriv ℝ m (fun x => fderiv ℝ f x) x -
        iteratedFDeriv ℝ m (fun x => fderiv ℝ f x) y‖ =
        ‖iteratedFDeriv ℝ (m + 1) f x - iteratedFDeriv ℝ (m + 1) f y‖ := by
      rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
      simp only [Function.comp_apply]
      rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
    have h2 := hf.2 x y
    calc _ ≤ ‖A‖ * _ := A.norm_compContinuousMultilinearMap_le _
      _ ≤ ‖c‖ * (L * ‖x - y‖ ^ β) := by
          rw [hD]; gcongr
      _ = _ := by ring
  exact line_aux m β (L * ‖c‖) hβ0 _ hg hK u w
theorem holderClass_differentiable {d : ℕ} (p : ℕ) (hp : 1 ≤ p) (β L : ℝ) (f : E d → ℝ)
    (hf : HolderClass p β L f) : Differentiable ℝ f :=
  hf.1.differentiable (by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hp))
theorem seg_integral {d : ℕ} (m : ℕ) (β L : ℝ) (f : E d → ℝ) (hf : HolderClass (m + 1) β L f)
    (u w : E d) :
    ∫ θ in (0 : ℝ)..1, inner ℝ (gradient f (u + θ • w)) w = f (u + w) - f u := by
  have hC1 : ContDiff ℝ 1 f := hf.1.of_le (by exact_mod_cast Nat.le_add_left 1 m)
  have hd : Differentiable ℝ f := hC1.differentiable one_ne_zero
  have hderiv : ∀ θ : ℝ, HasDerivAt (fun s : ℝ => f (u + s • w))
      (inner ℝ (gradient f (u + θ • w)) w) θ := by
    intro θ
    rw [line_inner_grad]
    have h1 : HasDerivAt (fun s : ℝ => u + s • w) w θ := by
      simpa using ((hasDerivAt_id θ).smul_const w).const_add u
    exact (hd _).hasFDerivAt.comp_hasDerivAt θ h1
  have hcont : Continuous (fun θ : ℝ => inner ℝ (gradient f (u + θ • w)) w) := by
    simp only [line_inner_grad]
    have : Continuous (fun x => fderiv ℝ f x) := hC1.continuous_fderiv one_ne_zero
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ)
    (hcont.intervalIntegrable _ _)]
  simp
end HT
namespace HT
open HOTrap
def boxS {d : ℕ} (a b : Fin d → ℝ) : Set (E d) := {y | ∀ i, a i ≤ y i ∧ y i ≤ b i}
def certified {d : ℕ} (cube : Bool) (a b : Fin d → ℝ) (y : E d) : Prop :=
  ∃ i, (y i = a i ∧ ¬ (cube = true ∧ a i = 0)) ∨ (y i = b i ∧ ¬ (cube = true ∧ b i = 1))
def Xset {d : ℕ} (cube : Bool) : Set (E d) := if cube then GeomDRSub.cube d else Set.univ
theorem geom_inner {d : ℕ} (x y : E d) : inner ℝ x y = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]
theorem geom_boxS_compact {d : ℕ} (a b : Fin d → ℝ) : IsCompact (boxS a b) := by
  have h : boxS a b = (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) ⁻¹' Set.Icc a b := by
    ext y
    simp [boxS, Pi.le_def, forall_and, PiLp.homeomorph]
  rw [h, Homeomorph.isCompact_preimage]
  exact isCompact_Icc
theorem geom_inner_fderiv {d : ℕ} (f : E d → ℝ) (x c : E d) :
    inner ℝ (gradient f x) c = fderiv ℝ f x c := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]
theorem exists_vi {d : ℕ} (cube : Bool) (f : E d → ℝ) (hf : Differentiable ℝ f)
    (a b : Fin d → ℝ) (hab : ∀ i, a i < b i) (hcube : cube = true → ∀ i, 0 ≤ a i ∧ b i ≤ 1)
    (x : E d) (hx : x ∈ boxS a b) (η : ℝ) (hη : 0 ≤ η)
    (hcert : ∀ y ∈ boxS a b, certified cube a b y → 0 < f y - f x + η * ‖y - x‖) :
    ∃ z ∈ boxS a b, ∀ y ∈ Xset cube, -(η * ‖y - z‖) ≤ inner ℝ (gradient f z) (y - z) := by
  set ψ : E d → ℝ := fun y => f y + η * ‖y - x‖ with hψ
  have hψc : Continuous ψ := by
    have := hf.continuous
    fun_prop
  obtain ⟨z, hz, hmin⟩ := (geom_boxS_compact a b).exists_isMinOn ⟨x, hx⟩ hψc.continuousOn
  refine ⟨z, hz, fun y hy => ?_⟩
  have hzx : ψ z ≤ ψ x := hmin hx
  have hnc : ¬ certified cube a b z := by
    intro hc
    have := hcert z hz hc
    simp only [hψ, sub_self, norm_zero, mul_zero, add_zero] at hzx
    linarith
  have hnc' : ∀ i, (z i = a i → cube = true ∧ a i = 0) ∧ (z i = b i → cube = true ∧ b i = 1) := by
    intro i
    constructor
    · intro h; by_contra hc; exact hnc ⟨i, Or.inl ⟨h, hc⟩⟩
    · intro h; by_contra hc; exact hnc ⟨i, Or.inr ⟨h, hc⟩⟩
  set v := y - z with hv
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), z + t • v ∈ boxS a b := by
    simp only [boxS, Set.mem_ofPred_eq]
    rw [Filter.eventually_all]
    intro i
    have hcoord : ∀ t : ℝ, (z + t • v) i = z i + t * (y i - z i) := by
      intro t; simp [hv]
    simp only [hcoord]
    have hpos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
    have htend : Filter.Tendsto (fun t : ℝ => z i + t * (y i - z i)) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (z i)) := by
      have : Filter.Tendsto (fun t : ℝ => z i + t * (y i - z i)) (nhds 0) (nhds (z i)) := by
        have hc : Continuous (fun t : ℝ => z i + t * (y i - z i)) := by fun_prop
        have h := hc.tendsto 0
        simp only [zero_mul, add_zero] at h
        exact h
      exact this.mono_left nhdsWithin_le_nhds
    refine Filter.Eventually.and ?_ ?_
    · rcases (hz i).1.lt_or_eq with h | h
      · exact (htend.eventually (lt_mem_nhds h)).mono fun t ht => ht.le
      · obtain ⟨hc, ha0⟩ := (hnc' i).1 h.symm
        have hy0 : 0 ≤ y i := by
          simp only [Xset, hc, if_true] at hy
          exact (hy i).1
        refine hpos.mono fun t ht => ?_
        rw [← h, ha0] at *
        nlinarith
    · rcases (hz i).2.lt_or_eq with h | h
      · exact (htend.eventually (gt_mem_nhds h)).mono fun t ht => ht.le
      · obtain ⟨hc, hb1⟩ := (hnc' i).2 h
        have hy1 : y i ≤ 1 := by
          simp only [Xset, hc, if_true] at hy
          exact (hy i).2
        refine hpos.mono fun t ht => ?_
        rw [h, hb1]
        nlinarith
  have hslope : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      -(η * ‖v‖) ≤ t⁻¹ • (f (z + (0 + t) • v) - f (z + (0 : ℝ) • v)) := by
    filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
    have htpos' : (0 : ℝ) < t := htpos
    have h1 := hmin ht
    simp only [hψ, Set.mem_ofPred_eq] at h1
    have h2 : ‖z + t • v - x‖ ≤ ‖z - x‖ + t * ‖v‖ := by
      have : z + t • v - x = (z - x) + t • v := by abel
      rw [this]
      calc _ ≤ ‖z - x‖ + ‖t • v‖ := norm_add_le _ _
        _ = _ := by rw [norm_smul, Real.norm_of_nonneg htpos'.le]
    have h3 : -(η * ‖v‖) * t ≤ f (z + t • v) - f z := by nlinarith
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [le_inv_mul_iff₀ htpos']
    linarith
  have hderiv : HasDerivAt (fun t : ℝ => f (z + t • v)) (fderiv ℝ f z v) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    exact (hf z).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have htend := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {0}ᶜ) (fun t ht => by
      simpa using (show (0 : ℝ) < t from ht).ne'))
  rw [geom_inner_fderiv]
  exact ge_of_tendsto htend hslope
theorem geom_norm_le_of_vi {d : ℕ} (g z : E d) (η : ℝ) (hη : 0 ≤ η)
    (h : ∀ y : E d, -(η * ‖y - z‖) ≤ inner ℝ g (y - z)) : ‖g‖ ≤ η := by
  have h1 := h (z - g)
  have e : z - g - z = -g := by abel
  rw [e, norm_neg, inner_neg_right, real_inner_self_eq_norm_sq] at h1
  rcases (norm_nonneg g).lt_or_eq with hg | hg
  · nlinarith
  · rw [← hg]; exact hη
theorem geom_clamp (v t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (v - max 0 (min 1 v)) * (t - max 0 (min 1 v)) ≤ 0 := by
  rcases le_total v 0 with hv | hv
  · rw [min_eq_right (by linarith), max_eq_left hv]; nlinarith
  · rcases le_total v 1 with hv1 | hv1
    · rw [min_eq_right hv1, max_eq_right hv]; simp
    · rw [min_eq_left hv1, max_eq_right zero_le_one]; nlinarith
theorem projGrad_le_of_vi {d : ℕ} (f : E d → ℝ) (z : E d) (hz : z ∈ GeomDRSub.cube d) (η : ℝ)
    (hη : 0 ≤ η)
    (h : ∀ y ∈ GeomDRSub.cube d, -(η * ‖y - z‖) ≤ inner ℝ (gradient f z) (y - z)) (γ : ℝ)
    (hγ : 0 < γ) : ‖projGrad f γ z‖ ≤ η := by
  set g := gradient f z with hg
  set w := z - γ • g with hw
  set q := boxProj w with hq
  have hqi : ∀ i, q i = max 0 (min 1 (w i)) := fun i => rfl
  have hqc : q ∈ GeomDRSub.cube d := by
    intro i
    rw [hqi]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hproj : inner ℝ (w - q) (z - q) ≤ 0 := by
    rw [geom_inner]
    apply Finset.sum_nonpos
    intro i _
    simp only [PiLp.sub_apply]
    rw [hqi]
    exact geom_clamp _ _ (hz i).1 (hz i).2
  have e1 : w - q = (z - q) - γ • g := by rw [hw]; abel
  rw [e1, inner_sub_left, real_inner_self_eq_norm_sq, inner_smul_left] at hproj
  simp only [conj_trivial] at hproj
  have hvi := h q hqc
  have e2 : q - z = -(z - q) := by abel
  rw [e2, norm_neg, inner_neg_right] at hvi
  have hgz : inner ℝ g (z - q) ≤ η * ‖z - q‖ := by linarith
  have hkey : ‖z - q‖ ≤ γ * η := by
    rcases (norm_nonneg (z - q)).lt_or_eq with hpos | hzero
    · have : ‖z - q‖ ^ 2 ≤ γ * η * ‖z - q‖ := by nlinarith
      nlinarith
    · rw [← hzero]; positivity
  have hpg : projGrad f γ z = γ⁻¹ • (z - q) := rfl
  rw [hpg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ.le)]
  calc γ⁻¹ * ‖z - q‖ ≤ γ⁻¹ * (γ * η) := by gcongr
    _ = η := by field_simp
theorem norm_le_of_vi {d : ℕ} (g z : E d) (η : ℝ) (hη : 0 ≤ η)
    (h : ∀ y : E d, -(η * ‖y - z‖) ≤ inner ℝ g (y - z)) : ‖g‖ ≤ η :=
  geom_norm_le_of_vi g z η hη h
end HT
namespace HT
open HOTrap
structure Machine (d : ℕ) (Ω : Type) where
  S : Type
  rounds : ℕ
  I : ℕ → Type
  fI : ∀ t, Fintype (I t)
  init : S
  query : (t : ℕ) → Ω → S → I t → E d
  update : (t : ℕ) → Ω → S → (I t → E d) → S
  output : Ω → S → E d
attribute [instance] Machine.fI
namespace Machine
variable {d : ℕ} {Ω : Type} (M : Machine d Ω)
noncomputable def card (t : ℕ) : ℕ := Fintype.card (M.I t)
noncomputable def offset (t : ℕ) : ℕ := ∑ s ∈ Finset.range t, M.card s
noncomputable def chunk (t : ℕ) (ans : List (E d)) : M.I t → E d :=
  fun i => ans.getD (M.offset t + Fintype.equivFin (M.I t) i) 0
noncomputable def stateOf (ω : Ω) (ans : List (E d)) : ℕ → M.S
  | 0 => M.init
  | t + 1 => M.update t ω (stateOf ω ans t) (M.chunk t ans)
noncomputable def toBatchAlg : BatchAlg d Ω where
  rounds := M.rounds
  batch := M.card
  query r ω ans i := M.query r ω (M.stateOf ω ans r) ((Fintype.equivFin (M.I r)).symm i)
  output ω ans := M.output ω (M.stateOf ω ans M.rounds)
noncomputable def trueState (g : E d → E d) (ω : Ω) : ℕ → M.S
  | 0 => M.init
  | t + 1 => M.update t ω (trueState g ω t) (fun i => g (M.query t ω (trueState g ω t) i))
theorem machine_offset_succ (t : ℕ) : M.offset (t + 1) = M.offset t + M.card t :=
  Finset.sum_range_succ _ _
theorem machine_main (g : E d → E d) (ω : Ω) (t : ℕ) :
    (M.toBatchAlg.answers g ω t).length = M.offset t ∧
    ∀ s ≤ t, ∀ L, M.stateOf ω (M.toBatchAlg.answers g ω t ++ L) s = M.trueState g ω s := by
  induction t with
  | zero =>
    refine ⟨by simp [BatchAlg.answers, offset], ?_⟩
    intro s hs L
    obtain rfl : s = 0 := by omega
    rfl
  | succ t ih =>
    obtain ⟨hlen, hst⟩ := ih
    have hans : M.toBatchAlg.answers g ω (t+1) = M.toBatchAlg.answers g ω t ++
        List.ofFn (fun i => g (M.toBatchAlg.query t ω (M.toBatchAlg.answers g ω t) i)) := rfl
    refine ⟨?_, ?_⟩
    · rw [hans, List.length_append, List.length_ofFn, hlen, machine_offset_succ]; rfl
    · intro s hs L
      rcases Nat.lt_or_ge s (t+1) with h | h
      · rw [hans, List.append_assoc]; exact hst s (by omega) _
      · obtain rfl : s = t+1 := by omega
        have h0 : M.stateOf ω (M.toBatchAlg.answers g ω t) t = M.trueState g ω t := by
          simpa using hst t le_rfl []
        show M.update t ω (M.stateOf ω _ t) (M.chunk t _) = M.update t ω (M.trueState g ω t) _
        rw [hans, List.append_assoc, hst t le_rfl]
        congr 1
        funext i
        simp only [chunk]
        rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left,
          List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact (Fintype.equivFin (M.I t) i).isLt),
          List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact (Fintype.equivFin (M.I t) i).isLt),
          List.getElem_ofFn]
        show g (M.query t ω (M.stateOf ω (M.toBatchAlg.answers g ω t) t)
          ((Fintype.equivFin (M.I t)).symm ⟨_, _⟩)) = _
        rw [h0]
        congr 2
        exact (Fintype.equivFin (M.I t)).symm_apply_apply i
theorem run_eq (g : E d → E d) (ω : Ω) :
    M.toBatchAlg.run g ω = M.output ω (M.trueState g ω M.rounds) := by
  have h := (M.machine_main g ω M.rounds).2 M.rounds le_rfl []
  rw [List.append_nil] at h
  show M.output ω (M.stateOf ω (M.toBatchAlg.answers g ω M.rounds) M.rounds) = _
  rw [h]
theorem numQueries_eq : M.toBatchAlg.numQueries = ∑ t ∈ Finset.range M.rounds, M.card t := rfl
theorem rounds_eq : M.toBatchAlg.rounds = M.rounds := rfl
end Machine
end HT
namespace HT
open Finset
open Classical in
theorem card_filter_coord_le {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type}
    [∀ i, Fintype (A i)] (c : ι) {σ : Type} (S : (∀ i, A i) → σ)
    (hS : ∀ ω a, S (Function.update ω c a) = S ω) (Bad : σ → Set (A c)) (θ : ℝ)
    (hB : ∀ s, ((univ.filter (fun a => a ∈ Bad s)).card : ℝ) ≤ θ * Fintype.card (A c)) :
    ((univ.filter (fun ω : (∀ i, A i) => ω c ∈ Bad (S ω))).card : ℝ) ≤
      θ * Fintype.card (∀ i, A i) := by
  classical
  have hΦ : Function.Involutive
      (fun p : (∀ i, A i) × A c => (Function.update p.1 c p.2, p.1 c)) := by
    rintro ⟨ω, a⟩; simp
  have h1 : ((univ.filter (fun ω : (∀ i, A i) => ω c ∈ Bad (S ω))).card : ℝ) * Fintype.card (A c)
      = ∑ p : (∀ i, A i) × A c, if p.1 c ∈ Bad (S p.1) then (1:ℝ) else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [Finset.sum_boole, mul_comm]
  have h2 : (∑ p : (∀ i, A i) × A c, if p.1 c ∈ Bad (S p.1) then (1:ℝ) else 0)
      = ∑ ω : (∀ i, A i), ((univ.filter (fun a => a ∈ Bad (S ω))).card : ℝ) := by
    rw [← Equiv.sum_comp hΦ.toPerm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_boole]
    simp [hS]
  have h3 : ∑ ω : (∀ i, A i), ((univ.filter (fun a => a ∈ Bad (S ω))).card : ℝ)
      ≤ ∑ _ω : (∀ i, A i), θ * Fintype.card (A c) :=
    Finset.sum_le_sum fun ω _ => hB (S ω)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
  rcases Nat.eq_zero_or_pos (Fintype.card (A c)) with h0 | hpos
  · have hΩ : Fintype.card (∀ i, A i) = 0 := by
      rw [Fintype.card_pi]; exact Finset.prod_eq_zero (Finset.mem_univ c) h0
    have : (univ.filter (fun ω : (∀ i, A i) => ω c ∈ Bad (S ω))).card = 0 := by
      have := Finset.card_le_univ (univ.filter (fun ω : (∀ i, A i) => ω c ∈ Bad (S ω)))
      omega
    simp [this, hΩ]
  · have hpos' : (0:ℝ) < Fintype.card (A c) := by exact_mod_cast hpos
    refine le_of_mul_le_mul_right ?_ hpos'
    rw [h1, h2]
    linarith
open Classical in
theorem unif_real {Ω : Type} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (T : Set Ω) :
    (PMF.uniformOfFintype Ω).toMeasure.real T =
      ((univ.filter (fun ω => ω ∈ T)).card : ℝ) / Fintype.card Ω := by
  classical
  have h := PMF.toMeasure_uniformOfFintype_apply (α := Ω) (s := T) (Set.toFinite T).measurableSet
  rw [MeasureTheory.measureReal_def, h, ENNReal.toReal_div]
  simp [Fintype.card_subtype]
end HT
namespace HT
open Finset
structure Par where
  d' : ℕ
  m : ℕ
  β : ℝ
  L : ℝ
  ε : ℝ
  ρ : ℝ
  cube : Bool
  rand : Bool
  a0 : Fin (d' + 1) → ℝ
  r0 : ℝ
  x0 : EuclideanSpace ℝ (Fin (d' + 1))
noncomputable def qrandN (m n K : ℕ) (vals : Fin n → Fin (m + 1) → ℝ) (svals : Fin n → ℝ)
    (u : ℕ → ℕ) : ℝ :=
  qdet m n vals + ∑ i : Fin n, (svals i - qpoly m n vals i (qsamp n K i (u i))) / n
namespace Par
variable (P : Par)
abbrev d : ℕ := P.d' + 1
noncomputable def ν : ℝ := (P.m : ℝ) + 1 + P.β
open Classical in
noncomputable def K0 : ℕ :=
  if h : ∃ K : ℕ, (P.d : ℝ) * tE P.d P.m * P.L * (P.r0 * (2 / 3 : ℝ) ^ K) ^ ((P.m : ℝ) + P.β) ≤ P.ε / 8
  then Nat.find h else 0
noncomputable def T : ℕ := P.d * P.K0
noncomputable def Δs : ℝ := P.ε / (4 * ((P.T : ℝ) + 1))
noncomputable def epsT (t : ℕ) : ℝ := P.ε / 4 + t * P.Δs
noncomputable def rr (t : ℕ) : ℝ := P.r0 * (2 / 3 : ℝ) ^ (t / P.d)
noncomputable def eps0 (t : ℕ) : ℝ := P.rr t * P.Δs / 12
open Classical in
noncomputable def J (t : ℕ) : ℕ :=
  if h : ∃ J : ℕ, tE P.d' (P.m + 1) * P.L * (P.rr t / 2 ^ J) ^ P.ν ≤ P.eps0 t / 8 then Nat.find h else 0
noncomputable def tau (t : ℕ) : ℝ := P.eps0 t / (8 * lagC (P.m + 1) ^ P.d')
noncomputable def xi (t : ℕ) : ℝ := P.tau t / ((P.J t : ℝ) + 1)
noncomputable def lam (t ℓ : ℕ) : ℝ := Real.sqrt (P.d : ℝ) * P.rr t / 2 ^ ℓ
noncomputable def Mg (t ℓ : ℕ) : ℝ := P.L * P.lam t ℓ ^ P.ν
abbrev EIdx (t : ℕ) : Type := Σ ℓ : Fin (P.J t + 1), Fin 2 × (Fin P.d' → Fin ((P.m + 1) * 2 ^ (ℓ : ℕ) + 1))
abbrev SIdx : Type := Σ t : Fin P.T, P.EIdx t
noncomputable def theta : ℝ := P.ρ / (Fintype.card P.SIdx : ℝ)
noncomputable def Kexp : ℕ := ⌈1 / P.β⌉₊ + 1
noncomputable def Kg (n : ℕ) : ℕ := n ^ P.Kexp
def nOK (t ℓ n : ℕ) : Prop :=
  1 ≤ n ∧ (if P.rand then qbias P.m n (P.Kg n) P.β (P.Mg t ℓ) + qdev P.m n P.β (P.Mg t ℓ) P.theta ≤ P.xi t
    else qD P.m n P.β (P.Mg t ℓ) ≤ P.xi t)
open Classical in
noncomputable def nsub (t ℓ : ℕ) : ℕ := if h : ∃ n, P.nOK t ℓ n then Nat.find h else 1
abbrev Seed : Type := (c : P.SIdx) → (Fin (P.nsub c.1 c.2.1) → Fin (P.Kg (P.nsub c.1 c.2.1)))
structure St (P : Par) : Type where
  a : Fin (P.d' + 1) → ℝ
  b : Fin (P.d' + 1) → ℝ
  x : EuclideanSpace ℝ (Fin (P.d' + 1))
  G : (Fin (P.d' + 1) → Fin (P.m + 1)) → EuclideanSpace ℝ (Fin (P.d' + 1))
def jj (t : ℕ) : Fin P.d := ⟨t % P.d, Nat.mod_lt _ (Nat.succ_pos _)⟩
noncomputable def sepc (s : St P) (t : ℕ) (q : Fin 2) : ℝ :=
  s.a (P.jj t) + ((q : ℝ) + 1) * (s.b (P.jj t) - s.a (P.jj t)) / 3
noncomputable def pos (s : St P) (t ℓ : ℕ) (q : Fin 2) (k : Fin P.d' → ℕ) : E P.d :=
  WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) (P.jj t) (P.sepc s t q)
    (fun i => s.a ((P.jj t).succAbove i) + (k i : ℝ) *
      (s.b ((P.jj t).succAbove i) - s.a ((P.jj t).succAbove i)) / (((P.m : ℝ) + 1) * 2 ^ ℓ)))
noncomputable def par (s : St P) (t ℓ : ℕ) (q : Fin 2) (k : Fin P.d' → ℕ) : E P.d :=
  if ℓ = 0 then s.x else P.pos s t (ℓ - 1) q (fun i => k i / 2)
abbrev SepI (t : ℕ) : Type :=
  Σ ℓ : Fin (P.J t + 1), Fin (if t < P.T then 1 else 0) × Fin 2 ×
    (Fin P.d' → Fin ((P.m + 1) * 2 ^ (ℓ : ℕ) + 1)) × Fin (P.nsub t ℓ) × Fin (P.m + 2)
abbrev TermI (t : ℕ) : Type := Fin (if t = P.T then 1 else 0) × (Fin P.d → Fin (P.m + 1))
abbrev QI (t : ℕ) : Type := P.SepI t ⊕ P.TermI t
noncomputable def frac (smp : ℕ → ℕ) (n i : ℕ) (σ : Fin (P.m + 2)) : ℝ :=
  if h : (σ : ℕ) < P.m + 1 then qnode P.m n i ⟨σ, h⟩ else qsamp n (P.Kg n) i (smp i)
variable {Ω : Type}
noncomputable def smpOf (sampler : Ω → P.SIdx → ℕ → ℕ) (t : ℕ) (ω : Ω) (ℓ : Fin (P.J t + 1))
    (q : Fin 2) (k : Fin P.d' → Fin ((P.m + 1) * 2 ^ (ℓ : ℕ) + 1)) : ℕ → ℕ :=
  if ht : t < P.T then sampler ω ⟨⟨t, ht⟩, ℓ, q, k⟩ else fun _ => 0
noncomputable def query (sampler : Ω → P.SIdx → ℕ → ℕ) (t : ℕ) (ω : Ω) (s : St P) :
    P.QI t → E P.d
  | Sum.inl ⟨ℓ, _, q, k, i, σ⟩ =>
      P.par s t ℓ q (fun j => k j) + P.frac (P.smpOf sampler t ω ℓ q k) (P.nsub t ℓ) i σ •
        (P.pos s t ℓ q (fun j => k j) - P.par s t ℓ q (fun j => k j))
  | Sum.inr ⟨_, σ⟩ => WithLp.toLp 2 (fun c => s.a c + (s.b c - s.a c) * nd P.m (σ c))
noncomputable def est (sampler : Ω → P.SIdx → ℕ → ℕ) (t : ℕ) (ω : Ω) (s : St P)
    (A : P.QI t → E P.d) (ht : t < P.T) (ℓ : Fin (P.J t + 1)) (q : Fin 2)
    (k : Fin P.d' → Fin ((P.m + 1) * 2 ^ (ℓ : ℕ) + 1)) : ℝ :=
  let w := P.pos s t ℓ q (fun j => k j) - P.par s t ℓ q (fun j => k j)
  let h1 : Fin (if t < P.T then 1 else 0) := ⟨0, by simp [ht]⟩
  let vals : Fin (P.nsub t ℓ) → Fin (P.m + 1) → ℝ :=
    fun i σ => inner ℝ (A (Sum.inl ⟨ℓ, h1, q, k, i, σ.castSucc⟩)) w
  let svals : Fin (P.nsub t ℓ) → ℝ :=
    fun i => inner ℝ (A (Sum.inl ⟨ℓ, h1, q, k, i, Fin.last _⟩)) w
  if P.rand then qrandN P.m (P.nsub t ℓ) (P.Kg (P.nsub t ℓ)) vals svals (P.smpOf sampler t ω ℓ q k)
  else qdet P.m (P.nsub t ℓ) vals
noncomputable def val (sampler : Ω → P.SIdx → ℕ → ℕ) (t : ℕ) (ω : Ω) (s : St P)
    (A : P.QI t → E P.d) (ht : t < P.T) (ℓ : ℕ) (q : Fin 2) (k : Fin P.d' → ℕ) : ℝ :=
  ∑ l ∈ range (ℓ + 1), if hl : l < P.J t + 1 then
    P.est sampler t ω s A ht ⟨l, hl⟩ q
      (fun i => ⟨min (k i / 2 ^ (ℓ - l)) ((P.m + 1) * 2 ^ l), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
    else 0
noncomputable def cellw (s : St P) (t : ℕ) (i : Fin P.d') : ℝ :=
  (s.b ((P.jj t).succAbove i) - s.a ((P.jj t).succAbove i)) / 2 ^ (P.J t)
noncomputable def cellIdx (s : St P) (t : ℕ) (y : E P.d) (i : Fin P.d') : ℕ :=
  min ⌊(y ((P.jj t).succAbove i) - s.a ((P.jj t).succAbove i)) / P.cellw s t i⌋₊ (2 ^ (P.J t) - 1)
noncomputable def Fhat (sampler : Ω → P.SIdx → ℕ → ℕ) (t : ℕ) (ω : Ω) (s : St P)
    (A : P.QI t → E P.d) (ht : t < P.T) (q : Fin 2) (y : E P.d) : ℝ :=
  tmodel (P.m + 1)
    (fun i => s.a ((P.jj t).succAbove i) + (P.cellIdx s t y i : ℝ) * P.cellw s t i) (P.cellw s t)
    (fun σ => P.val sampler t ω s A ht (P.J t) q (fun i => (P.m + 1) * P.cellIdx s t y i + σ i))
    (fun i => y ((P.jj t).succAbove i))
noncomputable def phiHat (sampler : Ω → P.SIdx → ℕ → ℕ) (t : ℕ) (ω : Ω) (s : St P)
    (A : P.QI t → E P.d) (ht : t < P.T) (y : E P.d) : ℝ :=
  (if y (P.jj t) = P.sepc s t 0 then P.Fhat sampler t ω s A ht 0 y else P.Fhat sampler t ω s A ht 1 y) +
    P.epsT t * ‖y - s.x‖
def Esep (s : St P) (t : ℕ) : Set (E P.d) :=
  {y | (y (P.jj t) = P.sepc s t 0 ∨ y (P.jj t) = P.sepc s t 1) ∧
    ∀ i, i ≠ P.jj t → s.a i ≤ y i ∧ y i ≤ s.b i}
open Classical in
noncomputable def stepX (sampler : Ω → P.SIdx → ℕ → ℕ) (t : ℕ) (ω : Ω) (s : St P)
    (A : P.QI t → E P.d) (ht : t < P.T) : E P.d :=
  let ph := P.phiHat sampler t ω s A ht
  let zh := if h : ∃ z ∈ P.Esep s t, ∀ y ∈ P.Esep s t, ph z ≤ ph y + P.eps0 t / 2 then h.choose
    else s.x
  if ph zh ≤ -(P.eps0 t / 4) then zh else s.x
open Classical in
noncomputable def update (sampler : Ω → P.SIdx → ℕ → ℕ) (t : ℕ) (ω : Ω) (s : St P)
    (A : P.QI t → E P.d) : St P :=
  if ht : t < P.T then
    if s.a (P.jj t) + (s.b (P.jj t) - s.a (P.jj t)) / 2 ≤ P.stepX sampler t ω s A ht (P.jj t) then
      { s with a := Function.update s.a (P.jj t) (s.a (P.jj t) + (s.b (P.jj t) - s.a (P.jj t)) / 3),
               x := P.stepX sampler t ω s A ht }
    else
      { s with b := Function.update s.b (P.jj t) (s.b (P.jj t) - (s.b (P.jj t) - s.a (P.jj t)) / 3),
               x := P.stepX sampler t ω s A ht }
  else if hT : t = P.T then { s with G := fun σ => A (Sum.inr ⟨⟨0, by simp [hT]⟩, σ⟩) }
  else s
noncomputable def Qt (s : St P) (y : E P.d) : E P.d :=
  ∑ σ : Fin P.d → Fin (P.m + 1), (∏ c, lag P.m (σ c) ((y c - s.a c) / (s.b c - s.a c))) • s.G σ
def outOK (s : St P) (w : E P.d) : Prop :=
  w ∈ boxS s.a s.b ∧ ∀ y ∈ Xset P.cube, -(3 * P.ε / 4 * ‖y - w‖) ≤ inner ℝ (P.Qt s w) (y - w)
open Classical in
noncomputable def output (s : St P) : E P.d := if h : ∃ w, P.outOK s w then h.choose else s.x
noncomputable def init : St P := ⟨P.a0, fun i => P.a0 i + P.r0, P.x0, fun _ => 0⟩
noncomputable def machine (sampler : Ω → P.SIdx → ℕ → ℕ) : Machine P.d Ω where
  S := St P
  rounds := P.T + 1
  I := P.QI
  fI := fun _ => inferInstance
  init := P.init
  query := P.query sampler
  update := P.update sampler
  output := fun _ s => P.output s
def detSampler : Unit → P.SIdx → ℕ → ℕ := fun _ _ _ => 0
noncomputable def randSampler : P.Seed → P.SIdx → ℕ → ℕ :=
  fun ω c i => if h : i < P.nsub c.1 c.2.1 then (ω c ⟨i, h⟩ : ℕ) else 0
end Par
end HT
namespace HT
open Finset
namespace Par
variable (P : Par)
def Valid : Prop := 0 < P.β ∧ P.β ≤ 1 ∧ 0 ≤ P.L ∧ 0 < P.ε ∧ 0 < P.r0 ∧ 0 < P.ρ ∧ P.ρ < 1
noncomputable def sideL (t : ℕ) (i : Fin P.d) : ℝ :=
  P.r0 * (2 / 3 : ℝ) ^ (t / P.d + if (i : ℕ) < t % P.d then 1 else 0)
def WF (t : ℕ) (s : St P) : Prop :=
  (∀ i, s.b i - s.a i = P.sideL t i) ∧ s.x ∈ boxS s.a s.b ∧
    (P.cube = true → ∀ i, 0 ≤ s.a i ∧ s.b i ≤ 1)
variable {P}
theorem valid_pos (hV : P.Valid) : 0 < P.β ∧ P.β ≤ 1 ∧ 0 ≤ P.L ∧ 0 < P.ε ∧ 0 < P.r0 :=
  ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1⟩
open Filter in
theorem algwf_tend_inv_rpow {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (1 / (n : ℝ)) ^ c) atTop (nhds 0) := by
  have := (tendsto_one_div_atTop_nhds_zero_nat).rpow_const (p := c) (Or.inr hc.le)
  rwa [Real.zero_rpow hc.ne'] at this
open Filter in
theorem algwf_qD_tend (m : ℕ) {β : ℝ} (hβ : 0 < β) (M : ℝ) :
    Tendsto (fun n : ℕ => qD m n β M) atTop (nhds 0) := by
  have hc : 0 < (m : ℝ) + β := by have := Nat.cast_nonneg (α := ℝ) m; linarith
  have h := ((algwf_tend_inv_rpow hc).const_mul ((1 + lagC m) * M)).div_const (m.factorial : ℝ)
  rw [mul_zero, zero_div] at h
  exact h
open Filter in
theorem algwf_qdev_tend (m : ℕ) {β : ℝ} (hβ : 0 < β) (M θ : ℝ) :
    Tendsto (fun n : ℕ => qdev m n β M θ) atTop (nhds 0) := by
  have h2 := (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.log (2 / θ))).sqrt
  rw [Real.sqrt_zero] at h2
  have h := (algwf_qD_tend m hβ M).mul h2
  rw [mul_zero] at h
  exact h
open Filter in
theorem algwf_nK_tend (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) * ((n ^ k : ℕ) : ℝ)) atTop atTop := by
  have h := (tendsto_pow_atTop (α := ℝ) (Nat.succ_ne_zero k)).comp tendsto_natCast_atTop_atTop
  refine h.congr (fun n => ?_)
  simp [Function.comp, pow_succ, mul_comm]
open Filter in
theorem algwf_qbias_tend (m k : ℕ) {β : ℝ} (hβ : 0 < β) (M : ℝ) :
    Tendsto (fun n : ℕ => qbias m n (n ^ k) β M) atTop (nhds 0) := by
  unfold qbias
  by_cases hm : m = 0
  · simp only [hm, if_true]
    have h1 := (tendsto_inv_atTop_zero.comp (algwf_nK_tend k)).rpow_const (p := β) (Or.inr hβ.le)
    rw [Real.zero_rpow hβ.ne'] at h1
    have h := h1.const_mul M
    rw [mul_zero] at h
    refine h.congr (fun n => ?_)
    simp [Function.comp]
  · simp only [hm, if_false]
    have hc : 0 < (m : ℝ) - 1 + β := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
      linarith
    have h := (((algwf_tend_inv_rpow hc).const_mul M).mul_const
      (1 / ((m - 1).factorial : ℝ) + lagD m / (m.factorial : ℝ))).div_atTop (algwf_nK_tend k)
    exact h
theorem sideL_pos (hV : P.Valid) (t : ℕ) (i : Fin P.d) : 0 < P.sideL t i := by
  unfold sideL
  have := hV.2.2.2.2.1
  positivity
theorem sideL_le_rr (hV : P.Valid) (t : ℕ) (i : Fin P.d) : P.sideL t i ≤ P.rr t := by
  unfold sideL rr
  have := hV.2.2.2.2.1
  apply mul_le_mul_of_nonneg_left _ this.le
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)
theorem sideL_jj (t : ℕ) : P.sideL t (P.jj t) = P.rr t := by
  simp [sideL, jj, rr]
theorem algwf_exp_succ (t : ℕ) (i : Fin P.d) :
    ((t + 1) / P.d + if (i : ℕ) < (t + 1) % P.d then 1 else 0) =
      (t / P.d + if (i : ℕ) < t % P.d then 1 else 0) + if i = P.jj t then 1 else 0 := by
  have hd : 0 < P.d := Nat.succ_pos _
  have hdm := Nat.mod_add_div t P.d
  have hr := Nat.mod_lt t hd
  have hi := i.2
  have hij : i = P.jj t ↔ (i : ℕ) = t % P.d := by simp [Fin.ext_iff, jj]
  generalize t / P.d = q at hdm ⊢
  generalize t % P.d = r at hdm hr hij ⊢
  rcases Nat.lt_or_ge (r + 1) P.d with h | h
  · obtain ⟨h1, h2⟩ := (Nat.div_mod_unique hd).2 (⟨by omega, h⟩ : r + 1 + P.d * q = t + 1 ∧ r + 1 < P.d)
    rw [h1, h2]
    by_cases hh : (i : ℕ) = r
    · rw [if_pos (hij.2 hh)]; split_ifs <;> omega
    · rw [if_neg (fun h => hh (hij.1 h))]; split_ifs <;> omega
  · have hrd : r + 1 = P.d := by omega
    obtain ⟨h1, h2⟩ := (Nat.div_mod_unique hd).2
      (⟨by rw [Nat.mul_add, Nat.mul_one]; omega, hd⟩ : 0 + P.d * (q + 1) = t + 1 ∧ 0 < P.d)
    rw [h1, h2]
    by_cases hh : (i : ℕ) = r
    · rw [if_pos (hij.2 hh)]; split_ifs <;> omega
    · rw [if_neg (fun h => hh (hij.1 h))]; split_ifs <;> omega
theorem algwf_sideL_succ (t : ℕ) (i : Fin P.d) :
    P.sideL (t + 1) i = if i = P.jj t then 2 / 3 * P.sideL t i else P.sideL t i := by
  unfold sideL
  rw [algwf_exp_succ, pow_add]
  split_ifs <;> ring
theorem sideL_T (hV : P.Valid) (i : Fin P.d) : P.sideL P.T i = P.r0 * (2 / 3 : ℝ) ^ P.K0 := by
  have hd : 0 < P.d := Nat.succ_pos _
  unfold sideL T
  rw [Nat.mul_mod_right, Nat.mul_div_cancel_left _ hd]
  simp
theorem rr_pos (hV : P.Valid) (t : ℕ) : 0 < P.rr t := by
  unfold rr
  have := hV.2.2.2.2.1
  positivity
theorem Δs_pos (hV : P.Valid) : 0 < P.Δs := by
  unfold Δs
  have := hV.2.2.2.1
  positivity
theorem eps0_pos (hV : P.Valid) (t : ℕ) : 0 < P.eps0 t := by
  unfold eps0
  have := rr_pos hV t
  have := Δs_pos hV
  positivity
theorem xi_pos (hV : P.Valid) (t : ℕ) : 0 < P.xi t := by
  unfold xi tau lagC
  have := eps0_pos hV t
  positivity
theorem epsT_le (hV : P.Valid) (t : ℕ) (ht : t ≤ P.T) : P.epsT t ≤ P.ε / 2 := by
  have hΔ := Δs_pos hV
  have htr : (t : ℝ) ≤ (P.T : ℝ) + 1 := by
    have : (t : ℝ) ≤ P.T := by exact_mod_cast ht
    linarith
  have h1 : (t : ℝ) * P.Δs ≤ ((P.T : ℝ) + 1) * P.Δs := mul_le_mul_of_nonneg_right htr hΔ.le
  have h2 : ((P.T : ℝ) + 1) * P.Δs = P.ε / 4 := by
    unfold Δs
    have : (0 : ℝ) < (P.T : ℝ) + 1 := by positivity
    field_simp
  unfold epsT
  linarith
theorem epsT_succ (t : ℕ) : P.epsT (t + 1) = P.epsT t + P.Δs := by
  unfold epsT
  push_cast
  ring
theorem K0_spec (hV : P.Valid) :
    (P.d : ℝ) * tE P.d P.m * P.L * (P.r0 * (2 / 3 : ℝ) ^ P.K0) ^ ((P.m : ℝ) + P.β) ≤ P.ε / 8 := by
  obtain ⟨hβ, -, -, hε, -⟩ := hV
  have hc : 0 < (P.m : ℝ) + P.β := by have := Nat.cast_nonneg (α := ℝ) P.m; linarith
  have hex : ∃ K : ℕ, (P.d : ℝ) * tE P.d P.m * P.L * (P.r0 * (2 / 3 : ℝ) ^ K) ^ ((P.m : ℝ) + P.β)
      ≤ P.ε / 8 := by
    have h1 : Filter.Tendsto (fun K : ℕ => P.r0 * (2 / 3 : ℝ) ^ K) Filter.atTop (nhds 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
        (by norm_num)).const_mul P.r0
      rwa [mul_zero] at this
    have h2 := (h1.rpow_const (p := (P.m : ℝ) + P.β) (Or.inr hc.le)).const_mul
      ((P.d : ℝ) * tE P.d P.m * P.L)
    rw [Real.zero_rpow hc.ne', mul_zero] at h2
    exact (h2.eventually (eventually_le_nhds (by linarith : (0 : ℝ) < P.ε / 8))).exists
  unfold K0
  rw [dif_pos hex]
  exact Nat.find_spec hex
theorem J_spec (hV : P.Valid) (t : ℕ) :
    tE P.d' (P.m + 1) * P.L * (P.rr t / 2 ^ (P.J t)) ^ P.ν ≤ P.eps0 t / 8 := by
  have he := eps0_pos hV t
  have hν : 0 < P.ν := by
    unfold ν; have := Nat.cast_nonneg (α := ℝ) P.m; have := hV.1; linarith
  have hex : ∃ J : ℕ, tE P.d' (P.m + 1) * P.L * (P.rr t / 2 ^ J) ^ P.ν ≤ P.eps0 t / 8 := by
    have h1 : Filter.Tendsto (fun J : ℕ => P.rr t / (2 : ℝ) ^ J) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have h2 := (h1.rpow_const (p := P.ν) (Or.inr hν.le)).const_mul (tE P.d' (P.m + 1) * P.L)
    rw [Real.zero_rpow hν.ne', mul_zero] at h2
    exact (h2.eventually (eventually_le_nhds (by linarith : (0 : ℝ) < P.eps0 t / 8))).exists
  unfold J
  rw [dif_pos hex]
  exact Nat.find_spec hex
theorem theta_pos (hV : P.Valid) (t : ℕ) (ht : t < P.T) : 0 < P.theta ∧ P.theta < 1 := by
  obtain ⟨-, -, -, -, -, hρ, hρ1⟩ := hV
  have hc : 0 < Fintype.card P.SIdx :=
    Fintype.card_pos_iff.mpr ⟨⟨⟨t, ht⟩, 0, 0, fun _ => 0⟩⟩
  have hc' : (1 : ℝ) ≤ (Fintype.card P.SIdx : ℝ) := by exact_mod_cast hc
  unfold theta
  refine ⟨div_pos hρ (by linarith), ?_⟩
  exact lt_of_le_of_lt (div_le_self hρ.le hc') hρ1
theorem nsub_spec (hV : P.Valid) (t ℓ : ℕ) (ht : t < P.T) : P.nOK t ℓ (P.nsub t ℓ) := by
  classical
  have hxi := xi_pos hV t
  have hβ := hV.1
  have hex : ∃ n, P.nOK t ℓ n := by
    unfold nOK
    cases P.rand
    · simp only [Bool.false_eq_true, if_false]
      have h := algwf_qD_tend P.m hβ (P.Mg t ℓ)
      exact ((Filter.eventually_ge_atTop 1).and (h.eventually (eventually_le_nhds hxi))).exists
    · simp only [if_true]
      have h := (algwf_qbias_tend P.m P.Kexp hβ (P.Mg t ℓ)).add
        (algwf_qdev_tend P.m hβ (P.Mg t ℓ) P.theta)
      rw [add_zero] at h
      exact ((Filter.eventually_ge_atTop 1).and (h.eventually (eventually_le_nhds hxi))).exists
  unfold nsub
  rw [dif_pos hex]
  exact Nat.find_spec hex
theorem nsub_pos (t ℓ : ℕ) : 1 ≤ P.nsub t ℓ := by
  classical
  unfold nsub
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_refl _
theorem wf_init (hV : P.Valid) (hx0 : P.x0 ∈ boxS P.a0 (fun i => P.a0 i + P.r0))
    (hcube : P.cube = true → ∀ i, 0 ≤ P.a0 i ∧ P.a0 i + P.r0 ≤ 1) : P.WF 0 P.init := by
  refine ⟨fun i => ?_, hx0, hcube⟩
  simp [init, sideL]
theorem algwf_stepX_mem {Ω : Type} (sampler : Ω → P.SIdx → ℕ → ℕ) (t : ℕ) (ht : t < P.T) (ω : Ω)
    (s : St P) (A : P.QI t → E P.d) :
    P.stepX sampler t ω s A ht ∈ P.Esep s t ∨ P.stepX sampler t ω s A ht = s.x := by
  unfold stepX
  dsimp only
  split_ifs with h1 h2 h3
  · exact Or.inl h1.choose_spec.1
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
theorem wf_update {Ω : Type} (hV : P.Valid) (sampler : Ω → P.SIdx → ℕ → ℕ) (t : ℕ) (ht : t < P.T)
    (ω : Ω) (s : St P) (hs : P.WF t s) (A : P.QI t → E P.d) :
    P.WF (t + 1) (P.update sampler t ω s A) := by
  obtain ⟨hside, hx, hc⟩ := hs
  have hr : s.b (P.jj t) - s.a (P.jj t) = P.rr t := by rw [hside, sideL_jj]
  have hrpos := rr_pos hV t
  have hbox : P.stepX sampler t ω s A ht ∈ boxS s.a s.b := by
    rcases algwf_stepX_mem sampler t ht ω s A with h | h
    · obtain ⟨h1, h2⟩ := h
      intro i
      by_cases hi : i = P.jj t
      · subst hi
        unfold sepc at h1
        rcases h1 with h1 | h1 <;> rw [h1] <;> simp <;> constructor <;> linarith
      · exact h2 i hi
    · rw [h]; exact hx
  unfold update
  rw [dif_pos ht]
  generalize P.stepX sampler t ω s A ht = x' at hbox ⊢
  split_ifs with hcut
  · refine ⟨fun i => ?_, fun i => ?_, fun hcu i => ?_⟩
    · dsimp only
      rw [algwf_sideL_succ, Function.update_apply]
      split_ifs with hi
      · subst hi; rw [← hside]; linarith
      · exact hside i
    · dsimp only
      rw [Function.update_apply]
      split_ifs with hi
      · subst hi; exact ⟨by linarith, (hbox _).2⟩
      · exact hbox i
    · dsimp only
      rw [Function.update_apply]
      split_ifs with hi
      · subst hi; have := hc hcu (P.jj t); exact ⟨by linarith, this.2⟩
      · exact hc hcu i
  · push Not at hcut
    refine ⟨fun i => ?_, fun i => ?_, fun hcu i => ?_⟩
    · dsimp only
      rw [algwf_sideL_succ, Function.update_apply]
      split_ifs with hi
      · subst hi; rw [← hside]; linarith
      · exact hside i
    · dsimp only
      rw [Function.update_apply]
      split_ifs with hi
      · subst hi; exact ⟨(hbox _).1, by linarith⟩
      · exact hbox i
    · dsimp only
      rw [Function.update_apply]
      split_ifs with hi
      · subst hi; have := hc hcu (P.jj t); exact ⟨this.1, by linarith⟩
      · exact hc hcu i
theorem stepX_mem {Ω : Type} (sampler : Ω → P.SIdx → ℕ → ℕ) (t : ℕ) (ht : t < P.T) (ω : Ω)
    (s : St P) (A : P.QI t → E P.d) :
    P.stepX sampler t ω s A ht ∈ P.Esep s t ∨ P.stepX sampler t ω s A ht = s.x := by
  exact algwf_stepX_mem sampler t ht ω s A
theorem update_T {Ω : Type} (sampler : Ω → P.SIdx → ℕ → ℕ) (ω : Ω) (s : St P)
    (A : P.QI P.T → E P.d) :
    (P.update sampler P.T ω s A).a = s.a ∧ (P.update sampler P.T ω s A).b = s.b ∧
      (P.update sampler P.T ω s A).x = s.x ∧
      ∀ σ, (P.update sampler P.T ω s A).G σ = A (Sum.inr ⟨⟨0, by simp⟩, σ⟩) := by
  unfold update
  rw [dif_neg (lt_irrefl _), dif_pos rfl]
  exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
theorem update_lt {Ω : Type} (sampler : Ω → P.SIdx → ℕ → ℕ) (t : ℕ) (ht : t < P.T) (ω : Ω)
    (s : St P) (A : P.QI t → E P.d) :
    (P.update sampler t ω s A).x = P.stepX sampler t ω s A ht ∧
    (P.update sampler t ω s A).G = s.G := by
  unfold update
  rw [dif_pos ht]
  split_ifs
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
end Par
end HT


