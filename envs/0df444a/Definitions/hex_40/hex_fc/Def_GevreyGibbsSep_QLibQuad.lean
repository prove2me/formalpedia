-- Prove2me | Definitions.hex_40.hex_fc.Def_GevreyGibbsSep_QLibQuad
-- name    : GevreyGibbsSep_QLibQuad
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T13:15:32.046016+00:00
-- url     : https://prove2.me/theorems/40fc612d-2e8d-576a-a15e-bca6f69e942d
-- title:
--   Axis-path composite quadrature of the potential
-- statement:
--   Composite Newton–Cotes quadrature of the potential difference along coordinate axes.
--
--   Lagrange weights $\omega_0,\dots,\omega_n$ on the nodes $j/n$ are exact for polynomials of degree $\le n$ and satisfy $\sum_j|\omega_j|\le 6^n$. For $x\in[0,2\pi)^d$, the potential difference $V(x)-V(0)$ is the sum over $k$ of the integrals of $\partial_kV$ along the axis path $(x_1,\dots,x_{k-1},t,0,\dots,0)$. Applying the composite rule with $K$ pieces to each segment gives $Q(x)$ with
--   $$|Q(x)-(V(x)-V(0))|\le d\,2\pi(1+6^n)\Big(\frac{2\pi}{K}\Big)^{n+1}\frac{\xi\rho^{-(n+2)}((n+2)!)^s}{(n+1)!}$$
--   for $V$ with Gevrey seminorm $[V]_{s,\rho}\le\xi$. Parameters with $(n+1)K\le C_s(1+1/\rho)(ds+\log((1+1/\rho)/\eta))^s$ make this error at most $\eta$ when $\xi=\tfrac12$. Also $|\partial_kV|\le\xi/\rho$.
-- source:
--   arXiv:2608.24527, Provable Quantum-Classical Separation for Continuous Gibbs Sampling (STOC 2027 paper 68), Theorem 2 / Eq. (8): quantum upper bound via Grover-amplified rejection sampling; supporting library for the child theorem GevreyGibbsSep.quantum_upper_bound

import Mathlib
import Definitions.hex_29.hex_57.Def_GevreyGibbsSep_partialDeriv
import Definitions.hex_35.hex_c4.Def_GevreyGibbsSep_iterPartial
import Definitions.hex_ed.hex_86.Def_GevreyGibbsSep_InDotGevrey
import Definitions.hex_57.hex_d8.Def_GevreyGibbsSep_IsPeriodicSmooth
import Definitions.hex_d1.hex_cb.Def_GevreyGibbsSep_periodCube

section
open Polynomial Finset

namespace GevreyGibbsSep.QQ

theorem prod_dist_range (n i : ℕ) (hi : i ≤ n) :
    ∏ m ∈ range (n + 1), (if m = i then (1 : ℝ) else |(i : ℝ) - m|)
      = (i.factorial : ℝ) * ((n - i).factorial : ℝ) := by
  rw [← Finset.prod_range_mul_prod_Ico _ (by omega : i ≤ n + 1)]
  rw [Finset.prod_eq_prod_Ico_succ_bot (by omega : i < n + 1)]
  have h1 : ∏ m ∈ range i, (if m = i then (1 : ℝ) else |(i : ℝ) - m|) = (i.factorial : ℝ) := by
    have : ∀ m ∈ range i, (if m = i then (1 : ℝ) else |(i : ℝ) - m|)
        = (((i - 1 - m : ℕ) + 1 : ℕ) : ℝ) := by
      intro m hm
      rw [Finset.mem_range] at hm
      rw [if_neg (by omega)]
      have : ((i - 1 - m : ℕ) + 1 : ℕ) = i - m := by omega
      rw [this, Nat.cast_sub hm.le, abs_of_nonneg (by
        have : (m : ℝ) ≤ i := by exact_mod_cast hm.le
        linarith)]
    rw [Finset.prod_congr rfl this]
    rw [Finset.prod_range_reflect (fun j => (((j + 1 : ℕ)) : ℝ)) i]
    rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have h2 : ∏ m ∈ Ico (i + 1) (n + 1), (if m = i then (1 : ℝ) else |(i : ℝ) - m|)
      = ((n - i).factorial : ℝ) := by
    rw [Finset.prod_Ico_eq_prod_range]
    have : ∀ k ∈ range (n + 1 - (i + 1)),
        (if i + 1 + k = i then (1 : ℝ) else |(i : ℝ) - ((i + 1 + k : ℕ) : ℝ)|)
          = ((k + 1 : ℕ) : ℝ) := by
      intro k _
      rw [if_neg (by omega)]
      push_cast
      rw [show (i : ℝ) - (i + 1 + k) = -(k + 1) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
    rw [Finset.prod_congr rfl this, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
    congr 2; omega
  rw [h1, h2]; simp

theorem prod_dist_fin (n : ℕ) (i : Fin (n + 1)) :
    ∏ j ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|
      = ((i : ℕ).factorial : ℝ) * ((n - i).factorial : ℝ) := by
  rw [← prod_dist_range n i (by omega)]
  rw [← Fin.prod_univ_eq_prod_range (fun m => (if m = (i : ℕ) then (1 : ℝ) else |(i : ℝ) - m|))]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [if_true, one_mul]
  apply Finset.prod_congr rfl
  intro j hj
  rw [if_neg]
  intro h; exact (Finset.mem_erase.1 hj).1 (Fin.ext h)

noncomputable def node (n : ℕ) (j : Fin (n + 1)) : ℝ := ((j : ℕ) : ℝ) / n

theorem node_mem (n : ℕ) (hn : 1 ≤ n) (j : Fin (n + 1)) : node n j ∈ Set.Icc (0 : ℝ) 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hj : ((j : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.lt_succ_iff.1 j.2)
  refine ⟨by unfold node; positivity, ?_⟩
  unfold node; rw [div_le_one hn']; exact hj

theorem node_injOn (n : ℕ) (hn : 1 ≤ n) : Set.InjOn (node n) (Finset.univ : Finset (Fin (n+1))) := by
  intro i _ j _ h
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold node at h
  rw [div_left_inj' hn'] at h
  exact Fin.ext (by exact_mod_cast h)

theorem basis_bound (n : ℕ) (hn : 1 ≤ n) (i : Fin (n + 1)) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |(Lagrange.basis Finset.univ (node n) i).eval t|
      ≤ (n : ℝ) ^ n / (((i : ℕ).factorial : ℝ) * ((n - i).factorial : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Lagrange.basis, Polynomial.eval_prod, Finset.abs_prod]
  have hfact := prod_dist_fin n i
  have hcard : ((Finset.univ : Finset (Fin (n + 1))).erase i).card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  have hpos : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))).erase i,
      0 < |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
    intro j hj
    apply abs_pos.2
    intro h
    have : (i : ℕ) = (j : ℕ) := by
      have := sub_eq_zero.1 h; exact_mod_cast this
    exact (Finset.mem_erase.1 hj).1 (Fin.ext this).symm
  calc ∏ j ∈ Finset.univ.erase i, |eval t (Lagrange.basisDivisor (node n i) (node n j))|
      ≤ ∏ j ∈ Finset.univ.erase i, ((n : ℝ) / |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) := by
        apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
        intro j hj
        rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, abs_mul]
        have hvj := node_mem n hn j
        have h1 : |t - node n j| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hvj.1, hvj.2]
        have h2 : |(node n i - node n j)⁻¹| = (n : ℝ) / |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
          unfold node
          rw [← sub_div, inv_div, abs_div, abs_of_pos hn']
        rw [h2]
        have : 0 ≤ (n : ℝ) / |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by positivity
        nlinarith [abs_nonneg (t - node n j)]
    _ = (n : ℝ) ^ n / (((i : ℕ).factorial : ℝ) * ((n - i).factorial : ℝ)) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, hcard, hfact]

theorem sum_basis_bound (n : ℕ) :
    ∑ i : Fin (n + 1), (n : ℝ) ^ n / (((i : ℕ).factorial : ℝ) * ((n - i).factorial : ℝ))
      ≤ 6 ^ n := by
  have hf : ∀ i : Fin (n + 1), (n : ℝ) ^ n / (((i : ℕ).factorial : ℝ) * ((n - i).factorial : ℝ))
      = (n : ℝ) ^ n / (n.factorial : ℝ) * (n.choose i : ℝ) := by
    intro i
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.1 i.2)
    have h' : (n.choose i : ℝ) * ((i : ℕ).factorial : ℝ) * ((n - i).factorial : ℝ)
        = (n.factorial : ℝ) := by exact_mod_cast h
    have hpos1 : (0 : ℝ) < (i : ℕ).factorial := by exact_mod_cast Nat.factorial_pos _
    have hpos2 : (0 : ℝ) < (n - i).factorial := by exact_mod_cast Nat.factorial_pos _
    have hpos3 : (0 : ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 i.2)
    rw [← h']; field_simp
  simp_rw [hf]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => (n.choose i : ℝ))]
  have hs : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [hs]
  have he : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ 3 ^ n := by
    calc (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp n := Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n
      _ = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ 3 ^ n := by
        apply pow_le_pow_left₀ (Real.exp_pos 1).le
        have := Real.exp_one_lt_d9; linarith
  calc (n : ℝ) ^ n / (n.factorial : ℝ) * 2 ^ n ≤ 3 ^ n * 2 ^ n := by gcongr
    _ = 6 ^ n := by rw [← mul_pow]; norm_num

theorem lagrange_weights (n : ℕ) (hn : 1 ≤ n) : ∃ ω : Fin (n + 1) → ℝ, (∑ j, |ω j|) ≤ 6 ^ n ∧
    ∀ P : Polynomial ℝ, P.natDegree ≤ n →
      ∑ j : Fin (n + 1), ω j * P.eval ((j : ℝ) / n) = ∫ t in (0:ℝ)..1, P.eval t := by
  refine ⟨fun i => ∫ t in (0:ℝ)..1, (Lagrange.basis Finset.univ (node n) i).eval t, ?_, ?_⟩
  · refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) (sum_basis_bound n)
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
      (f := fun t => (Lagrange.basis Finset.univ (node n) i).eval t)
      (C := (n : ℝ) ^ n / (((i : ℕ).factorial : ℝ) * ((n - i).factorial : ℝ))) (by
        intro t ht
        rw [Set.uIoc_of_le zero_le_one] at ht
        exact basis_bound n hn i t ⟨ht.1.le, ht.2⟩)
    simpa using this
  · intro P hP
    have hdeg : P.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt (Polynomial.degree_le_natDegree)
        (by exact_mod_cast Nat.lt_succ_of_le hP)
    have hP' := Lagrange.eq_interpolate (node_injOn n hn) hdeg
    have hev : ∀ t, P.eval t = ∑ i : Fin (n + 1),
        P.eval (node n i) * (Lagrange.basis Finset.univ (node n) i).eval t := by
      intro t
      conv_lhs => rw [hP']
      rw [Lagrange.interpolate_apply, eval_finsetSum]
      simp only [eval_mul, eval_C]
    have hI : (∫ t in (0:ℝ)..1, P.eval t) = ∫ t in (0:ℝ)..1, ∑ i : Fin (n + 1),
        P.eval (node n i) * (Lagrange.basis Finset.univ (node n) i).eval t := by
      congr 1; funext t; exact hev t
    rw [hI, intervalIntegral.integral_finsetSum (fun i _ => by
      apply Continuous.intervalIntegrable; fun_prop)]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul]
    unfold node; ring

theorem taylor_rem (f : ℝ → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (n : ℕ) (c h x Cb : ℝ)
    (hx : x ∈ Set.Icc c (c + h)) (hCb : ∀ t ∈ Set.Icc c (c + h), |iteratedDeriv (n + 1) f t| ≤ Cb) :
    |f x - ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f c / (k.factorial : ℝ) * (x - c) ^ k|
      ≤ Cb * h ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hh : 0 ≤ h := by linarith [hx.1, hx.2]
  have hC0 : 0 ≤ Cb := le_trans (abs_nonneg _) (hCb c ⟨le_rfl, by linarith⟩)
  rcases eq_or_lt_of_le hx.1 with hcx | hcx
  · subst hcx
    rw [Finset.sum_range_succ']
    simp
    positivity
  · have hfn : ∀ m : ℕ, ContDiff ℝ m f := fun m => contDiff_infty.1 hf m
    have hU : Set.uIcc c x = Set.Icc c x := Set.uIcc_of_le hcx.le
    have hUo : Set.uIoo c x = Set.Ioo c x := Set.uIoo_of_le hcx.le
    have hW : ∀ m : ℕ, ∀ y ∈ Set.Icc c x,
        iteratedDerivWithin m f (Set.Icc c x) y = iteratedDeriv m f y :=
      fun m y hy => iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hcx)
        ((hfn m).contDiffAt) hy
    obtain ⟨x', hx', heq⟩ := taylor_mean_remainder_lagrange (f := f) (n := n) hcx.ne
      (by rw [hU]; exact (hfn n).contDiffOn)
      (by
        rw [hU, hUo]
        exact ((hfn (n + 1)).differentiable_iteratedDeriv' n).differentiableOn.congr
          (fun y hy => hW n y (Set.Ioo_subset_Icc_self hy)))
    rw [hUo] at hx'
    rw [hU, taylor_within_apply] at heq
    have hsum : ∑ k ∈ Finset.range (n + 1),
        (((k.factorial : ℝ))⁻¹ * (x - c) ^ k) • iteratedDerivWithin k f (Set.Icc c x) c
        = ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f c / (k.factorial : ℝ) * (x - c) ^ k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hW k c ⟨le_rfl, hcx.le⟩, smul_eq_mul]; ring
    rw [hsum, hW (n + 1) x' (Set.Ioo_subset_Icc_self hx')] at heq
    rw [heq, abs_div, abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.2 hcx.le) _),
      abs_of_pos (by exact_mod_cast Nat.factorial_pos _ : (0:ℝ) < ((n + 1).factorial : ℝ))]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul (hCb x' ⟨hx'.1.le, by linarith [hx'.2, hx.2]⟩)
      (pow_le_pow_left₀ (sub_nonneg.2 hcx.le) (by linarith [hx.2]) _)
      (pow_nonneg (sub_nonneg.2 hcx.le) _) hC0

theorem piece (n : ℕ) (hn : 1 ≤ n) (ω : Fin (n + 1) → ℝ) (hω1 : ∑ j, |ω j| ≤ 6 ^ n)
    (hω : ∀ P : Polynomial ℝ, P.natDegree ≤ n →
      ∑ j, ω j * P.eval ((j : ℝ) / n) = ∫ t in (0:ℝ)..1, P.eval t)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (c h : ℝ) (hh : 0 ≤ h) (Cb : ℝ)
    (hCb : ∀ t ∈ Set.Icc c (c + h), |iteratedDeriv (n + 1) f t| ≤ Cb) :
    |(∫ t in c..(c + h), f t) - ∑ j : Fin (n + 1), h * ω j * f (c + (j : ℝ) / n * h)|
      ≤ h * (1 + 6 ^ n) * (Cb * h ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
  rcases eq_or_lt_of_le hh with h0 | hpos
  · subst h0; simp
  set T : ℝ → ℝ := fun x =>
    ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f c / (k.factorial : ℝ) * (x - c) ^ k with hTdef
  set M : ℝ := Cb * h ^ (n + 1) / ((n + 1).factorial : ℝ) with hMdef
  have hC0 : 0 ≤ Cb := le_trans (abs_nonneg _) (hCb c ⟨le_rfl, by linarith⟩)
  have hM0 : 0 ≤ M := by positivity
  have hTc : Continuous T := by rw [hTdef]; fun_prop
  have hfc : Continuous f := hf.continuous
  set P : Polynomial ℝ := ∑ k ∈ Finset.range (n + 1),
    C (iteratedDeriv k f c / (k.factorial : ℝ) * h ^ k) * X ^ k with hPdef
  have hPdeg : P.natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro k hk
    exact (natDegree_C_mul_X_pow_le _ k).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  have hPev : ∀ u, P.eval u = T (c + u * h) := by
    intro u
    rw [hPdef, hTdef, eval_finsetSum]
    apply Finset.sum_congr rfl
    intro k _
    rw [eval_mul, eval_C, eval_pow, eval_X]
    ring
  have hIT : (∫ t in c..(c + h), T t) = h * ∫ u in (0:ℝ)..1, P.eval u := by
    have : (∫ u in (0:ℝ)..1, P.eval u) = ∫ u in (0:ℝ)..1, T (c + h * u) := by
      congr 1; funext u; rw [hPev, mul_comm u h]
    rw [this, intervalIntegral.integral_comp_add_mul _ hpos.ne', smul_eq_mul, mul_zero, mul_one,
      add_zero, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  have hQT : ∑ j : Fin (n + 1), h * ω j * T (c + (j : ℝ) / n * h) = ∫ t in c..(c + h), T t := by
    rw [hIT, ← hω P hPdeg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hPev]; ring
  have hsplit : (∫ t in c..(c + h), f t) - ∑ j : Fin (n + 1), h * ω j * f (c + (j : ℝ) / n * h)
      = (∫ t in c..(c + h), (f t - T t))
        - ∑ j : Fin (n + 1), h * ω j * (f (c + (j : ℝ) / n * h) - T (c + (j : ℝ) / n * h)) := by
    rw [intervalIntegral.integral_sub (hfc.intervalIntegrable _ _) (hTc.intervalIntegrable _ _),
      ← hQT]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  have hI : |∫ t in c..(c + h), (f t - T t)| ≤ M * h := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := c + h)
      (f := fun t => f t - T t) (C := M) (by
        intro t ht
        rw [Set.uIoc_of_le (by linarith)] at ht
        exact taylor_rem f hf n c h t Cb ⟨ht.1.le, ht.2⟩ hCb)
    simpa [abs_of_pos hpos] using this
  have hS : |∑ j : Fin (n + 1), h * ω j * (f (c + (j : ℝ) / n * h) - T (c + (j : ℝ) / n * h))|
      ≤ h * 6 ^ n * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Fin (n + 1), |h * ω j * (f (c + (j : ℝ) / n * h) - T (c + (j : ℝ) / n * h))|
        ≤ ∑ j : Fin (n + 1), h * |ω j| * M := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul, abs_mul, abs_of_pos hpos]
          have hn' : (0 : ℝ) < n := by exact_mod_cast hn
          have hj0 : (0 : ℝ) ≤ (j : ℝ) / n := by positivity
          have hj1 : (j : ℝ) / n ≤ 1 := by
            rw [div_le_one hn']; exact_mod_cast Nat.lt_succ_iff.1 j.2
          have := taylor_rem f hf n c h (c + (j : ℝ) / n * h) Cb
            ⟨by nlinarith, by nlinarith⟩ hCb
          gcongr
      _ = h * (∑ j, |ω j|) * M := by rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ h * 6 ^ n * M := by gcongr
  calc _ ≤ |∫ t in c..(c + h), (f t - T t)|
        + |∑ j : Fin (n + 1), h * ω j * (f (c + (j : ℝ) / n * h) - T (c + (j : ℝ) / n * h))| :=
          abs_sub _ _
    _ ≤ M * h + h * 6 ^ n * M := add_le_add hI hS
    _ = h * (1 + 6 ^ n) * M := by ring

theorem composite_quad (n : ℕ) (hn : 1 ≤ n) (ω : Fin (n + 1) → ℝ) (hω1 : ∑ j, |ω j| ≤ 6 ^ n)
    (hω : ∀ P : Polynomial ℝ, P.natDegree ≤ n →
      ∑ j, ω j * P.eval ((j : ℝ) / n) = ∫ t in (0:ℝ)..1, P.eval t)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (a H : ℝ) (hH : 0 ≤ H) (K : ℕ)
    (hK : 1 ≤ K) (Cb : ℝ)
    (hCb : ∀ t ∈ Set.Icc a (a + H), |iteratedDeriv (n + 1) f t| ≤ Cb) :
    |(∫ t in a..(a + H), f t) - ∑ p : Fin K, ∑ j : Fin (n + 1),
        (H / K) * ω j * f (a + ((p : ℝ) + (j : ℝ) / n) * (H / K))|
      ≤ H * (1 + 6 ^ n) * (H / K) ^ (n + 1) / (n + 1).factorial * Cb := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set h : ℝ := H / K with hhdef
  have hh : 0 ≤ h := by positivity
  have hKh : (K : ℝ) * h = H := by rw [hhdef]; field_simp
  have hint : (∫ t in a..(a + H), f t)
      = ∑ p ∈ Finset.range K, ∫ t in (a + p * h)..(a + p * h + h), f t := by
    have := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := MeasureTheory.volume)
      (a := fun k : ℕ => a + k * h) (n := K)
      (fun k _ => hf.continuous.intervalIntegrable _ _)
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one] at this
    rw [hKh] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro k _
    congr 1; ring
  have hsum : ∑ p : Fin K, ∑ j : Fin (n + 1), h * ω j * f (a + ((p : ℝ) + (j : ℝ) / n) * h)
      = ∑ p ∈ Finset.range K, ∑ j : Fin (n + 1), h * ω j * f (a + p * h + (j : ℝ) / n * h) := by
    rw [Fin.sum_univ_eq_sum_range (fun p : ℕ =>
      ∑ j : Fin (n + 1), h * ω j * f (a + ((p : ℝ) + (j : ℝ) / n) * h)) K]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro j _
    congr 2; ring
  rw [hint, hsum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p ∈ Finset.range K, |(∫ t in (a + p * h)..(a + p * h + h), f t)
        - ∑ j : Fin (n + 1), h * ω j * f (a + p * h + (j : ℝ) / n * h)|
      ≤ ∑ p ∈ Finset.range K, h * (1 + 6 ^ n) * (Cb * h ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpK : (p : ℝ) + 1 ≤ K := by
          have := Finset.mem_range.1 hp; exact_mod_cast this
        apply piece n hn ω hω1 hω f hf (a + p * h) h hh Cb
        intro t ht
        apply hCb
        have hp0 : (0 : ℝ) ≤ p := by positivity
        constructor
        · nlinarith [ht.1]
        · nlinarith [ht.2]
    _ = H * (1 + 6 ^ n) * h ^ (n + 1) / (n + 1).factorial * Cb := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hKh]; ring

theorem flatMap_single_aux {d : ℕ} (k : Fin d) (m : ℕ) (L : List (Fin d)) (hL : L.Nodup)
    (hk : k ∈ L) :
    L.flatMap (fun i => List.replicate ((Pi.single k m : Fin d → ℕ) i) i) = List.replicate m k := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hk
  have hnd := hL
  rw [List.nodup_append] at hnd
  have hk1 : k ∉ l1 := fun h => hnd.2.2 k h k (List.mem_cons_self) rfl
  have hk2 : k ∉ l2 := (List.nodup_cons.1 hnd.2.1).1
  have h0 : ∀ l : List (Fin d), k ∉ l → l.flatMap (fun i => List.replicate ((Pi.single k m : Fin d → ℕ) i) i) = [] := by
    intro l hl
    rw [List.flatMap_eq_nil_iff]
    intro x hx
    have : x ≠ k := fun h => hl (h ▸ hx)
    simp [this]
  rw [List.flatMap_append, List.flatMap_cons, h0 l1 hk1, h0 l2 hk2]
  simp

theorem partialDeriv_single {d : ℕ} (k : Fin d) (m : ℕ) (V : (Fin d → ℝ) → ℝ) :
    partialDeriv (Pi.single k m) V = iterPartial (List.replicate m k) V := by
  unfold partialDeriv
  rw [flatMap_single_aux k m _ (List.nodup_finRange d) (List.mem_finRange k)]

theorem iterPartial_replicate_succ {d : ℕ} (k : Fin d) (m : ℕ) (V : (Fin d → ℝ) → ℝ) :
    iterPartial (List.replicate (m + 1) k) V
      = fun x => fderiv ℝ (iterPartial (List.replicate m k) V) x (Pi.single k 1) := by
  rw [List.replicate_succ]; rfl

theorem fderiv_apply_smooth {d : ℕ} (G : (Fin d → ℝ) → ℝ)
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (v : Fin d → ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => fderiv ℝ G x v) := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ G) :=
    hG.fderiv_right (by exact_mod_cast le_rfl)
  exact h1.clm_apply contDiff_const

theorem iterPartial_replicate_smooth {d : ℕ} (k : Fin d) (V : (Fin d → ℝ) → ℝ)
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V) (m : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (iterPartial (List.replicate m k) V) := by
  induction m with
  | zero => simpa [iterPartial] using hV
  | succ m ih => rw [iterPartial_replicate_succ]; exact fderiv_apply_smooth _ ih _

theorem line_hasDerivAt {d : ℕ} (G : (Fin d → ℝ) → ℝ)
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (k : Fin d) (y : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun t => G (Function.update y k t))
      (fderiv ℝ G (Function.update y k t) (Pi.single k 1)) t := by
  have hd : DifferentiableAt ℝ G (Function.update y k t) :=
    (hG.differentiable (by simp)).differentiableAt
  exact hd.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update y k t)

theorem axis_deriv {d : ℕ} (V : (Fin d → ℝ) → ℝ) (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (k : Fin d) (y : Fin d → ℝ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun t => fderiv ℝ V (Function.update y k t) (Pi.single k 1)) t
      = partialDeriv (Pi.single k (n + 1)) V (Function.update y k t) := by
  rw [partialDeriv_single]
  revert t
  rw [← funext_iff]
  induction n with
  | zero =>
    rw [iteratedDeriv_zero]
    funext t
    rw [iterPartial_replicate_succ]
    rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [(line_hasDerivAt _ (iterPartial_replicate_smooth k V hV (n + 1)) k y t).deriv,
      iterPartial_replicate_succ k (n + 1)]

theorem axis_ftc {d : ℕ} (V : (Fin d → ℝ) → ℝ) (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (k : Fin d) (y : Fin d → ℝ) (a b : ℝ) :
    ∫ t in a..b, fderiv ℝ V (Function.update y k t) (Pi.single k 1)
      = V (Function.update y k b) - V (Function.update y k a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _; exact line_hasDerivAt V hV k y t
  · apply Continuous.intervalIntegrable
    have h1 := fderiv_apply_smooth V hV (Pi.single k 1)
    exact h1.continuous.comp (continuous_const.update k continuous_id)

theorem gevrey_single (s ξ ρ : ℝ) {d : ℕ} (V : (Fin d → ℝ) → ℝ) (hG : InDotGevrey s ξ ρ V)
    (k : Fin d) (m : ℕ) (hm : 1 ≤ m) (x : Fin d → ℝ) :
    |iterPartial (List.replicate m k) V x| * ρ ^ m ≤ ξ * ((m.factorial : ℕ) : ℝ) ^ s := by
  have h := hG (Pi.single k m) (by
    intro h0; have := congrFun h0 k; simp at this; omega) x
  rw [partialDeriv_single, Finset.sum_pi_single'] at h
  simp only [Finset.mem_univ, if_true] at h
  have hp : (∏ i, ((Pi.single k m : Fin d → ℕ) i).factorial) = m.factorial := by
    rw [Finset.prod_eq_single k]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [hp] at h
  exact h

theorem gradient_bound (s ξ ρ : ℝ) (hρ : 0 < ρ) {d : ℕ} (V : (Fin d → ℝ) → ℝ)
    (hG : InDotGevrey s ξ ρ V) (x : Fin d → ℝ) (k : Fin d) :
    |fderiv ℝ V x (Pi.single k 1)| ≤ ξ / ρ := by
  have h := gevrey_single s ξ ρ V hG k 1 le_rfl x
  rw [iterPartial_replicate_succ] at h
  simp only [Nat.factorial_one, Nat.cast_one, Real.one_rpow, mul_one, pow_one] at h
  rw [le_div_iff₀ hρ]
  exact h

def pathPt {d : ℕ} (x : Fin d → ℝ) (k : Fin d) (t : ℝ) : Fin d → ℝ :=
  fun i => if i < k then x i else if i = k then t else 0

noncomputable def quadPot {d : ℕ} (n K : ℕ) (ω : Fin (n + 1) → ℝ)
    (D : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ k, ∑ p : Fin K, ∑ j : Fin (n + 1),
    (x k / K) * ω j * D (pathPt x k (((p : ℝ) + (j : ℝ) / n) * (x k / K))) k

def prefixPt {d : ℕ} (x : Fin d → ℝ) (m : ℕ) : Fin d → ℝ :=
  fun i => if (i : ℕ) < m then x i else 0

theorem pathPt_eq {d : ℕ} (x : Fin d → ℝ) (k : Fin d) (t : ℝ) :
    pathPt x k t = Function.update (prefixPt x k) k t := by
  funext i
  unfold pathPt prefixPt
  rw [Function.update_apply]
  by_cases hik : i = k
  · subst hik; simp
  · simp only [hik, if_false]
    by_cases hlt : i < k
    · rw [if_pos hlt, if_pos (Fin.lt_def.1 hlt)]
    · rw [if_neg hlt, if_neg (fun h => hlt (Fin.lt_def.2 h))]

theorem prefix_update_zero {d : ℕ} (x : Fin d → ℝ) (k : Fin d) :
    Function.update (prefixPt x k) k 0 = prefixPt x k := by
  funext i
  rw [Function.update_apply]
  by_cases hik : i = k
  · subst hik; simp [prefixPt]
  · rw [if_neg hik]

theorem prefix_update_x {d : ℕ} (x : Fin d → ℝ) (k : Fin d) :
    Function.update (prefixPt x k) k (x k) = prefixPt x ((k : ℕ) + 1) := by
  funext i
  rw [Function.update_apply]
  by_cases hik : i = k
  · subst hik; simp [prefixPt]
  · rw [if_neg hik]
    have hne : (i : ℕ) ≠ k := fun h => hik (Fin.ext h)
    unfold prefixPt
    by_cases hlt : (i : ℕ) < k
    · rw [if_pos hlt, if_pos (by omega)]
    · rw [if_neg hlt, if_neg (by omega)]

theorem telescope_prefix {d : ℕ} (V : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    V x - V 0 = ∑ k : Fin d,
      (V (Function.update (prefixPt x k) k (x k)) - V (Function.update (prefixPt x k) k 0)) := by
  have h1 : ∀ k : Fin d, (V (Function.update (prefixPt x k) k (x k))
      - V (Function.update (prefixPt x k) k 0))
      = V (prefixPt x ((k : ℕ) + 1)) - V (prefixPt x k) := by
    intro k; rw [prefix_update_x, prefix_update_zero]
  rw [Finset.sum_congr rfl (fun k _ => h1 k)]
  rw [Fin.sum_univ_eq_sum_range (fun m => V (prefixPt x (m + 1)) - V (prefixPt x m)) d,
    Finset.sum_range_sub (fun m => V (prefixPt x m))]
  have hd : prefixPt x d = x := by funext i; simp [prefixPt, i.2]
  have h0 : prefixPt x 0 = 0 := by funext i; simp [prefixPt]
  rw [hd, h0]

theorem quadPot_error (s ξ ρ : ℝ) (hs : 1 < s) (hξ : 0 < ξ) (hρ : 0 < ρ) {d : ℕ}
    (V : (Fin d → ℝ) → ℝ) (hV : IsPeriodicSmooth V) (hG : InDotGevrey s ξ ρ V)
    (n K : ℕ) (hn : 1 ≤ n) (hK : 1 ≤ K) (ω : Fin (n + 1) → ℝ) (hω1 : ∑ j, |ω j| ≤ 6 ^ n)
    (hω : ∀ P : Polynomial ℝ, P.natDegree ≤ n →
      ∑ j, ω j * P.eval ((j : ℝ) / n) = ∫ t in (0:ℝ)..1, P.eval t)
    (x : Fin d → ℝ) (hx : x ∈ periodCube d) :
    |quadPot n K ω (fun y k => fderiv ℝ V y (Pi.single k 1)) x - (V x - V 0)|
      ≤ d * (2 * Real.pi) * (1 + 6 ^ n) * (2 * Real.pi / K) ^ (n + 1) / (n + 1).factorial
        * (ξ * (ρ⁻¹) ^ (n + 2) * ((n + 2).factorial : ℝ) ^ s) := by
  obtain ⟨hVs, _⟩ := hV
  set Cb : ℝ := ξ * (ρ⁻¹) ^ (n + 2) * ((n + 2).factorial : ℝ) ^ s with hCbdef
  have hCb0 : 0 ≤ Cb := by positivity
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  rw [telescope_prefix V x]
  unfold quadPot
  simp_rw [pathPt_eq]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k : Fin d,
      |∑ p : Fin K, ∑ j : Fin (n + 1), (x k / K) * ω j *
          fderiv ℝ V (Function.update (prefixPt x k) k (((p : ℝ) + (j : ℝ) / n) * (x k / K)))
            (Pi.single k 1)
        - (V (Function.update (prefixPt x k) k (x k)) - V (Function.update (prefixPt x k) k 0))|
      ≤ (2 * Real.pi) * (1 + 6 ^ n) * (2 * Real.pi / K) ^ (n + 1) / (n + 1).factorial * Cb := by
    intro k
    have hxk := hx k (Set.mem_univ k)
    have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun t => fderiv ℝ V (Function.update (prefixPt x k) k t) (Pi.single k 1)) :=
      (fderiv_apply_smooth V hVs (Pi.single k 1)).comp
        (contDiff_update _ (prefixPt x k) k)
    have hc := composite_quad n hn ω hω1 hω
      (fun t => fderiv ℝ V (Function.update (prefixPt x k) k t) (Pi.single k 1)) hsm
      0 (x k) hxk.1 K hK Cb (by
        intro t _
        rw [axis_deriv V hVs k (prefixPt x k) (n + 1) t, partialDeriv_single]
        have h := gevrey_single s ξ ρ V hG k (n + 2) (by omega) (Function.update (prefixPt x k) k t)
        calc _ ≤ ξ * ((n + 2).factorial : ℝ) ^ s / ρ ^ (n + 2) := (le_div_iff₀ (by positivity)).2 h
          _ = Cb := by rw [hCbdef, inv_pow]; ring)
    rw [← axis_ftc V hVs k (prefixPt x k) 0 (x k), abs_sub_comm]
    simp only [zero_add] at hc
    refine hc.trans ?_
    have hx0 := hxk.1
    have hx1 := hxk.2.le
    have hpi : 0 ≤ 2 * Real.pi := by positivity
    gcongr
  calc ∑ k : Fin d, _ ≤ ∑ k : Fin d,
        (2 * Real.pi) * (1 + 6 ^ n) * (2 * Real.pi / K) ^ (n + 1) / (n + 1).factorial * Cb :=
        Finset.sum_le_sum (fun k _ => hterm k)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem fact_rpow_bound (s : ℝ) (hs : 1 < s) (n : ℕ) :
    (((n + 2).factorial : ℕ) : ℝ) ^ s / ((n + 1).factorial : ℝ)
      ≤ ((n : ℝ) + 2) * (((n : ℝ) + 2) ^ (s - 1)) ^ (n + 2) := by
  have hF : (0 : ℝ) < ((n + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hF1 : (0 : ℝ) < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hsplit : (((n + 2).factorial : ℕ) : ℝ) ^ s
      = ((n + 2).factorial : ℝ) * ((n + 2).factorial : ℝ) ^ (s - 1) := by
    rw [Real.rpow_sub_one hF.ne']; field_simp
  have hfs : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hle : ((n + 2).factorial : ℝ) ≤ ((n : ℝ) + 2) ^ (n + 2) := by
    have := Nat.factorial_le_pow (n + 2)
    have h2 : (((n + 2).factorial : ℕ) : ℝ) ≤ (((n + 2) ^ (n + 2) : ℕ) : ℝ) := by exact_mod_cast this
    simpa using h2
  have hpow : ((n + 2).factorial : ℝ) ^ (s - 1) ≤ (((n : ℝ) + 2) ^ (s - 1)) ^ (n + 2) := by
    rw [Real.rpow_pow_comm (by positivity)]
    exact Real.rpow_le_rpow hF.le hle (by linarith)
  rw [hsplit, div_le_iff₀ hF1]
  calc ((n + 2).factorial : ℝ) * ((n + 2).factorial : ℝ) ^ (s - 1)
      ≤ ((n + 2).factorial : ℝ) * (((n : ℝ) + 2) ^ (s - 1)) ^ (n + 2) := by gcongr
    _ = _ := by rw [hfs]; ring

theorem exp_quarter_le : Real.exp (1 / 4) ≤ 1.3 := by
  by_contra h
  push Not at h
  have h1 : (1.3 : ℝ) ^ 4 < Real.exp (1 / 4) ^ 4 := by
    apply pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  rw [← Real.exp_nat_mul] at h1
  norm_num at h1
  have := Real.exp_one_lt_d9
  linarith

theorem ratio_le : 6 * Real.exp (1 / 4) / 28 ≤ Real.exp (-1) := by
  rw [Real.exp_neg, div_le_iff₀ (by norm_num)]
  have h1 := exp_quarter_le
  have h2 := Real.exp_one_lt_d9
  have h3 := Real.exp_pos 1
  rw [inv_mul_eq_div, le_div_iff₀ h3]
  nlinarith

theorem npow_s_bound (s : ℝ) (_hs : 1 < s) (n : ℕ) :
    ((n : ℝ) + 2) ^ s ≤ ((⌈s⌉₊).factorial : ℝ) * 4 ^ ⌈s⌉₊ * Real.exp (1 / 2)
      * Real.exp (1 / 4) ^ n := by
  set S := ⌈s⌉₊ with hS
  have h1 : ((n : ℝ) + 2) ^ s ≤ ((n : ℝ) + 2) ^ (S : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
      (Nat.le_ceil s)
  rw [Real.rpow_natCast] at h1
  have h2 := Real.pow_div_factorial_le_exp (((n : ℝ) + 2) / 4) (by positivity) S
  have hfac : (0 : ℝ) < (S.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ hfac, div_pow] at h2
  have h3 : ((n : ℝ) + 2) ^ S ≤ 4 ^ S * (Real.exp (((n : ℝ) + 2) / 4) * (S.factorial : ℝ)) := by
    have h4 : (0 : ℝ) < 4 ^ S := by positivity
    rw [div_le_iff₀ h4] at h2
    linarith
  have h5 : Real.exp (((n : ℝ) + 2) / 4) = Real.exp (1 / 2) * Real.exp (1 / 4) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [h5] at h3
  calc _ ≤ _ := h1
    _ ≤ _ := h3
    _ = _ := by ring

theorem E_bound (s : ℝ) (hs : 1 < s) (dd ρ : ℝ) (hd : 0 ≤ dd) (hρ : 0 < ρ) (n K : ℕ)
    (hK : 56 * Real.pi * ((n : ℝ) + 2) ^ (s - 1) / ρ ≤ K) :
    dd * (2 * Real.pi) * (1 + 6 ^ n) * (2 * Real.pi / K) ^ (n + 1) / (n + 1).factorial
        * ((1 / 2) * (ρ⁻¹) ^ (n + 2) * ((n + 2).factorial : ℝ) ^ s)
      ≤ dd * ρ⁻¹ * (Real.pi * ((⌈s⌉₊).factorial : ℝ) * 4 ^ ⌈s⌉₊ * Real.exp (1 / 2) / 14)
        * Real.exp (-1) ^ n := by
  set q : ℝ := ((n : ℝ) + 2) ^ (s - 1) with hqdef
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hq : 0 < q := Real.rpow_pos_of_pos hn2 _
  have hnq : ((n : ℝ) + 2) * q = ((n : ℝ) + 2) ^ s := by
    rw [hqdef, Real.rpow_sub_one hn2.ne']; field_simp
  have hK' : 56 * Real.pi * q ≤ K * ρ := (div_le_iff₀ hρ).1 hK
  have hKpos : (0 : ℝ) < K := by
    have : 0 < 56 * Real.pi * q := by positivity
    by_contra h; push Not at h; nlinarith
  set u : ℝ := 2 * Real.pi / K * ρ⁻¹ with hudef
  have hu0 : 0 ≤ u := by positivity
  have hu : u ≤ 1 / (28 * q) := by
    rw [hudef, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hF1 : (0 : ℝ) < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hEq : dd * (2 * Real.pi) * (1 + 6 ^ n) * (2 * Real.pi / K) ^ (n + 1) / (n + 1).factorial
        * ((1 / 2) * (ρ⁻¹) ^ (n + 2) * ((n + 2).factorial : ℝ) ^ s)
      = dd * Real.pi * (1 + 6 ^ n) * u ^ (n + 1) * ρ⁻¹
        * ((((n + 2).factorial : ℕ) : ℝ) ^ s / ((n + 1).factorial : ℝ)) := by
    rw [hudef, mul_pow, pow_succ ρ⁻¹ (n + 1)]; ring
  have hfr := fact_rpow_bound s hs n
  have hns := npow_s_bound s hs n
  have hr := ratio_le
  have h6 : (1 : ℝ) + 6 ^ n ≤ 2 * 6 ^ n := by
    have : (1 : ℝ) ≤ 6 ^ n := one_le_pow₀ (by norm_num); linarith
  rw [hEq]
  calc dd * Real.pi * (1 + 6 ^ n) * u ^ (n + 1) * ρ⁻¹
        * ((((n + 2).factorial : ℕ) : ℝ) ^ s / ((n + 1).factorial : ℝ))
      ≤ dd * Real.pi * (1 + 6 ^ n) * (1 / (28 * q)) ^ (n + 1) * ρ⁻¹
        * (((n : ℝ) + 2) * q ^ (n + 2)) := by gcongr
    _ = dd * ρ⁻¹ * Real.pi * (1 + 6 ^ n) * (((n : ℝ) + 2) * q) / 28 ^ (n + 1) := by
        rw [div_pow, one_pow, mul_pow, pow_succ q (n + 1)]
        have hq1 : q ^ (n + 1) ≠ 0 := pow_ne_zero _ hq.ne'
        field_simp
    _ = dd * ρ⁻¹ * Real.pi * (1 + 6 ^ n) * ((n : ℝ) + 2) ^ s / 28 ^ (n + 1) := by rw [hnq]
    _ ≤ dd * ρ⁻¹ * Real.pi * (2 * 6 ^ n) * (((⌈s⌉₊).factorial : ℝ) * 4 ^ ⌈s⌉₊
          * Real.exp (1 / 2) * Real.exp (1 / 4) ^ n) / 28 ^ (n + 1) := by gcongr
    _ = dd * ρ⁻¹ * (Real.pi * ((⌈s⌉₊).factorial : ℝ) * 4 ^ ⌈s⌉₊ * Real.exp (1 / 2) / 14)
          * (6 * Real.exp (1 / 4) / 28) ^ n := by
        rw [div_pow, mul_pow, pow_succ (28 : ℝ) n]; ring
    _ ≤ _ := by gcongr

theorem ceil_le_max (y : ℝ) : (⌈y⌉₊ : ℝ) ≤ max y 0 + 1 := by
  rcases le_or_gt y 0 with h | h
  · rw [Nat.ceil_eq_zero.2 h]; simp only [Nat.cast_zero]; linarith [le_max_right y 0]
  · have := Nat.ceil_lt_add_one h.le
    rw [max_eq_left h.le]; linarith

theorem choose_params (s : ℝ) (hs : 1 < s) : ∃ Cn : ℝ, 0 < Cn ∧ ∀ d : ℕ, 1 ≤ d → ∀ ρ : ℝ, 0 < ρ →
    ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∃ n K : ℕ, 1 ≤ n ∧ 1 ≤ K ∧
      (d : ℝ) * (2 * Real.pi) * (1 + 6 ^ n) * (2 * Real.pi / K) ^ (n + 1) / (n + 1).factorial
          * ((1 / 2) * (ρ⁻¹) ^ (n + 2) * ((n + 2).factorial : ℝ) ^ s) ≤ η ∧
      ((n + 1 : ℕ) : ℝ) * K
        ≤ Cn * (1 + 1 / ρ) * ((d : ℝ) * s + Real.log ((1 + 1 / ρ) / η)) ^ s := by
  set A : ℝ := Real.pi * ((⌈s⌉₊).factorial : ℝ) * 4 ^ ⌈s⌉₊ * Real.exp (1 / 2) / 14 with hAdef
  have hA : 0 < A := by
    have : (0 : ℝ) < ((⌈s⌉₊).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    positivity
  set C₁ : ℝ := |Real.log A| + 5 with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  refine ⟨56 * Real.pi * C₁ ^ s, by positivity, ?_⟩
  intro d hd ρ hρ η hη0 hη1
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set Λ : ℝ := A * d / (ρ * η) with hΛdef
  have hΛ : 0 < Λ := by positivity
  set n : ℕ := ⌈Real.log Λ⌉₊ + 1 with hndef
  set q : ℝ := ((n : ℝ) + 2) ^ (s - 1) with hqdef
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hq : 0 < q := Real.rpow_pos_of_pos hn2 _
  set K : ℕ := ⌈56 * Real.pi * q / ρ⌉₊ with hKdef
  have hKge : 56 * Real.pi * q / ρ ≤ K := Nat.le_ceil _
  have hKle : (K : ℝ) ≤ 56 * Real.pi * q / ρ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨n, K, by omega, Nat.ceil_pos.2 (by positivity), ?_, ?_⟩
  · refine (E_bound s hs d ρ (by positivity) hρ n K hKge).trans ?_
    have hexp : Real.exp (-1) ^ n ≤ Λ⁻¹ := by
      rw [← Real.exp_nat_mul]
      have h1 := Nat.le_ceil (Real.log Λ)
      have h2 : Real.log Λ ≤ (n : ℝ) := by rw [hndef]; push_cast; linarith
      calc Real.exp ((n : ℝ) * -1) ≤ Real.exp (-Real.log Λ) := Real.exp_le_exp.2 (by linarith)
        _ = Λ⁻¹ := by rw [Real.exp_neg, Real.exp_log hΛ]
    calc (d : ℝ) * ρ⁻¹ * A * Real.exp (-1) ^ n ≤ (d : ℝ) * ρ⁻¹ * A * Λ⁻¹ := by gcongr
      _ = η := by rw [hΛdef]; field_simp
  · 
    have hnq : ((n : ℝ) + 2) * q = ((n : ℝ) + 2) ^ s := by
      rw [hqdef, Real.rpow_sub_one hn2.ne']; field_simp
    have hself : (n : ℝ) + 2 ≤ ((n : ℝ) + 2) ^ s :=
      Real.self_le_rpow_of_one_le (by linarith) hs.le
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hρi : 0 < 1 / ρ := by positivity
    have hstep1 : ((n + 1 : ℕ) : ℝ) * K ≤ 56 * Real.pi * (1 + 1 / ρ) * ((n : ℝ) + 2) ^ s := by
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      calc ((n + 1 : ℕ) : ℝ) * K ≤ ((n : ℝ) + 2) * (56 * Real.pi * q / ρ + 1) := by
            push_cast; gcongr; linarith
        _ = 56 * Real.pi * (1 / ρ) * (((n : ℝ) + 2) * q) + ((n : ℝ) + 2) := by ring
        _ = 56 * Real.pi * (1 / ρ) * ((n : ℝ) + 2) ^ s + ((n : ℝ) + 2) := by rw [hnq]
        _ ≤ 56 * Real.pi * (1 / ρ) * ((n : ℝ) + 2) ^ s + 56 * Real.pi * ((n : ℝ) + 2) ^ s := by
            nlinarith
        _ = _ := by ring

    set L : ℝ := Real.log ((1 + 1 / ρ) / η) with hLdef
    have hL0 : 0 ≤ L := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hη0]; linarith
    have hlogΛ : Real.log Λ ≤ |Real.log A| + d + L := by
      have e1 : Real.log Λ = Real.log A + Real.log d + Real.log (1 / (ρ * η)) := by
        rw [hΛdef, div_eq_mul_one_div (A * d), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity)]
      have e2 : Real.log (d : ℝ) ≤ d := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < d); linarith
      have e3 : Real.log (1 / (ρ * η)) ≤ L := by
        apply Real.log_le_log (by positivity)
        rw [div_le_div_iff₀ (by positivity) hη0]
        have : 1 / ρ * ρ = 1 := by field_simp
        nlinarith
      have e4 := le_abs_self (Real.log A)
      linarith
    have hn2le : (n : ℝ) + 2 ≤ C₁ * ((d : ℝ) * s + L) := by
      have h1 := ceil_le_max (Real.log Λ)
      have h2 : (n : ℝ) + 2 ≤ |Real.log A| + d + L + 4 := by
        rw [hndef]; push_cast
        have : max (Real.log Λ) 0 ≤ |Real.log A| + d + L :=
          max_le hlogΛ (by positivity)
        linarith
      have hds : (d : ℝ) ≤ d * s := by nlinarith
      have habs := abs_nonneg (Real.log A)
      have : |Real.log A| + d + L + 4 ≤ C₁ * ((d : ℝ) * s + L) := by
        rw [hC₁]; nlinarith
      linarith
    have hpow : ((n : ℝ) + 2) ^ s ≤ C₁ ^ s * ((d : ℝ) * s + L) ^ s := by
      rw [← Real.mul_rpow hC₁0.le (by positivity)]
      exact Real.rpow_le_rpow hn2.le hn2le (by linarith)
    calc ((n + 1 : ℕ) : ℝ) * K ≤ 56 * Real.pi * (1 + 1 / ρ) * ((n : ℝ) + 2) ^ s := hstep1
      _ ≤ 56 * Real.pi * (1 + 1 / ρ) * (C₁ ^ s * ((d : ℝ) * s + L) ^ s) := by gcongr
      _ = _ := by ring

end GevreyGibbsSep.QQ
end


