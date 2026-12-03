-- Prove2me | solution 1 for IntegerRootsFN.Main.elementary_search_statistics
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T00:32:34.631645+00:00
-- url     : https://prove2.me/submissions/de6c98cd-ec45-4516-8a9e-57d131121259

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib
import Definitions.hex_c7.hex_a0.Def_IntegerRootsFN_Main_Binary
import Definitions.hex_dc.hex_b4.Def_IntegerRootsFN_Main_ElementarySearch

namespace IntegerRootsFN.Main

open Polynomial

/-- A surviving radius-`2^fuel` centre has a child that still contains the integer. -/
theorem mem_searchScales_of_kept (g : Polynomial ℤ) (d fuel : ℕ) (r : ℤ)
    (keep : ∀ (m : ℤ) (h : ℕ), |r-m| ≤ (h : ℤ) → testEmpty g d m ((h : ℤ)+2) = false)
    (centers : List ℤ) (m : ℤ) (hm : m ∈ centers) (hr : |r-m| ≤ ((2^fuel : ℕ) : ℤ)) :
    r ∈ searchScales g d fuel (2^fuel) centers := by
  induction fuel generalizing centers m with
  | zero =>
    have hg := keep m (2^0) hr
    have hkept : m ∈ centers.filter (fun a => !(testEmpty g d a ((((2:ℕ)^0) : ℤ)+2))) :=
      List.mem_filter.mpr ⟨hm, by simpa only [Nat.cast_pow, Nat.cast_ofNat, Bool.not_false] using congrArg (! ·) hg⟩
    rw [searchScales, List.mem_eraseDups, List.mem_flatMap]
    refine ⟨m,hkept,?_⟩
    simp only [pow_zero, Nat.cast_one] at hr
    have h := abs_le.mp hr
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  | succ j ih =>
    have hg := keep m (2^(j+1)) hr
    have hkept : m ∈ centers.filter (fun a => !(testEmpty g d a ((((2:ℕ)^(j+1)) : ℤ)+2))) :=
      List.mem_filter.mpr ⟨hm, by simpa only [Nat.cast_pow, Nat.cast_ofNat, Bool.not_false] using congrArg (! ·) hg⟩
    have hdiv : (2 : ℕ)^(j+1) / 2 = 2^j := by rw [pow_succ]; omega
    have hb : (((2 : ℕ)^(j+1)) : ℤ) = 2 * (((2 : ℕ)^j) : ℤ) := by
      push_cast
      rw [pow_succ, mul_comm]
    rw [searchScales, hdiv]
    have h := abs_le.mp hr
    by_cases hside : r ≤ m
    · apply ih _ (m - ((((2 : ℕ)^j)) : ℤ))
      · exact List.mem_flatMap.mpr ⟨m,hkept,by simp⟩
      · rw [abs_le]
        omega
    · apply ih _ (m + ((((2 : ℕ)^j)) : ℤ))
      · exact List.mem_flatMap.mpr ⟨m,hkept,by simp⟩
      · rw [abs_le]
        omega

/-- Proximity to a root of the truncated polynomial keeps every containing centre. -/
theorem searchCandidates_of_proximity (f : Polynomial ℤ) (n b : ℕ) (r : ℤ)
    (hr : |r| ≤ (2 : ℤ)^b)
    (nearby : ∃ α : ℂ, (complexify (truncate f n b)).IsRoot α ∧ ‖α-(r : ℂ)‖ < 2)
    (excluded : ∀ (m R : ℤ), 1 ≤ R → testEmpty (truncate f n b) (min n b) m R = true →
      ∀ α : ℂ, (complexify (truncate f n b)).IsRoot α → (R : ℝ) < ‖α-(m : ℂ)‖) :
    r ∈ searchCandidates f n b := by
  obtain ⟨α,hα,hn⟩ := nearby
  unfold searchCandidates
  refine mem_searchScales_of_kept _ _ b r ?_ [0] 0 (by simp) ?_
  · intro m h hm
    cases he : testEmpty (truncate f n b) (min n b) m ((h:ℤ)+2) with
    | false => rfl
    | true =>
      exfalso
      have hlo : (((h : ℤ)+2 : ℤ) : ℝ) < ‖α-(m : ℂ)‖ :=
        excluded m _ (by omega) he α hα
      have htri : ‖α-(m : ℂ)‖ ≤ ‖α-(r : ℂ)‖ + ‖(r : ℂ)-(m : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hdist : ‖(r : ℂ)-(m : ℂ)‖ ≤ (h : ℝ) := by
        rw [← Int.cast_sub, Complex.norm_intCast]
        exact_mod_cast hm
      push_cast at hlo
      linarith
  · rw [sub_zero]
    exact_mod_cast hr

end IntegerRootsFN.Main

set_option autoImplicit false

namespace IntegerRootsFN.Main

open Polynomial
open scoped BigOperators

/-- Substituting the square recovers the signed product with the reflected polynomial. -/
theorem graeffe_comp_X_sq (p : Polynomial ℤ) :
    (graeffe p).comp (X ^ 2) = C ((-1 : ℤ) ^ p.natDegree) * (p * p.comp (-X)) := by
  let q := C ((-1 : ℤ) ^ p.natDegree) * (p * p.comp (-X))
  change (graeffe p).comp (X ^ 2) = q
  have hdeg : q.natDegree ≤ 2 * p.natDegree := by
    calc
      q.natDegree ≤ (p * p.comp (-X)).natDegree := natDegree_C_mul_le _ _
      _ ≤ p.natDegree + (p.comp (-X)).natDegree := natDegree_mul_le
      _ = 2 * p.natDegree := by rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one, two_mul]
  have hreflect : q.comp (-X) = q := by
    simp only [q, mul_comp, C_comp, comp_neg_X_comp_neg_X]
    rw [mul_comm (p.comp (-X)) p]
  have hneg : -(X : Polynomial ℤ) = C (-1) * X := by simp
  ext n
  have hcoeff : ∀ j : ℕ, q.coeff (2 * j) =
      (-1 : ℤ) ^ p.natDegree * (p * p.comp (-X)).coeff (2 * j) :=
    fun _ => coeff_C_mul _
  simp_rw [graeffe, ← hcoeff, sum_comp, monomial_comp, ← pow_mul,
    C_mul_X_pow_eq_monomial, finsetSum_coeff, coeff_monomial]
  obtain ⟨j, rfl | rfl⟩ : ∃ j : ℕ, n = 2 * j ∨ n = 2 * j + 1 := ⟨n / 2, by omega⟩
  · rw [Finset.sum_eq_single j, if_pos rfl]
    · intro i _ hij
      exact if_neg (by omega)
    · intro hj
      rw [Finset.mem_range] at hj
      rw [if_pos rfl, coeff_eq_zero_of_natDegree_lt (p := q) (by omega)]
  · have hodd : q.coeff (2 * j + 1) = 0 := by
      have h := congrArg (fun r : Polynomial ℤ => r.coeff (2 * j + 1)) hreflect
      change (q.comp (-X)).coeff (2 * j + 1) = q.coeff (2 * j + 1) at h
      have hsign : (-1 : ℤ) ^ (2 * j + 1) = -1 := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
      rw [hneg, comp_C_mul_X_coeff, hsign] at h
      omega
    rw [hodd]
    exact Finset.sum_eq_zero fun i _ => if_neg (by omega)

/-- Graeffe sends a complex root to its square. -/
theorem graeffe_isRoot_sq {p : Polynomial ℤ} {z : ℂ} (hz : (complexify p).IsRoot z) :
    (complexify (graeffe p)).IsRoot (z ^ 2) := by
  rw [IsRoot.def, complexify, eval_map] at hz ⊢
  have h := congrArg (fun q : Polynomial ℤ => q.eval₂ (Int.castRingHom ℂ) z)
    (graeffe_comp_X_sq p)
  simpa only [eval₂_comp, eval₂_X_pow, eval₂_mul, eval₂_C, hz, zero_mul, mul_zero] using h

/-- After `k` Graeffe steps a complex root is raised to `2 ^ k`. -/
theorem graeffe_iterate_isRoot {p : Polynomial ℤ} {z : ℂ} (k : ℕ)
    (hz : (complexify p).IsRoot z) :
    (complexify (graeffe^[k] p)).IsRoot (z ^ (2 ^ k)) := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ (2 : ℕ), pow_mul]
      exact graeffe_isRoot_sq ih

private theorem not_isRoot_of_constant_dominates {q : Polynomial ℤ} {w : ℂ}
    (hw : ‖w‖ ≤ 1)
    (hdominance : (∑ j ∈ Finset.range q.natDegree, |q.coeff (j + 1)|) < |q.coeff 0|) :
    ¬ (complexify q).IsRoot w := by
  intro hroot
  let tail : ℂ := ∑ j ∈ Finset.range q.natDegree, (q.coeff (j + 1) : ℂ) * w ^ (j + 1)
  have htail : tail = -(q.coeff 0 : ℂ) := by
    rw [IsRoot.def, complexify, eval_map, eval₂_eq_sum_range, Finset.sum_range_succ'] at hroot
    simp only [pow_zero, mul_one] at hroot
    exact eq_neg_of_add_eq_zero_left hroot
  have hbound : ‖tail‖ ≤ ((∑ j ∈ Finset.range q.natDegree, |q.coeff (j + 1)| : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_pow, Int.cast_abs, ← Complex.norm_intCast]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)
  rw [htail, norm_neg, Complex.norm_intCast, ← Int.cast_abs] at hbound
  exact (not_le_of_gt hdominance) (by exact_mod_cast hbound)

/-- A successful emptiness test excludes complex roots from the entire closed disc. -/
theorem radius_lt_norm_sub_of_testEmpty {g : Polynomial ℤ} {d : ℕ} {m R : ℤ}
    (htest : testEmpty g d m R = true) {z : ℂ}
    (hz : (complexify g).IsRoot z) : (R : ℝ) < ‖z - (m : ℂ)‖ := by
  by_contra hdist
  have hnear := le_of_not_gt hdist
  let w : ℂ := (z - (m : ℂ)) / (R : ℂ)
  have ⟨hw, haffine⟩ : ‖w‖ ≤ 1 ∧ (m : ℂ) + (R : ℂ) * w = z := by
    by_cases hR : 0 < R
    · have hRreal : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
      have hRcomplex : (R : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hR)
      constructor
      · change ‖(z - (m : ℂ)) / (R : ℂ)‖ ≤ 1
        rwa [norm_div, Complex.norm_intCast, abs_of_pos hRreal, div_le_iff₀ hRreal, one_mul]
      · change (m : ℂ) + (R : ℂ) * ((z - (m : ℂ)) / (R : ℂ)) = z
        rw [mul_comm (R : ℂ), div_mul_cancel₀ _ hRcomplex, add_comm (m : ℂ), sub_add_cancel]
    · have hRnonneg : (0 : ℝ) ≤ (R : ℝ) := (norm_nonneg _).trans hnear
      have hRzero : R = 0 := le_antisymm (le_of_not_gt hR) (by exact_mod_cast hRnonneg)
      have hnorm : ‖z - (m : ℂ)‖ ≤ 0 := by simpa [hRzero] using hnear
      have hz_eq : z = (m : ℂ) := sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
      simp [w, hRzero, hz_eq]
  have hshift : (complexify (g.comp (C m + C R * X))).IsRoot w := by
    rw [IsRoot.def, complexify, eval_map] at hz ⊢
    simp only [eval₂_comp, eval₂_add, eval₂_mul, eval₂_C, eval₂_X]
    change g.eval₂ (Int.castRingHom ℂ) ((m : ℂ) + (R : ℂ) * w) = 0
    rwa [haffine]
  have hroot : (complexify (testPolynomial g d m R)).IsRoot (w ^ (2 ^ graeffeCount d)) :=
    graeffe_iterate_isRoot (graeffeCount d) hshift
  have hunit : ‖w ^ (2 ^ graeffeCount d)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hw
  exact not_isRoot_of_constant_dominates hunit (of_decide_eq_true htest) hroot

end IntegerRootsFN.Main

set_option autoImplicit false

namespace IntegerRootsFN.Main

open Polynomial Finset

private theorem truncate_coeff_top (f : Polynomial ℤ) (n b : ℕ) :
    (truncate f n b).coeff (min n b) = f.coeff n := by
  have hd : n - min n b + min n b = n := Nat.sub_add_cancel (min_le_left n b)
  simp [truncate, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', hd]

private theorem eq_low_add_truncate {f : Polynomial ℤ} {n b : ℕ} (hf : f.natDegree = n) :
    f = (∑ j ∈ range (n - min n b), monomial j (f.coeff j)) +
      X ^ (n - min n b) * truncate f n b := by
  have hd : n - min n b + (min n b + 1) = n + 1 := by omega
  rw [truncate, Finset.mul_sum]
  simp_rw [X_pow_mul_monomial, Nat.add_comm _ (n - min n b)]
  rw [← Finset.sum_range_add, hd]
  exact f.as_sum_range' _ (by omega)

private theorem abs_low_sum_le {f : Polynomial ℤ} {r A : ℤ} (k : ℕ)
    (hA : ∀ j : ℕ, |f.coeff j| ≤ A) :
    |∑ j ∈ range k, f.coeff j * r ^ j| ≤ A * ∑ j ∈ range k, |r| ^ j := by
  calc
    _ ≤ ∑ j ∈ range k, |f.coeff j * r ^ j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range k, A * |r| ^ j := by
      simp only [abs_mul, abs_pow]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hA j) (by positivity)
    _ = _ := (Finset.mul_sum ..).symm

/-- Every integer root fits in the initial search radius. -/
theorem root_abs_le_initial_radius {f : Polynomial ℤ} {n b : ℕ} (hf : Valid f n b)
    {r : ℤ} (hr : f.IsRoot r) : |r| ≤ (2 : ℤ) ^ b := by
  rcases hf with ⟨_, _, hdegree, hlead, hcoeff⟩
  by_contra! hlarge
  have htail := abs_low_sum_le (f := f) (r := r) (A := |r| - 1) n
    (fun j => by have := hcoeff j; omega)
  rw [mul_geom_sum] at htail
  have heval : f.eval r = (∑ j ∈ range n, f.coeff j * r ^ j) + f.coeff n * r ^ n := by
    rw [eval_eq_sum_range, hdegree, Finset.sum_range_succ]
  rw [IsRoot.def, heval, add_eq_zero_iff_eq_neg] at hr
  rw [hr, abs_neg, abs_mul, abs_pow] at htail
  have htop : |r| ^ n ≤ |f.coeff n| * |r| ^ n :=
    le_mul_of_one_le_left (by positivity) (Int.one_le_abs hlead)
  omega

/-- A large integer root lies at distance strictly less than two from a root of the truncation. -/
theorem exists_truncate_root_near {f : Polynomial ℤ} {n b : ℕ} (hf : Valid f n b)
    {r : ℤ} (hr : f.IsRoot r) (hr₂ : 2 ≤ |r|) :
    ∃ α : ℂ, (complexify (truncate f n b)).IsRoot α ∧ ‖α - (r : ℂ)‖ < 2 := by
  rcases hf with ⟨_, _, hdegree, hlead, hcoeff⟩
  by_cases hnb : n ≤ b
  · have hfull : truncate f n b = f := by
      simpa [min_eq_left hnb] using (eq_low_add_truncate (b := b) hdegree).symm
    refine ⟨(r : ℂ), ?_, by simp⟩
    simpa [hfull, IsRoot.def, complexify, eval_intCast_map] using hr
  have hd : min n b = b := min_eq_right (by omega)
  let g := truncate f n b
  let p := complexify g
  have hgcoeff : g.coeff b = f.coeff n := by simpa [hd, g] using truncate_coeff_top f n b
  have hgdegree : g.natDegree = b := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (hgcoeff.symm ▸ hlead)
    simp only [g, truncate, hd]
    exact natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp hj))
  have hpdegree : p.natDegree = b := by
    change (g.map (Int.castRingHom ℂ)).natDegree = b
    rw [natDegree_map_eq_of_injective Int.cast_injective, hgdegree]
  have hplead : p.leadingCoeff = (f.coeff n : ℂ) := by
    rw [leadingCoeff, hpdegree]
    change (g.map (Int.castRingHom ℂ)).coeff b = _
    rw [coeff_map, hgcoeff]
    rfl
  have hleadnorm : (1 : ℝ) ≤ ‖p.leadingCoeff‖ := by
    rw [hplead, Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hlead
  have hsplit := congrArg (eval r) (eq_low_add_truncate (b := b) hdegree)
  change f.eval r = _ at hsplit
  simp only [hd, eval_add, eval_finsetSum, eval_monomial, eval_mul, eval_pow, eval_X] at hsplit
  have htail : |r| ^ (n - b) * |g.eval r| = |∑ j ∈ range (n - b), f.coeff j * r ^ j| := by
    have heval := hsplit.symm.trans hr
    rw [add_comm, add_eq_zero_iff_eq_neg] at heval
    simpa only [abs_mul, abs_pow, abs_neg] using congrArg (fun x : ℤ => |x|) heval
  have hgeom : (∑ j ∈ range (n - b), |r| ^ j) < |r| ^ (n - b) := by
    calc
      _ = 1 * (∑ j ∈ range (n - b), |r| ^ j) := (one_mul _).symm
      _ ≤ (|r| - 1) * ∑ j ∈ range (n - b), |r| ^ j := by
        exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
      _ = |r| ^ (n - b) - 1 := mul_geom_sum _ _
      _ < |r| ^ (n - b) := by omega
  have hsmall : |g.eval r| < (2 : ℤ) ^ b := by
    apply lt_of_mul_lt_mul_left (a := |r| ^ (n - b)) _ (by positivity)
    calc
      _ = |∑ j ∈ range (n - b), f.coeff j * r ^ j| := htail
      _ ≤ (2 : ℤ) ^ b * ∑ j ∈ range (n - b), |r| ^ j :=
        abs_low_sum_le _ (fun j => (hcoeff j).le)
      _ < (2 : ℤ) ^ b * |r| ^ (n - b) := mul_lt_mul_of_pos_left hgeom (by positivity)
      _ = _ := mul_comm _ _
  have hsmallComplex : ‖p.eval (r : ℂ)‖ < (2 : ℝ) ^ b := by
    change ‖(g.map (Int.castRingHom ℂ)).eval (r : ℂ)‖ < _
    rw [eval_intCast_map]
    change ‖((g.eval r : ℤ) : ℂ)‖ < _
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast hsmall
  by_contra! hfar
  have hs : p.Splits := IsAlgClosed.splits p
  have hprod : (2 : ℝ) ^ b ≤ (p.roots.map fun α => ‖(r : ℂ) - α‖).prod := by
    have h := Multiset.prod_map_le_prod_map₀ (s := p.roots) (fun _ => (2 : ℝ))
      (fun α => ‖(r : ℂ) - α‖) (by intros; positivity) (fun α hα => by
        rw [norm_sub_rev]
        exact hfar α (isRoot_of_mem_roots hα))
    simpa [Multiset.prod_replicate, ← hs.natDegree_eq_card_roots, hpdegree] using h
  change (2 : ℝ) ^ b ≤ (p.roots.map fun α => (normHom : ℂ →*₀ ℝ) ((r : ℂ) - α)).prod at hprod
  rw [p.roots.prod_hom' (normHom : ℂ →*₀ ℝ) (fun α : ℂ => (r : ℂ) - α)] at hprod
  change (2 : ℝ) ^ b ≤ ‖(p.roots.map fun α => (r : ℂ) - α).prod‖ at hprod
  apply (not_le_of_gt hsmallComplex)
  rw [hs.eval_eq_prod_roots, norm_mul]
  exact hprod.trans (le_mul_of_one_le_left (norm_nonneg _) hleadnorm)

end IntegerRootsFN.Main

set_option autoImplicit false

namespace IntegerRootsFN.Main

open Polynomial

private theorem coeff_complexify_truncate (f : Polynomial ℤ) (n b j : ℕ) :
    (complexify (truncate f n b)).coeff j =
      if j ≤ min n b then (f.coeff (n - min n b + j) : ℂ) else 0 := by
  simp [complexify, truncate, coeff_map, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']

private theorem coeff_complexify_truncate_top (f : Polynomial ℤ) (n b : ℕ) :
    (complexify (truncate f n b)).coeff (min n b) = (f.coeff n : ℂ) := by
  rw [coeff_complexify_truncate, if_pos le_rfl, Nat.sub_add_cancel (min_le_left n b)]

/-- The complexified truncation is nonzero and has degree `min n b`. -/
theorem complexify_truncate_degree_ne_zero {f : Polynomial ℤ} {n b : ℕ}
    (hf : Valid f n b) :
    (complexify (truncate f n b)).natDegree = min n b ∧
      complexify (truncate f n b) ≠ 0 := by
  obtain ⟨_, _, _, hlead, _⟩ := hf
  have htop : (complexify (truncate f n b)).coeff (min n b) ≠ 0 := by
    rw [coeff_complexify_truncate_top]
    exact_mod_cast hlead
  have hdegree : (complexify (truncate f n b)).natDegree ≤ min n b := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_complexify_truncate, if_neg (not_le.mpr hj)]
  exact ⟨natDegree_eq_of_le_of_coeff_ne_zero hdegree htop,
    fun hzero => htop (by simp [hzero])⟩

/-- The sum of logarithmic sizes of the distinct roots of the truncation is bounded by its
coefficient height and degree. -/
theorem truncate_log_root_size_le {f : Polynomial ℤ} {n b : ℕ} (hf : Valid f n b) :
    let g := complexify (truncate f n b)
    ∑ z ∈ g.roots.toFinset, logTwo (max 1 ‖z‖) ≤
      (b : ℝ) + (1 : ℝ) / 2 * logTwo (((min n b : ℕ) : ℝ) + 1) := by
  classical
  let g := complexify (truncate f n b)
  change ∑ z ∈ g.roots.toFinset, logTwo (max 1 ‖z‖) ≤ _
  have hgdegree : g.natDegree = min n b := (complexify_truncate_degree_ne_zero hf).1
  obtain ⟨_, _, _, hleadInt, hcoeff⟩ := hf
  have hlead : 1 ≤ ‖g.leadingCoeff‖ := by
    rw [leadingCoeff, hgdegree, coeff_complexify_truncate_top, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hleadInt
  have hheight : g.supNorm < (2 : ℝ) ^ b := by
    obtain ⟨j, hj⟩ := g.exists_eq_supNorm
    rw [hj, coeff_complexify_truncate]
    split_ifs
    · rw [Complex.norm_intCast]
      exact_mod_cast hcoeff (n - min n b + j)
    · rw [norm_zero]
      positivity
  have hprod : (∏ z ∈ g.roots.toFinset, max 1 ‖z‖) ≤ g.mahlerMeasure := by
    refine le_trans ?_ (prod_max_one_norm_roots_le_mahlerMeasure_of_one_le_leadingCoeff hlead)
    rw [Finset.prod_multiset_map_count]
    apply Finset.prod_le_prod
    · exact fun z _ => zero_le_one.trans (le_max_left 1 ‖z‖)
    · intro z hz
      exact le_self_pow₀ (le_max_left 1 ‖z‖)
        (Multiset.count_ne_zero.mpr (Multiset.mem_toFinset.mp hz))
  have hpos (z : ℂ) : 0 < max 1 ‖z‖ := zero_lt_one.trans_le (le_max_left 1 ‖z‖)
  have hdim : 0 < ((min n b : ℕ) : ℝ) + 1 := by positivity
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    _ = logTwo (∏ z ∈ g.roots.toFinset, max 1 ‖z‖) := by
      simp only [logTwo, ← Finset.sum_div, Real.log_prod (fun z _ => (hpos z).ne')]
    _ ≤ logTwo (Real.sqrt (((min n b : ℕ) : ℝ) + 1) * (2 : ℝ) ^ b) := by
      apply div_le_div_of_nonneg_right _ hlogTwo.le
      apply Real.log_le_log (Finset.prod_pos fun z _ => hpos z)
      refine hprod.trans (g.mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm.trans ?_)
      rw [hgdegree]
      exact mul_le_mul_of_nonneg_left hheight.le (Real.sqrt_nonneg _)
    _ = _ := by
      rw [logTwo, Real.log_mul (Real.sqrt_pos.2 hdim).ne' (by positivity),
        Real.log_sqrt hdim.le, Real.log_pow]
      unfold logTwo
      field_simp
      ring

end IntegerRootsFN.Main

set_option autoImplicit false

namespace IntegerRootsFN.Main

open Finset Polynomial

private theorem eraseDups_nodup (l : List ℤ) : l.eraseDups.Nodup := by
  let P := fun n : ℕ => ∀ ls : List ℤ, ls.length = n → ls.eraseDups.Nodup
  suffices h : ∀ n, P n from h l.length l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ls hls
    cases ls with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨?_, ih _ ?_ _ rfl⟩
      · simp [List.mem_eraseDups]
      · have h := List.length_filter_le (fun b : ℤ => !b == a) as
        simp only [List.length_cons] at hls
        omega

theorem searchScales_nodup (g : Polynomial ℤ) (d fuel h : ℕ) (centers : List ℤ) :
    (searchScales g d fuel h centers).Nodup := by
  induction fuel generalizing h centers with
  | zero => exact eraseDups_nodup _
  | succ j ih => exact ih _ _

theorem searchScales_terminal (g : Polynomial ℤ) (d fuel : ℕ) (centers : List ℤ)
    {r : ℤ} (hr : r ∈ searchScales g d fuel (2^fuel) centers) :
    ∃ m : ℤ, testEmpty g d m 3 = false ∧ |r - m| ≤ 1 := by
  induction fuel generalizing centers with
  | zero =>
    rw [searchScales, List.mem_eraseDups, List.mem_flatMap] at hr
    obtain ⟨m,hm,hrs⟩ := hr
    have hkeep := (List.mem_filter.mp hm).2
    have he : testEmpty g d m 3 = false := by
      simpa using hkeep
    refine ⟨m,he,abs_le.mpr ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrs
    omega
  | succ j ih =>
    have hdiv : (2 : ℕ)^(j+1) / 2 = 2^j := by rw [pow_succ]; omega
    rw [searchScales, hdiv] at hr
    exact ih _ hr

private theorem logTwo_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : logTwo x ≤ logTwo y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx h) (Real.log_nonneg (by norm_num))

private theorem logTwo_max_nonneg (z : ℂ) : 0 ≤ logTwo (max 1 ‖z‖) :=
  div_nonneg (Real.log_nonneg (le_max_left ..)) (Real.log_nonneg (by norm_num))

theorem pointLength_le_of_norm_sub_le {r : ℤ} {z : ℂ} (h : ‖z - (r : ℂ)‖ ≤ 7) :
    (pointLength r : ℝ) ≤ 5 + logTwo (max 1 ‖z‖) := by
  let A := max 1 ‖z‖
  have hA : 1 ≤ A := le_max_left ..
  have hzA : ‖z‖ ≤ A := le_max_right ..
  have hrnorm : ‖(r:ℂ)‖ ≤ ‖z‖ + 7 := calc
    _ = ‖z-(z-(r:ℂ))‖ := by rw [sub_sub_cancel]
    _ ≤ ‖z‖+‖z-(r:ℂ)‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add_right h _
  rw [Complex.norm_intCast] at hrnorm
  have hrabs : |(r:ℝ)| ≤ ‖z‖ + 7 := by exact_mod_cast hrnorm
  have hlog : logTwo (2+|(r:ℝ)|) ≤ 4 + logTwo A := calc
    _ ≤ logTwo (16*A) := logTwo_mono (by positivity) (by linarith)
    _ = _ := by
      unfold logTwo
      rw [Real.log_mul (by norm_num) (by linarith : A ≠ 0)]
      have h16 : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2^4 by norm_num, Real.log_pow]
        norm_num
      rw [h16,add_div,mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos (by norm_num)))]
  unfold pointLength
  have harg : 0 ≤ logTwo (2 + |(r : ℝ)|) :=
    div_nonneg (Real.log_nonneg (by linarith [abs_nonneg (r:ℝ)])) (Real.log_nonneg (by norm_num))
  have hc := Nat.ceil_lt_add_one harg
  linarith

private noncomputable def nearInterval (z : ℂ) : Finset ℤ :=
  (Finset.Icc (⌊z.re⌋-7) (⌊z.re⌋+7)).filter fun r => ‖z-(r:ℂ)‖ ≤ 7

private theorem mem_nearInterval {z : ℂ} {r : ℤ} (h : ‖z-(r:ℂ)‖ ≤ 7) :
    r ∈ nearInterval z := by
  have hre : |z.re-(r:ℝ)| ≤ 7 := by
    simpa only [Complex.sub_re, Complex.intCast_re] using (Complex.abs_re_le_norm (z-(r:ℂ))).trans h
  have hfloor : (⌊z.re⌋ : ℝ) ≤ z.re := Int.floor_le _
  have hceil : z.re < (⌊z.re⌋ : ℝ)+1 := Int.lt_floor_add_one _
  obtain ⟨hl,hh⟩ := abs_le.mp hre
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,h⟩
  · have : (⌊z.re⌋ : ℝ)-7 ≤ (r:ℝ) := by linarith
    exact_mod_cast this
  · have : (r:ℝ) < (⌊z.re⌋ : ℝ)+8 := by linarith
    have ht : r < ⌊z.re⌋+8 := by exact_mod_cast this
    omega

private theorem card_nearInterval (z : ℂ) : (nearInterval z).card ≤ 15 := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Int.card_Icc]
  omega

private theorem sum_biUnion_near_le (Z : Finset ℂ) :
    ∑ r ∈ Z.biUnion nearInterval, (pointLength r : ℝ) ≤
      ∑ z ∈ Z, ∑ r ∈ nearInterval z, (pointLength r : ℝ) := by
  classical
  induction Z using Finset.induction_on with
  | empty => simp
  | insert z Z hz ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hz]
    have eq := Finset.sum_union_inter (s₁ := nearInterval z) (s₂ := Z.biUnion nearInterval)
      (f := fun r => (pointLength r : ℝ))
    have hn : 0 ≤ ∑ r ∈ nearInterval z ∩ Z.biUnion nearInterval, (pointLength r : ℝ) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    linarith

/-- A finite candidate set in the union of the seven-unit root neighborhoods. -/
theorem bounds_of_root_cover (cs : List ℤ) (hnd : cs.Nodup) (Z : Finset ℂ)
    (hc : ∀ r ∈ cs, ∃ z ∈ Z, ‖z-(r:ℂ)‖ ≤ 7) :
    cs.length ≤ 21*Z.card ∧
      (pointSize cs : ℝ) ≤ 21 * (5 * (Z.card : ℝ) + ∑ z ∈ Z, logTwo (max 1 ‖z‖)) := by
  classical
  let U := Z.biUnion nearInterval
  have hs : cs.toFinset ⊆ U := by
    intro r hr
    obtain ⟨z,hz,hn⟩ := hc r (List.mem_toFinset.mp hr)
    exact Finset.mem_biUnion.mpr ⟨z,hz,mem_nearInterval hn⟩
  have hcard : U.card ≤ 21 * Z.card := calc
    _ ≤ ∑ z ∈ Z, (nearInterval z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ Z, 21 := Finset.sum_le_sum (fun z _ => (card_nearInterval z).trans (by norm_num))
    _ = _ := by simp [mul_comm]
  refine ⟨?_,?_⟩
  · rw [← List.toFinset_card_of_nodup hnd]
    exact (Finset.card_le_card hs).trans hcard
  · unfold pointSize
    have ht : ((cs.map pointLength).sum : ℝ) = ∑ r ∈ cs.toFinset, (pointLength r : ℝ) := by
      rw [← Nat.cast_sum, List.sum_toFinset _ hnd]
    rw [ht]
    calc
      _ ≤ ∑ r ∈ U, (pointLength r : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
      _ ≤ ∑ z ∈ Z, ∑ r ∈ nearInterval z, (pointLength r : ℝ) :=
        sum_biUnion_near_le Z
      _ ≤ ∑ z ∈ Z, 21*(5+logTwo (max 1 ‖z‖)) := by
        apply Finset.sum_le_sum
        intro z hz
        calc
          _ ≤ ∑ _r ∈ nearInterval z, (5 + logTwo (max 1 ‖z‖)) := by
            apply Finset.sum_le_sum
            intro r hr
            have h : ‖z-(r:ℂ)‖ ≤ 7 :=
              (Finset.mem_filter.mp (show r ∈ (nearInterval z) from hr)).2
            exact pointLength_le_of_norm_sub_le h
          _ = ((nearInterval z).card : ℝ)*(5+logTwo (max 1 ‖z‖)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (card_nearInterval z).trans (by norm_num : 15 ≤ 21))
            (by linarith [logTwo_max_nonneg z])
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (Z.card : ℝ) 5]

end IntegerRootsFN.Main

set_option autoImplicit false

namespace IntegerRootsFN.Main

open Polynomial Finset

private theorem graeffe_ne_zero_and_degree {p : Polynomial ℤ} (hp : p ≠ 0) :
    graeffe p ≠ 0 ∧ (graeffe p).natDegree = p.natDegree := by
  have hreflect : p.comp (-X) ≠ 0 := by
    intro h
    apply hp
    rw [← comp_neg_X_comp_neg_X p, h, zero_comp]
  have hsign : (-1 : ℤ) ^ p.natDegree ≠ 0 := pow_ne_zero _ (by norm_num)
  constructor
  · intro h
    have heq := graeffe_comp_X_sq p
    rw [h, zero_comp] at heq
    exact mul_ne_zero (C_ne_zero.mpr hsign) (mul_ne_zero hp hreflect) heq.symm
  · have heq := congrArg natDegree (graeffe_comp_X_sq p)
    rw [natDegree_comp, natDegree_pow, natDegree_X, mul_one,
      natDegree_C_mul hsign, natDegree_mul hp hreflect, natDegree_comp, natDegree_neg,
      natDegree_X, mul_one] at heq
    omega

private theorem graeffe_iterate_ne_zero_and_degree {p : Polynomial ℤ} (hp : p ≠ 0) (k : ℕ) :
    graeffe^[k] p ≠ 0 ∧ (graeffe^[k] p).natDegree = p.natDegree := by
  induction k with
  | zero => exact ⟨hp, rfl⟩
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hne, hdeg⟩ := graeffe_ne_zero_and_degree ih.1
      exact ⟨hne, hdeg.trans ih.2⟩

private theorem exists_isRoot_sq_of_graeffe {p : Polynomial ℤ} {z : ℂ}
    (hz : (complexify (graeffe p)).IsRoot z) :
    ∃ w : ℂ, (complexify p).IsRoot w ∧ w ^ 2 = z := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 2) (by decide)
  rw [← hw, IsRoot.def, complexify, eval_map] at hz
  have heval := congrArg (fun q : Polynomial ℤ => q.eval₂ (Int.castRingHom ℂ) w)
    (graeffe_comp_X_sq p)
  simp only [eval₂_comp, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_neg, eval₂_X, hz] at heval
  have hsign : (Int.castRingHom ℂ) ((-1 : ℤ) ^ p.natDegree) ≠ 0 := by
    simp
  rcases mul_eq_zero.mp ((mul_eq_zero.mp heval.symm).resolve_left hsign) with h | h
  · exact ⟨w, by simpa only [IsRoot.def, complexify, eval_map] using h, hw⟩
  · exact ⟨-w, by simpa only [IsRoot.def, complexify, eval_map] using h, by simpa using hw⟩

private theorem exists_isRoot_pow_of_graeffe_iterate {p : Polynomial ℤ} (k : ℕ) {z : ℂ}
    (hz : (complexify (graeffe^[k] p)).IsRoot z) :
    ∃ w : ℂ, (complexify p).IsRoot w ∧ w ^ (2 ^ k) = z := by
  induction k generalizing z with
  | zero => exact ⟨z, hz, by simp⟩
  | succ k ih =>
      rw [Function.iterate_succ_apply'] at hz
      obtain ⟨v, hv, hvz⟩ := exists_isRoot_sq_of_graeffe hz
      obtain ⟨w, hw, hwv⟩ := ih hv
      exact ⟨w, hw, by rw [pow_succ (2 : ℕ), pow_mul, hwv, hvz]⟩

private theorem two_mul_le_graeffe_power (d : ℕ) :
    2 * (d : ℝ) ≤ (2 : ℝ) ^ (2 ^ graeffeCount d : ℕ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Nat.cast_zero, mul_zero]
    positivity
  have hdreal : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hx : 1 < 2 * (d : ℝ) := by linarith
  have hlog : 0 < Real.logb 2 (2 * (d : ℝ)) := Real.logb_pos htwo hx
  have hc : Real.logb 2 (Real.logb 2 (2 * (d : ℝ))) ≤ (graeffeCount d : ℝ) :=
    Nat.le_ceil _
  have hinner : Real.logb 2 (2 * (d : ℝ)) ≤ ((2 ^ graeffeCount d : ℕ) : ℝ) := by
    simpa only [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat] using
      (Real.logb_le_iff_le_rpow htwo hlog).mp hc
  simpa only [Real.rpow_natCast] using
    (Real.logb_le_iff_le_rpow htwo (zero_lt_one.trans hx)).mp hinner

private theorem norm_esymm_le_of_norm_le {s : Multiset ℂ} {a : ℝ}
    (ha : ∀ z ∈ s, ‖z‖ ≤ a) (k : ℕ) :
    ‖s.esymm k‖ ≤ (s.card.choose k : ℝ) * a ^ k := by
  rw [Multiset.esymm]
  refine (norm_multiset_sum_le _).trans ?_
  apply (Multiset.sum_le_card_nsmul _ (a ^ k) ?_).trans
  · simp [Multiset.card_powersetCard, nsmul_eq_mul]
  · intro x hx
    rw [Multiset.map_map, Multiset.mem_map] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    obtain ⟨hts, htk⟩ := Multiset.mem_powersetCard.mp ht
    change normHom t.prod ≤ a ^ k
    rw [← t.prod_hom (normHom : ℂ →*₀ ℝ), ← htk]
    exact Multiset.prod_map_le_pow_card (fun z _ => norm_nonneg z)
      (fun z hz => ha z (Multiset.subset_of_le hts hz))

/-- Vieta on the reversed polynomial bounds each coefficient by a geometric sequence. -/
private theorem constant_dominates_of_far_roots {p : Polynomial ℂ} (hp : p ≠ 0)
    (hroot : ∀ z : ℂ, p.IsRoot z → 2 * (p.natDegree : ℝ) ≤ ‖z‖) :
    (∑ j ∈ range p.natDegree, ‖p.coeff (j + 1)‖) < ‖p.coeff 0‖ := by
  rcases Nat.eq_zero_or_pos p.natDegree with hd | hd
  · rw [hd, sum_range_zero, norm_pos_iff]
    simpa only [leadingCoeff, hd] using leadingCoeff_ne_zero.mpr hp
  let a : ℝ := (2 * (p.natDegree : ℝ))⁻¹
  have hrad : (0 : ℝ) < 2 * (p.natDegree : ℝ) := by positivity
  have hc : p.coeff 0 ≠ 0 := by
    intro hz
    have h := hroot 0 (zero_isRoot_iff_coeff_zero_eq_zero.mpr hz)
    rw [norm_zero] at h
    exact (not_le_of_gt hrad) h
  have hdeg : p.reverse.natDegree = p.natDegree := by
    apply natDegree_eq_of_le_of_coeff_ne_zero p.reverse_natDegree_le
    simpa only [coeff_reverse, revAt_le (le_refl _), Nat.sub_self] using hc
  have hlead : p.reverse.leadingCoeff = p.coeff 0 := by
    rw [leadingCoeff, hdeg, coeff_reverse, revAt_le (le_refl _), Nat.sub_self]
  have hsmall : ∀ z ∈ p.reverse.roots, ‖z‖ ≤ a := by
    intro z hz
    have hzroot := isRoot_of_mem_roots hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact leadingCoeff_ne_zero.mpr hp (by simpa using zero_isRoot_iff_coeff_zero_eq_zero.mp hzroot)
    let inst := invertibleOfNonzero (inv_ne_zero hz0)
    have hinv : p.IsRoot z⁻¹ := by
      rw [IsRoot.def, ← eval₂_id]
      apply (eval₂_reverse_eq_zero_iff (RingHom.id ℂ) z⁻¹ p).mp
      simpa only [invOf_eq_inv, inv_inv, eval₂_id, IsRoot.def] using hzroot
    have h := hroot z⁻¹ hinv
    rw [norm_inv] at h
    exact (le_inv_comm₀ hrad (norm_pos_iff.mpr hz0)).mp h
  have hcard : p.reverse.roots.card = p.natDegree :=
    (IsAlgClosed.splits p.reverse).natDegree_eq_card_roots.symm.trans hdeg
  have hscale : (p.natDegree : ℝ) * a = 1 / 2 := by
    dsimp [a]
    have hdreal : (p.natDegree : ℝ) ≠ 0 := by positivity
    field_simp
  have hbound (k : ℕ) (hk : k ≤ p.natDegree) :
      ‖p.coeff k‖ ≤ (1 / 2 : ℝ) ^ k * ‖p.coeff 0‖ := by
    have hk' : p.natDegree - k ≤ p.reverse.natDegree := hdeg ▸ Nat.sub_le _ _
    have hindex : p.natDegree - (p.natDegree - k) = k := Nat.sub_sub_self hk
    have hchoose : (p.natDegree.choose k : ℝ) ≤ (p.natDegree : ℝ) ^ k := by
      exact_mod_cast Nat.choose_le_pow p.natDegree k
    calc
      ‖p.coeff k‖ = ‖p.reverse.coeff (p.natDegree - k)‖ := by
        rw [coeff_reverse, revAt_le (Nat.sub_le _ _), hindex]
      _ = ‖p.coeff 0‖ * ‖p.reverse.roots.esymm k‖ := by
        rw [coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits _) hk', hdeg, hindex, hlead]
        simp [norm_pow]
      _ ≤ ‖p.coeff 0‖ * ((p.natDegree.choose k : ℝ) * a ^ k) := by
        have h := norm_esymm_le_of_norm_le hsmall k
        rw [hcard] at h
        exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ ≤ ‖p.coeff 0‖ * ((p.natDegree : ℝ) ^ k * a ^ k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hchoose (by positivity)) (norm_nonneg _)
      _ = (1 / 2 : ℝ) ^ k * ‖p.coeff 0‖ := by rw [← mul_pow, hscale, mul_comm]
  have hgeom (n : ℕ) : (∑ j ∈ range n, (1 / 2 : ℝ) ^ (j + 1)) = 1 - (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
  calc
    _ ≤ ∑ j ∈ range p.natDegree, (1 / 2 : ℝ) ^ (j + 1) * ‖p.coeff 0‖ :=
      sum_le_sum fun j hj => hbound (j + 1) (mem_range.mp hj)
    _ = (1 - (1 / 2 : ℝ) ^ p.natDegree) * ‖p.coeff 0‖ := by rw [← sum_mul, hgeom]
    _ < ‖p.coeff 0‖ := mul_lt_of_lt_one_left (norm_pos_iff.mpr hc) (by
      have h : 0 < (1 / 2 : ℝ) ^ p.natDegree := by positivity
      linarith)

/-- A failed emptiness test guarantees a complex root in the closed disc of radius `2 * R`. -/
theorem exists_root_near_of_testEmpty_false {g : Polynomial ℤ} {d : ℕ} {m R : ℤ}
    (hg : g ≠ 0) (hd : g.natDegree = d) (hR : 1 ≤ R) (htest : testEmpty g d m R = false) :
    ∃ z : ℂ, (complexify g).IsRoot z ∧ ‖z - (m : ℂ)‖ ≤ 2 * (R : ℝ) := by
  by_contra! hfar
  let p := g.comp (C m + C R * X)
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hRne : R ≠ 0 := by omega
  have hpdeg : p.natDegree = d := by
    dsimp only [p]
    rw [natDegree_comp, add_comm (C m), natDegree_add_C, natDegree_C_mul_X _ hRne,
      mul_one, hd]
  have hp : p ≠ 0 := by
    intro hp
    have hzero : g.natDegree = 0 := hd.trans (hpdeg.symm.trans (by simp [hp]))
    have heq : p = g := by
      dsimp [p]
      conv_lhs => rw [eq_C_of_natDegree_eq_zero hzero, C_comp]
      exact (eq_C_of_natDegree_eq_zero hzero).symm
    exact hg (heq.symm.trans hp)
  have hnormalized (w : ℂ) (hw : (complexify p).IsRoot w) : 2 ≤ ‖w‖ := by
    rw [IsRoot.def, complexify, eval_map] at hw
    simp only [p, eval₂_comp, eval₂_add, eval₂_mul, eval₂_C, eval₂_X] at hw
    have hroot : (complexify g).IsRoot ((m : ℂ) + (R : ℂ) * w) := by
      simpa only [IsRoot.def, complexify, eval_map, Int.coe_castRingHom] using hw
    have h := (hfar _ hroot).le
    rw [add_sub_cancel_left, norm_mul, Complex.norm_intCast, abs_of_pos hRpos,
      mul_comm (2 : ℝ)] at h
    exact le_of_mul_le_mul_left h hRpos
  let q := testPolynomial g d m R
  obtain ⟨hq, hqdeg⟩ := graeffe_iterate_ne_zero_and_degree hp (graeffeCount d)
  have hqc : complexify q ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hq
  have hqcdeg : (complexify q).natDegree = d := by
    rw [complexify, natDegree_map_eq_of_injective Int.cast_injective]
    exact hqdeg.trans hpdeg
  have hdominance := constant_dominates_of_far_roots hqc (fun z hz => by
    obtain ⟨w, hw, hwz⟩ := exists_isRoot_pow_of_graeffe_iterate (graeffeCount d) hz
    rw [hqcdeg, ← hwz, norm_pow]
    exact (two_mul_le_graeffe_power d).trans
      (pow_le_pow_left₀ (by norm_num) (hnormalized w hw) _))
  simp only [complexify, natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective,
    coeff_map, Int.coe_castRingHom, Complex.norm_intCast, ← Int.cast_abs] at hdominance
  exact (of_decide_eq_false htest) (by exact_mod_cast hdominance)

end IntegerRootsFN.Main

set_option autoImplicit false

namespace IntegerRootsFN.Main

open Polynomial

/-- The terminal disk cover and the Mahler estimate give the candidate bounds. -/
theorem statistics_of_terminal_cover
    (reverseTest : ∀ (g : Polynomial ℤ) (d : ℕ) (m : ℤ),
      (complexify g).natDegree = d → complexify g ≠ 0 → 0 < d →
      testEmpty g d m 3 = false →
      ∃ z : ℂ, (complexify g).IsRoot z ∧ ‖z-(m:ℂ)‖ ≤ 6)
    (n b : ℕ) (f : Polynomial ℤ) (hf : Valid f n b) :
    (searchCandidates f n b).length ≤ 21 * min n b ∧
      (pointSize (searchCandidates f n b) : ℝ) ≤
        21 * (5 * (min n b : ℕ) + (b : ℝ) + (1 : ℝ) / 2 * logTwo ((min n b : ℕ) + 1)) := by
  classical
  let g := truncate f n b
  let p := complexify g
  let d := min n b
  let Z := p.roots.toFinset
  obtain ⟨hdeg,hne⟩ := complexify_truncate_degree_ne_zero hf
  have hpos : 0 < d := lt_min hf.1 hf.2.1
  have hd : Z.card ≤ d := by
    calc
      Z.card ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' _
      _ = d := hdeg
  have hcover : ∀ r ∈ searchCandidates f n b, ∃ z ∈ Z, ‖z-(r:ℂ)‖ ≤ 7 := by
    intro r hr
    obtain ⟨m,hm,hrm⟩ := searchScales_terminal g d b [0] hr
    obtain ⟨z,hz,hzm⟩ := reverseTest g d m hdeg hne hpos hm
    have hmr : ‖(m : ℂ)-(r : ℂ)‖ ≤ 1 := by
      rw [norm_sub_rev, ← Int.cast_sub, Complex.norm_intCast]
      exact_mod_cast hrm
    refine ⟨z, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hz), ?_⟩
    exact (norm_sub_le_norm_sub_add_norm_sub z (m : ℂ) (r : ℂ)).trans (by linarith)
  obtain ⟨hlen,hsize⟩ := bounds_of_root_cover (searchCandidates f n b)
    (searchScales_nodup _ _ _ _ _) Z hcover
  refine ⟨hlen.trans (Nat.mul_le_mul_left _ hd), hsize.trans ?_⟩
  have hdc : (Z.card : ℝ) ≤ (min n b : ℕ) := by exact_mod_cast hd
  have hlog := truncate_log_root_size_le hf
  change ∑ z ∈ Z, logTwo (max 1 ‖z‖) ≤ _ at hlog
  linarith

end IntegerRootsFN.Main

set_option autoImplicit false

open IntegerRootsFN.Main

theorem solution :
    ∀ (n b : ℕ) (f : Polynomial ℤ), Valid f n b →
      (searchCandidates f n b).length ≤ 21 * min n b ∧
      (pointSize (searchCandidates f n b) : ℝ) ≤
        21 * (5 * (min n b : ℕ) + (b : ℝ) + (1 : ℝ) / 2 * logTwo ((min n b : ℕ) + 1)) := by
  intro n b f hf
  obtain ⟨hdeg,hne⟩ := complexify_truncate_degree_ne_zero hf
  refine statistics_of_terminal_cover
    (fun g d m hgd hgne hdpos htest => ?_) n b f hf
  have hgd' : g.natDegree = d := by
    rw [← Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective g]
    simpa only [complexify] using hgd
  have hg0 : g ≠ 0 := fun h => hgne (by simp [complexify, h])
  obtain ⟨z,hz,hzm⟩ := exists_root_near_of_testEmpty_false hg0 hgd' (by norm_num) htest
  exact ⟨z,hz,by norm_num at hzm; linarith⟩

#print axioms solution
