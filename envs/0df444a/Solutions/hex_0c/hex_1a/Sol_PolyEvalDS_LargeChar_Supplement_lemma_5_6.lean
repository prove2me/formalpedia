-- Prove2me | solution 1 for PolyEvalDS.LargeChar.Supplement.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T08:31:44.560414+00:00
-- url     : https://prove2.me/submissions/6e99c91b-6dd0-4427-ac96-b6104e575675

import Mathlib
open Polynomial

private noncomputable def mahlerC (p : ℂ[X]) : ℝ :=
  ‖p.leadingCoeff‖ * (p.roots.map fun z => max 1 ‖z‖).prod

private lemma mahlerC_nonneg (p : ℂ[X]) : 0 ≤ mahlerC p := by
  refine mul_nonneg (norm_nonneg _) (Multiset.prod_nonneg fun r hr => ?_)
  rcases Multiset.mem_map.mp hr with ⟨z, _, rfl⟩
  exact le_trans zero_le_one (le_max_left _ _)

private lemma mahlerC_mul {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    mahlerC (p * q) = mahlerC p * mahlerC q := by
  unfold mahlerC
  rw [Polynomial.leadingCoeff_mul, norm_mul, Polynomial.roots_mul (mul_ne_zero hp hq),
    Multiset.map_add, Multiset.prod_add]
  ring

private lemma complex_mul_conj_re (z : ℂ) : (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma zeta_orthog (N : ℕ) (hN : 0 < N) (i j : ℕ) (hi : i < N) (hj : j < N) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
    ∑ k ∈ Finset.range N, (ζ ^ i * starRingEnd ℂ (ζ ^ j)) ^ k = if i = j then (N : ℂ) else 0 := by
  intro ζ
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hζ_conj : starRingEnd ℂ ζ = Complex.exp (-(2 * Real.pi * Complex.I / (N : ℂ))) := by
    dsimp [ζ]
    rw [← Complex.exp_conj, map_div₀, map_mul, map_mul, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, map_natCast]
    ring_nf
  have hw_eq : ζ ^ i * starRingEnd ℂ (ζ ^ j) =
      Complex.exp (2 * Real.pi * Complex.I * (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) / (N : ℂ)) := by
    rw [map_pow, hζ_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hw_eq]
  split_ifs with hij
  · subst hij
    simp
  · set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) / (N : ℂ))
    have hwN : w ^ N = 1 := by
      dsimp [w]
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
          (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((i : ℤ) - (j : ℤ))
    have hw_ne : w ≠ 1 := by
      intro h1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hm' : (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) / (N : ℂ) = (m : ℂ) := by
        have hmul : (2 * Real.pi * Complex.I) * ((((i : ℤ) - (j : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
            (2 * Real.pi * Complex.I) * (m : ℂ) := by
          calc (2 * Real.pi * Complex.I) * ((((i : ℤ) - (j : ℤ) : ℤ) : ℂ) / (N : ℂ))
              = 2 * Real.pi * Complex.I * (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) / (N : ℂ) := by ring
            _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
            _ = (2 * Real.pi * Complex.I) * (m : ℂ) := mul_comm _ _
        exact mul_left_cancel₀ h2piI hmul
      have hdiv : (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) = ((m * (N : ℤ) : ℤ) : ℂ) := by
        have hm'' : (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) = (m : ℂ) * (N : ℂ) := (div_eq_iff hN_ne).mp hm'
        rw [Int.cast_mul, Int.cast_natCast]
        exact hm''
      have hint : (i : ℤ) - (j : ℤ) = m * (N : ℤ) := Int.cast_inj.mp hdiv
      have hiZ : (i : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr hi
      have hjZ : (j : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr hj
      have hlt_abs : |(i : ℤ) - (j : ℤ)| < (N : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
      have hm_ne : m ≠ 0 := by
        intro hz
        subst hz
        simp at hint
        omega
      have hm1 : 1 ≤ |m| := Int.one_le_abs hm_ne
      have hge : (N : ℤ) ≤ |m * (N : ℤ)| := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg N)]
        exact le_mul_of_one_le_left (Int.natCast_nonneg N) hm1
      rw [← hint] at hge
      linarith [hlt_abs]
    rw [geom_sum_eq hw_ne N, hwN, sub_self, zero_div]

private lemma roots_of_unity_parseval (N : ℕ) (hN : 0 < N) (r : ℂ[X]) (hr : r.natDegree < N) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
    ∑ k ∈ Finset.range N, ‖r.eval (ζ ^ k)‖ ^ 2 =
      (N : ℝ) * ∑ i ∈ Finset.range N, ‖r.coeff i‖ ^ 2 := by
  intro ζ
  have heval : ∀ z : ℂ, r.eval z = ∑ i ∈ Finset.range N, r.coeff i * z ^ i := fun z =>
    r.eval_eq_sum_range' hr z
  have hsumC :
      (∑ k ∈ Finset.range N, r.eval (ζ ^ k) * starRingEnd ℂ (r.eval (ζ ^ k))) =
        (N : ℂ) * ∑ i ∈ Finset.range N, r.coeff i * starRingEnd ℂ (r.coeff i) := by
    have hterm : ∀ k : ℕ,
        r.eval (ζ ^ k) * starRingEnd ℂ (r.eval (ζ ^ k)) =
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            (r.coeff i * starRingEnd ℂ (r.coeff j)) * (ζ ^ i * starRingEnd ℂ (ζ ^ j)) ^ k := by
      intro k
      rw [heval (ζ ^ k), map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, map_pow]
      have hpow1 : (ζ ^ k) ^ i = (ζ ^ i) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
      have hpow2 : ((starRingEnd ℂ ζ) ^ k) ^ j = ((starRingEnd ℂ ζ) ^ j) ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]
      rw [hpow1, hpow2]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hswap : ∀ i : ℕ,
        (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
          (r.coeff i * starRingEnd ℂ (r.coeff j)) * (ζ ^ i * starRingEnd ℂ (ζ ^ j)) ^ k) =
        ∑ j ∈ Finset.range N, (r.coeff i * starRingEnd ℂ (r.coeff j)) *
          ∑ k ∈ Finset.range N, (ζ ^ i * starRingEnd ℂ (ζ ^ j)) ^ k := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hswap]
    have hdiag : ∀ i ∈ Finset.range N,
        (∑ j ∈ Finset.range N, (r.coeff i * starRingEnd ℂ (r.coeff j)) *
          ∑ k ∈ Finset.range N, (ζ ^ i * starRingEnd ℂ (ζ ^ j)) ^ k) =
        (r.coeff i * starRingEnd ℂ (r.coeff i)) * (N : ℂ) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hinner : ∀ j ∈ Finset.range N,
          (r.coeff i * starRingEnd ℂ (r.coeff j)) *
            ∑ k ∈ Finset.range N, (ζ ^ i * starRingEnd ℂ (ζ ^ j)) ^ k =
          if j = i then (r.coeff i * starRingEnd ℂ (r.coeff i)) * (N : ℂ) else 0 := by
        intro j hj
        rw [Finset.mem_range] at hj
        rw [zeta_orthog N hN i j hi hj]
        by_cases hij : j = i
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hi)]
    rw [Finset.sum_congr rfl hdiag, ← Finset.sum_mul, mul_comm]
  have hre := congrArg Complex.re hsumC
  simp only [Complex.re_sum, complex_mul_conj_re] at hre
  have hN_re : ((N : ℂ) * ∑ i ∈ Finset.range N, r.coeff i * starRingEnd ℂ (r.coeff i)).re =
      (N : ℝ) * ∑ i ∈ Finset.range N, ‖r.coeff i‖ ^ 2 := by
    have hc : (N : ℂ) = ((N : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => complex_mul_conj_re _
  rw [hre, hN_re]

private noncomputable def blaschkeProd (s : Multiset ℂ) : ℂ[X] :=
  (s.map fun a => if ‖a‖ ≤ 1 then X - C a else C (starRingEnd ℂ a) * X - 1).prod

private lemma blaschkeProd_props (s : Multiset ℂ) :
    (blaschkeProd s).natDegree = s.card ∧
    (blaschkeProd s).leadingCoeff ≠ 0 ∧
    ‖(blaschkeProd s).leadingCoeff‖ = (s.map fun a => max 1 ‖a‖).prod ∧
    ∀ z : ℂ, ‖z‖ = 1 →
      ‖(blaschkeProd s).eval z‖ = ‖(s.map fun a => X - C a).prod.eval z‖ := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [blaschkeProd]
  | @cons a s ih =>
    rcases ih with ⟨ih_deg, ih_lc_ne, ih_lc_norm, ih_eval⟩
    let fa : ℂ[X] := if ‖a‖ ≤ 1 then X - C a else C (starRingEnd ℂ a) * X - 1
    have hfa_deg : fa.natDegree = 1 := by
      dsimp [fa]
      split_ifs with ha
      · exact Polynomial.natDegree_X_sub_C a
      · have ha0 : starRingEnd ℂ a ≠ 0 := by
          intro hz
          have ha0' : a = 0 := (map_eq_zero (starRingEnd ℂ)).mp hz
          rw [ha0', norm_zero] at ha
          exact ha zero_le_one
        rw [← C_1, Polynomial.natDegree_sub_C, Polynomial.natDegree_C_mul_X _ ha0]
    have hfa_lc : fa.leadingCoeff = if ‖a‖ ≤ 1 then 1 else starRingEnd ℂ a := by
      dsimp [fa]
      split_ifs with ha
      · rw [Polynomial.leadingCoeff_X_sub_C]
      · have ha0 : starRingEnd ℂ a ≠ 0 := by
          intro hz
          have ha0' : a = 0 := (map_eq_zero (starRingEnd ℂ)).mp hz
          rw [ha0', norm_zero] at ha
          exact ha zero_le_one
        have hdeg1 : (C (starRingEnd ℂ a) * X - 1).natDegree = 1 := by
          rw [← C_1, Polynomial.natDegree_sub_C, Polynomial.natDegree_C_mul_X _ ha0]
        rw [Polynomial.leadingCoeff, hdeg1, Polynomial.coeff_sub,
          show (1 : ℂ[X]) = C 1 from rfl, Polynomial.coeff_C_succ, sub_zero,
          Polynomial.coeff_C_mul_X, if_pos rfl]
    have hfa_lc_ne : fa.leadingCoeff ≠ 0 := by
      rw [hfa_lc]
      split_ifs with ha
      · exact one_ne_zero
      · intro hz
        have ha0' : a = 0 := (map_eq_zero (starRingEnd ℂ)).mp hz
        rw [ha0', norm_zero] at ha
        exact ha zero_le_one
    have hfa_lc_norm : ‖fa.leadingCoeff‖ = max 1 ‖a‖ := by
      rw [hfa_lc]
      split_ifs with ha
      · rw [norm_one, max_eq_left ha]
      · have hgt : 1 ≤ ‖a‖ := le_of_not_ge ha
        rw [Complex.norm_conj, max_eq_right hgt]
    have hfa_eval : ∀ z : ℂ, ‖z‖ = 1 → ‖fa.eval z‖ = ‖(X - C a).eval z‖ := by
      intro z hz
      dsimp [fa]
      split_ifs with ha
      · rfl
      · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_one]
        have hz_conj : starRingEnd ℂ z * z = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
        calc ‖starRingEnd ℂ a * z - 1‖
            = ‖starRingEnd ℂ a * z - starRingEnd ℂ z * z‖ := by rw [hz_conj]
          _ = ‖starRingEnd ℂ (a - z) * z‖ := by rw [map_sub]; ring_nf
          _ = ‖starRingEnd ℂ (a - z)‖ * ‖z‖ := norm_mul _ _
          _ = ‖a - z‖ * 1 := by rw [Complex.norm_conj, hz]
          _ = ‖z - a‖ := by rw [mul_one, norm_sub_rev]
    have hprod_eq : blaschkeProd (a ::ₘ s) = fa * blaschkeProd s := by
      simp [blaschkeProd, fa]
    have hlc_mul : (fa * blaschkeProd s).leadingCoeff = fa.leadingCoeff * (blaschkeProd s).leadingCoeff :=
      Polynomial.leadingCoeff_mul' (mul_ne_zero hfa_lc_ne ih_lc_ne)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hprod_eq, Polynomial.natDegree_mul' (mul_ne_zero hfa_lc_ne ih_lc_ne), hfa_deg, ih_deg,
        Multiset.card_cons]
      ring
    · rw [hprod_eq, hlc_mul]
      exact mul_ne_zero hfa_lc_ne ih_lc_ne
    · rw [hprod_eq, hlc_mul, norm_mul, hfa_lc_norm, ih_lc_norm, Multiset.map_cons, Multiset.prod_cons]
    · intro z hz
      rw [hprod_eq, Polynomial.eval_mul, norm_mul, hfa_eval z hz, ih_eval z hz]
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, norm_mul]

private lemma mahlerC_le_l2 (p : ℂ[X]) (hp : p ≠ 0) :
    mahlerC p ≤ Real.sqrt (∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖ ^ 2) := by
  let N : ℕ := p.natDegree + 1
  have hN : 0 < N := Nat.succ_pos _
  let q : ℂ[X] := C p.leadingCoeff * blaschkeProd p.roots
  obtain ⟨hb_deg, hb_lc_ne, hb_lc_norm, hb_eval⟩ := blaschkeProd_props p.roots
  have hp_splits : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = p.natDegree := hp_splits.natDegree_eq_card_roots.symm
  have hp_lc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hq_deg : q.natDegree = p.natDegree := by
    dsimp [q]
    rw [Polynomial.natDegree_C_mul hp_lc_ne, hb_deg, hcard]
  have hq_lc : ‖q.coeff p.natDegree‖ = mahlerC p := by
    have hcoeff : q.coeff p.natDegree = q.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hq_deg]
    rw [hcoeff]
    dsimp [q]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, norm_mul, hb_lc_norm]
    rfl
  have hq_eval : ∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z‖ = ‖p.eval z‖ := by
    intro z hz
    dsimp [q]
    rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, hb_eval z hz, ← norm_mul]
    congr 1
    calc p.leadingCoeff * (p.roots.map fun a => X - C a).prod.eval z
        = (C p.leadingCoeff * (p.roots.map fun a => X - C a).prod).eval z := by
          rw [Polynomial.eval_mul, Polynomial.eval_C]
      _ = p.eval z := by rw [← hp_splits.eq_prod_roots]
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hζ_norm : ∀ k : ℕ, ‖ζ ^ k‖ = 1 := fun k => by
    rw [norm_pow]
    have h1 : ‖ζ‖ = 1 := by
      dsimp [ζ]
      have harg : 2 * Real.pi * Complex.I / (N : ℂ) = ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_pow]
  have hp_pars := roots_of_unity_parseval N hN p (Nat.lt_succ_self _)
  have hq_pars := roots_of_unity_parseval N hN q (by rw [hq_deg]; exact Nat.lt_succ_self _)
  have heq_eval : ∑ k ∈ Finset.range N, ‖q.eval (ζ ^ k)‖ ^ 2 =
      ∑ k ∈ Finset.range N, ‖p.eval (ζ ^ k)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hq_eval (ζ ^ k) (hζ_norm k)]
  have hsum_eq : ∑ i ∈ Finset.range N, ‖q.coeff i‖ ^ 2 =
      ∑ i ∈ Finset.range N, ‖p.coeff i‖ ^ 2 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hmul : (N : ℝ) * ∑ i ∈ Finset.range N, ‖q.coeff i‖ ^ 2 =
        (N : ℝ) * ∑ i ∈ Finset.range N, ‖p.coeff i‖ ^ 2 := by
      rw [← hq_pars, ← hp_pars, heq_eval]
    exact mul_left_cancel₀ hN_pos.ne' hmul
  have hmem : p.natDegree ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_succ_self _)
  have hle_sum : ‖q.coeff p.natDegree‖ ^ 2 ≤ ∑ i ∈ Finset.range N, ‖q.coeff i‖ ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg ‖q.coeff i‖) hmem
  rw [hq_lc, hsum_eq] at hle_sum
  exact Real.le_sqrt_of_sq_le hle_sum

theorem solution (d : ℕ) (f g h : ℤ[X]) (hf0 : f ≠ 0)
    (hf_deg : f.natDegree ≤ d) (hg_deg : g.natDegree ≤ d)
    (hf_coeff : ∀ i, f.coeff i ∈ ({-1, 0, 1} : Set ℤ))
    (hg_coeff : ∀ i, g.coeff i ∈ ({-1, 0, 1} : Set ℤ))
    (hhf : h ∣ f) :
    ((|resultant g h| : ℤ) : ℝ) ≤ ((d : ℝ) + 1) ^ ((3 * (d : ℝ)) / 2) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hexp_nn : 0 ≤ (3 * (d : ℝ)) / 2 := by positivity
  by_cases hg0 : g = 0
  · subst hg0
    rw [Polynomial.resultant_zero_left]
    have hle1 : |((0 : ℤ) ^ h.natDegree * h.coeff 0 ^ (0 : ℤ[X]).natDegree)| ≤ 1 := by
      simp only [Polynomial.natDegree_zero, pow_zero, mul_one]
      cases h.natDegree <;> simp
    have hle1r : ((|(0 : ℤ) ^ h.natDegree * h.coeff 0 ^ (0 : ℤ[X]).natDegree| : ℤ) : ℝ) ≤ 1 := by
      exact_mod_cast hle1
    exact hle1r.trans (Real.one_le_rpow hd1 hexp_nn)
  · rcases hhf with ⟨q, hfq⟩
    have hh0 : h ≠ 0 := by intro hz; subst hz; simp [hf0] at hfq
    have hq0 : q ≠ 0 := by intro hz; subst hz; simp [hf0] at hfq
    let φ : ℤ →+* ℂ := Int.castRingHom ℂ
    have hφ_inj : Function.Injective φ := Int.cast_injective
    let fC : ℂ[X] := f.map φ
    let gC : ℂ[X] := g.map φ
    let hC : ℂ[X] := h.map φ
    let qC : ℂ[X] := q.map φ
    have hfC0 : fC ≠ 0 := fun hz => hf0 (Polynomial.map_injective φ hφ_inj (hz.trans (Polynomial.map_zero φ).symm))
    have hgC0 : gC ≠ 0 := fun hz => hg0 (Polynomial.map_injective φ hφ_inj (hz.trans (Polynomial.map_zero φ).symm))
    have hhC0 : hC ≠ 0 := fun hz => hh0 (Polynomial.map_injective φ hφ_inj (hz.trans (Polynomial.map_zero φ).symm))
    have hqC0 : qC ≠ 0 := fun hz => hq0 (Polynomial.map_injective φ hφ_inj (hz.trans (Polynomial.map_zero φ).symm))
    have hfC_deg : fC.natDegree = f.natDegree := Polynomial.natDegree_map_eq_of_injective hφ_inj f
    have hgC_deg : gC.natDegree = g.natDegree := Polynomial.natDegree_map_eq_of_injective hφ_inj g
    have hhC_deg : hC.natDegree = h.natDegree := Polynomial.natDegree_map_eq_of_injective hφ_inj h
    have hh_deg : h.natDegree ≤ d :=
      (Polynomial.natDegree_le_of_dvd ⟨q, hfq⟩ hf0).trans hf_deg
    have hfqC : fC = hC * qC := by dsimp [fC, hC, qC]; rw [hfq, Polynomial.map_mul]
    have hmah_q_ge1 : 1 ≤ mahlerC qC := by
      have hlc_ge1 : 1 ≤ ‖qC.leadingCoeff‖ := by
        have hlc_eq : qC.leadingCoeff = ((q.leadingCoeff : ℤ) : ℂ) := by
          rw [Polynomial.leadingCoeff_map_of_injective hφ_inj]
          rfl
        rw [hlc_eq, Complex.norm_intCast]
        have hlc_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
        exact_mod_cast Int.one_le_abs hlc_ne
      have hprod_ge1 : 1 ≤ (qC.roots.map fun z => max 1 ‖z‖).prod :=
        Multiset.one_le_prod fun r hr => by
          rcases Multiset.mem_map.mp hr with ⟨z, _, rfl⟩
          exact le_max_left _ _
      exact one_le_mul_of_one_le_of_one_le hlc_ge1 hprod_ge1
    have hmah_h_le_f : mahlerC hC ≤ mahlerC fC := by
      have hmul : mahlerC fC = mahlerC hC * mahlerC qC := by rw [hfqC, mahlerC_mul hhC0 hqC0]
      rw [hmul]
      exact le_mul_of_one_le_right (mahlerC_nonneg hC) hmah_q_ge1
    have hmah_f_le : mahlerC fC ≤ Real.sqrt ((d : ℝ) + 1) := by
      refine (mahlerC_le_l2 fC hfC0).trans (Real.sqrt_le_sqrt ?_)
      have hcoeff_le : ∀ i : ℕ, ‖fC.coeff i‖ ^ 2 ≤ 1 := fun i => by
        have hci : fC.coeff i = ((f.coeff i : ℤ) : ℂ) := by simp [fC, φ]
        rw [hci, Complex.norm_intCast]
        have hmem := hf_coeff i
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with h | h | h <;> simp [h]
      calc ∑ i ∈ Finset.range (fC.natDegree + 1), ‖fC.coeff i‖ ^ 2
          ≤ ∑ _i ∈ Finset.range (fC.natDegree + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => hcoeff_le i
        _ = (fC.natDegree : ℝ) + 1 := by simp [Nat.cast_add]
        _ ≤ (d : ℝ) + 1 := by rw [hfC_deg]; linarith [show (f.natDegree : ℝ) ≤ (d : ℝ) from by exact_mod_cast hf_deg]
    have hmah_h : mahlerC hC ≤ Real.sqrt ((d : ℝ) + 1) := hmah_h_le_f.trans hmah_f_le
    have hres_C : ((|resultant g h| : ℤ) : ℝ) =
        ‖hC.leadingCoeff‖ ^ gC.natDegree * (hC.roots.map fun z => ‖gC.eval z‖).prod := by
      have h1 : ((|resultant g h| : ℤ) : ℝ) = ‖((resultant g h : ℤ) : ℂ)‖ := by simp
      rw [h1]
      have hmap : ((resultant g h : ℤ) : ℂ) = resultant gC hC := by
        have hrm := Polynomial.resultant_map_map g h g.natDegree h.natDegree φ
        calc ((resultant g h : ℤ) : ℂ)
            = φ (resultant g h g.natDegree h.natDegree) := rfl
          _ = (g.map φ).resultant (h.map φ) g.natDegree h.natDegree := hrm.symm
          _ = resultant gC hC := by dsimp [gC, hC]; rw [hgC_deg, hhC_deg]
      have hnorm_prod : ∀ m : Multiset ℂ,
          ‖(m.map fun z => gC.eval z).prod‖ = (m.map fun z => ‖gC.eval z‖).prod := fun m => by
        induction m using Multiset.induction_on with
        | empty => simp
        | @cons a s ih => simp [ih]
      rw [hmap, Polynomial.resultant_comm gC hC gC.natDegree hC.natDegree,
        Polynomial.resultant_eq_prod_eval hC gC gC.natDegree le_rfl (IsAlgClosed.splits hC)]
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      congr 1
      exact hnorm_prod hC.roots
    have heval_bnd : ∀ z : ℂ, ‖gC.eval z‖ ≤ ((d : ℝ) + 1) * (max 1 ‖z‖) ^ d := by
      intro z
      rw [gC.eval_eq_sum_range]
      calc ‖∑ i ∈ Finset.range (gC.natDegree + 1), gC.coeff i * z ^ i‖
          ≤ ∑ i ∈ Finset.range (gC.natDegree + 1), ‖gC.coeff i * z ^ i‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range (gC.natDegree + 1), (max 1 ‖z‖) ^ d := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ d := by
              have hi' : i ≤ gC.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              omega
            have hci : ‖gC.coeff i‖ ≤ 1 := by
              have hci' : gC.coeff i = ((g.coeff i : ℤ) : ℂ) := by simp [gC, φ]
              rw [hci', Complex.norm_intCast]
              have hmem := hg_coeff i
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
              rcases hmem with h | h | h <;> simp [h]
            have hzpow : ‖z ^ i‖ ≤ (max 1 ‖z‖) ^ d := by
              rw [norm_pow]
              calc ‖z‖ ^ i ≤ (max 1 ‖z‖) ^ i := pow_le_pow_left₀ (norm_nonneg z) (le_max_right _ _) i
                _ ≤ (max 1 ‖z‖) ^ d := pow_le_pow_right₀ (le_max_left _ _) hi_le
            calc ‖gC.coeff i * z ^ i‖ = ‖gC.coeff i‖ * ‖z ^ i‖ := norm_mul _ _
              _ ≤ 1 * (max 1 ‖z‖) ^ d := mul_le_mul hci hzpow (norm_nonneg _) zero_le_one
              _ = (max 1 ‖z‖) ^ d := one_mul _
        _ = ((gC.natDegree : ℝ) + 1) * (max 1 ‖z‖) ^ d := by simp [Nat.cast_add]
        _ ≤ ((d : ℝ) + 1) * (max 1 ‖z‖) ^ d := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) d)
            rw [hgC_deg]; exact_mod_cast Nat.add_le_add_right hg_deg 1
    have hprod_bnd : (hC.roots.map fun z => ‖gC.eval z‖).prod ≤
        ((d : ℝ) + 1) ^ d * ((hC.roots.map fun z => max 1 ‖z‖).prod) ^ d := by
      have h1 : (hC.roots.map fun z => ‖gC.eval z‖).prod ≤
          (hC.roots.map fun z => ((d : ℝ) + 1) * (max 1 ‖z‖) ^ d).prod := by
        induction hC.roots using Multiset.induction_on with
        | empty => simp
        | @cons a s ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons]
          exact mul_le_mul (heval_bnd a) ih
            (Multiset.prod_nonneg fun r hr => by
              rcases Multiset.mem_map.mp hr with ⟨z, _, rfl⟩; exact norm_nonneg _)
            (by positivity)
      have h2 : (hC.roots.map fun z => ((d : ℝ) + 1) * (max 1 ‖z‖) ^ d).prod =
          ((d : ℝ) + 1) ^ hC.roots.card * ((hC.roots.map fun z => max 1 ‖z‖).prod) ^ d := by
        induction hC.roots using Multiset.induction_on with
        | empty => simp
        | @cons a s ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.card_cons, pow_succ',
            Multiset.map_cons, Multiset.prod_cons, mul_pow]
          ring
      have hcard_h : hC.roots.card = hC.natDegree := (IsAlgClosed.splits hC).natDegree_eq_card_roots.symm
      have hpow_d : ((d : ℝ) + 1) ^ hC.roots.card ≤ ((d : ℝ) + 1) ^ d := by
        refine pow_le_pow_right₀ hd1 ?_
        rw [hcard_h, hhC_deg]; exact hh_deg
      rw [h2] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right hpow_d (pow_nonneg (Multiset.prod_nonneg ?_) d))
      intro r hr
      rcases Multiset.mem_map.mp hr with ⟨z, _, rfl⟩
      exact le_trans zero_le_one (le_max_left _ _)
    have hlc_pow : ‖hC.leadingCoeff‖ ^ gC.natDegree ≤ ‖hC.leadingCoeff‖ ^ d := by
      have hlc1 : 1 ≤ ‖hC.leadingCoeff‖ := by
        have hlc_eq : hC.leadingCoeff = ((h.leadingCoeff : ℤ) : ℂ) := by
          rw [Polynomial.leadingCoeff_map_of_injective hφ_inj]
          rfl
        rw [hlc_eq, Complex.norm_intCast]
        have hlc_ne : h.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh0
        exact_mod_cast Int.one_le_abs hlc_ne
      rw [hgC_deg]
      exact pow_le_pow_right₀ hlc1 hg_deg
    have hsqrt_pow : (mahlerC hC) ^ d ≤ ((d : ℝ) + 1) ^ ((d : ℝ) / 2) := by
      calc (mahlerC hC) ^ d ≤ (Real.sqrt ((d : ℝ) + 1)) ^ d :=
            pow_le_pow_left₀ (mahlerC_nonneg hC) hmah_h d
        _ = (((d : ℝ) + 1) ^ ((1 : ℝ) / 2)) ^ (d : ℝ) := by
            rw [Real.sqrt_eq_rpow, Real.rpow_natCast]
        _ = ((d : ℝ) + 1) ^ ((1 : ℝ) / 2 * (d : ℝ)) :=
            (Real.rpow_mul (by positivity) ((1 : ℝ) / 2) (d : ℝ)).symm
        _ = ((d : ℝ) + 1) ^ ((d : ℝ) / 2) := by congr 1; ring
    have hrhs_add : ((d : ℝ) + 1) ^ d * ((d : ℝ) + 1) ^ ((d : ℝ) / 2) =
        ((d : ℝ) + 1) ^ ((3 * (d : ℝ)) / 2) := by
      rw [← Real.rpow_natCast ((d : ℝ) + 1) d, ← Real.rpow_add (by positivity)]
      congr 1; ring
    rw [hres_C]
    calc ‖hC.leadingCoeff‖ ^ gC.natDegree * (hC.roots.map fun z => ‖gC.eval z‖).prod
        ≤ ‖hC.leadingCoeff‖ ^ d * (((d : ℝ) + 1) ^ d * ((hC.roots.map fun z => max 1 ‖z‖).prod) ^ d) :=
          mul_le_mul hlc_pow hprod_bnd
            (Multiset.prod_nonneg fun r hr => by rcases Multiset.mem_map.mp hr with ⟨z, _, rfl⟩; exact norm_nonneg _)
            (pow_nonneg (norm_nonneg _) d)
      _ = ((d : ℝ) + 1) ^ d * (mahlerC hC) ^ d := by
          unfold mahlerC; rw [mul_pow]; ring
      _ ≤ ((d : ℝ) + 1) ^ d * ((d : ℝ) + 1) ^ ((d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hsqrt_pow (pow_nonneg (by positivity) d)
      _ = ((d : ℝ) + 1) ^ ((3 * (d : ℝ)) / 2) := hrhs_add
