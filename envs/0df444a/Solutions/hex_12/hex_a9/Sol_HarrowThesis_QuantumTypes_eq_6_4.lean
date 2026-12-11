-- Prove2me | solution 1 for HarrowThesis.QuantumTypes.eq_6_4
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-11T07:53:51.982532+00:00
-- url     : https://prove2.me/submissions/a183dd8b-4867-4fac-a6bc-00e23f31ad45

import Mathlib
import Definitions.hex_85.hex_71.Def_HarrowThesis_QuantumTypes_Basic

open scoped Matrix
set_option autoImplicit false

noncomputable section

open scoped Matrix

namespace HarrowThesis.QuantumTypes

/-- A string's letter-product regrouped by letter. -/
theorem h64_string_prod {R : Type*} [CommMonoid R] {d n : ℕ} (f : Fin d → R)
    (x : Fin n → Fin d) : ∏ k, f (x k) = ∏ j, f j ^ typeOf x j := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ x (fun k => f (x k))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_congr rfl (fun k hk => by rw [(Finset.mem_filter.1 hk).2]), Finset.prod_const]
  rfl

/-- The letter counts of a string add up to its length. -/
theorem h64_type_sum {d n : ℕ} (x : Fin n → Fin d) : ∑ j, typeOf x j = n := by
  classical
  have := Finset.card_eq_sum_card_fiberwise (f := x) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this.symm

/-- `|T_t|` is the multinomial coefficient (coefficient comparison in `(Σ_j X_j)^n`). -/
theorem h64_card {d n : ℕ} (t : Fin d → ℕ) (ht : ∑ j, t j = n) :
    (typeClass n t).card = Nat.multinomial Finset.univ t := by
  classical
  have key : (∑ j : Fin d, (MvPolynomial.X j : MvPolynomial (Fin d) ℕ)) ^ n =
      ∑ x : Fin n → Fin d, ∏ j : Fin d, (MvPolynomial.X j) ^ typeOf x j := by
    have h1 : (∑ j : Fin d, (MvPolynomial.X j : MvPolynomial (Fin d) ℕ)) ^ n =
        ∏ _k : Fin n, ∑ j : Fin d, (MvPolynomial.X j : MvPolynomial (Fin d) ℕ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1, Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun x _ => h64_string_prod _ x
  have hind : ∀ k : Fin d → ℕ, (Finsupp.equivFunOnFinite.symm t =
      Finsupp.indicator Finset.univ (fun i _ => k i)) ↔ t = k := by
    intro k
    rw [Finsupp.ext_iff, funext_iff]
    simp [Finsupp.indicator_apply]
  have hc := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm t)) key
  rw [Finset.sum_pow_eq_sum_piAntidiag] at hc
  simp only [MvPolynomial.coeff_sum, ← MvPolynomial.C_eq_coe_nat, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_prod_X_pow, hind, mul_ite, mul_one, mul_zero] at hc
  rw [Finset.sum_ite_eq] at hc
  rw [if_pos (by rw [Finset.mem_piAntidiag]; exact ⟨ht, fun i _ => Finset.mem_univ i⟩)] at hc
  rw [Nat.cast_id] at hc
  rw [hc, Finset.sum_boole, Nat.cast_id]
  simp [typeClass, eq_comm]

/-- `t! t^s ≤ s! t^t` for naturals. -/
theorem h64_fact (s t : ℕ) : t.factorial * t ^ s ≤ s.factorial * t ^ t := by
  rcases le_total t s with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 := Nat.factorial_mul_pow_le_factorial (m := t) (n := m)
    have h2 : t ^ m ≤ (t + 1) ^ m := Nat.pow_le_pow_left (Nat.le_succ t) m
    calc t.factorial * t ^ (t + m) = t.factorial * t ^ m * t ^ t := by ring
      _ ≤ t.factorial * (t + 1) ^ m * t ^ t := by gcongr
      _ ≤ (t + m).factorial * t ^ t := by gcongr
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 := Nat.factorial_mul_descFactorial (n := s + m) (k := m) (by omega)
    rw [Nat.add_sub_cancel] at h1
    have h2 := Nat.descFactorial_le_pow (s + m) m
    calc (s + m).factorial * (s + m) ^ s = s.factorial * (s + m).descFactorial m * (s + m) ^ s := by
          rw [h1]
      _ ≤ s.factorial * (s + m) ^ m * (s + m) ^ s := by gcongr
      _ = s.factorial * (s + m) ^ (s + m) := by ring

theorem h64_iid {d n : ℕ} (P : Fin d → ℝ) (t : Fin d → ℕ) :
    iidProb P (typeClass n t) = ((typeClass n t).card : ℝ) * ∏ j, P j ^ t j := by
  unfold iidProb
  rw [Finset.sum_congr rfl (fun x hx => by
    rw [h64_string_prod P x, (Finset.mem_filter.1 hx).2]), Finset.sum_const, nsmul_eq_mul]

theorem h64_total {d n : ℕ} (P : Fin d → ℝ) (hP : IsProbVec P) :
    ∑ x : Fin n → Fin d, ∏ k, P (x k) = 1 := by
  classical
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin d)))
    (fun _ j => P j)
  rw [Fintype.piFinset_univ] at h
  rw [← h, hP.2, Finset.prod_const_one]

theorem h64_le_one {d n : ℕ} (P : Fin d → ℝ) (hP : IsProbVec P) (S : Finset (Fin n → Fin d)) :
    iidProb P S ≤ 1 := by
  rw [← h64_total (n := n) P hP]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun x _ _ => Finset.prod_nonneg fun k _ => hP.1 (x k)

/-- `2^{-nD(t̄‖P)} = 2^{nH(t̄)} ∏_j P_j^{t_j}` whenever `P_j > 0` on the support of `t`. -/
theorem h64_letter {d n : ℕ} (hn : 0 < n) (t : Fin d → ℕ) (P : Fin d → ℝ)
    (hpos : ∀ j, 0 < t j → 0 < P j) :
    (2 : ℝ) ^ (-((n : ℝ) * ∑ j, typeFrac n t j * Real.logb 2 (typeFrac n t j / P j))) =
      (2 : ℝ) ^ ((n : ℝ) * shannonEntropy (typeFrac n t)) * ∏ j, P j ^ t j := by
  unfold shannonEntropy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
    Real.rpow_sum_of_pos (by norm_num), Real.rpow_sum_of_pos (by norm_num),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases Nat.eq_zero_or_pos (t j) with h0 | hp
  · simp [typeFrac, h0]
  · have hQ : 0 < typeFrac n t j := div_pos (by exact_mod_cast hp) (by exact_mod_cast hn)
    have hPj := hpos j hp
    have hnQ : (n : ℝ) * typeFrac n t j = t j := by
      unfold typeFrac; field_simp
    rw [Real.logb_div hQ.ne' hPj.ne', Real.negMulLog]
    conv_rhs => rw [← Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hPj]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    rw [show -((n : ℝ) * (typeFrac n t j * (Real.logb 2 (typeFrac n t j) - Real.logb 2 (P j)))) =
        -((n : ℝ) * typeFrac n t j) * Real.logb 2 (typeFrac n t j) +
          ((n : ℝ) * typeFrac n t j) * Real.logb 2 (P j) by ring,
      show (n : ℝ) * (-typeFrac n t j * Real.log (typeFrac n t j) / Real.log 2) =
        -((n : ℝ) * typeFrac n t j) * Real.logb 2 (typeFrac n t j) by rw [Real.logb]; ring, hnQ]
    ring

theorem h64_frac_prob {d n : ℕ} (hn : 0 < n) (t : Fin d → ℕ) (ht : IsType d n t) :
    IsProbVec (typeFrac n t) := by
  refine ⟨fun j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  unfold typeFrac
  rw [← Finset.sum_div, ← Nat.cast_sum, ht]
  exact div_self (by exact_mod_cast hn.ne')

/-- `1 = 2^{nH(t̄)} ∏_j t̄_j^{t_j}`. -/
theorem h64_selfid {d n : ℕ} (hn : 0 < n) (t : Fin d → ℕ) :
    (2 : ℝ) ^ ((n : ℝ) * shannonEntropy (typeFrac n t)) * ∏ j, typeFrac n t j ^ t j = 1 := by
  rw [← h64_letter hn t (typeFrac n t) (fun j hj => div_pos (by exact_mod_cast hj)
    (by exact_mod_cast hn))]
  have : ∀ j, typeFrac n t j * Real.logb 2 (typeFrac n t j / typeFrac n t j) = 0 := by
    intro j
    by_cases h : typeFrac n t j = 0
    · rw [h, zero_mul]
    · rw [div_self h, Real.logb_one, mul_zero]
  simp [this]

/-- The type class of `t` is the most likely one under `t̄`. -/
theorem h64_max {d n : ℕ} (hn : 0 < n) (t s : Fin d → ℕ) (ht : IsType d n t)
    (hs : ∑ j, s j = n) :
    iidProb (typeFrac n t) (typeClass n s) ≤ iidProb (typeFrac n t) (typeClass n t) := by
  rw [h64_iid, h64_iid, h64_card s hs, h64_card t ht]
  have hpow : ∀ u : Fin d → ℕ, ∑ j, u j = n →
      ∏ j, typeFrac n t j ^ u j = (∏ j, (t j : ℝ) ^ u j) / (n : ℝ) ^ n := by
    intro u hu
    unfold typeFrac
    rw [Finset.prod_congr rfl (fun j _ => div_pow _ _ _), Finset.prod_div_distrib,
      Finset.prod_pow_eq_pow_sum, hu]
  rw [hpow s hs, hpow t ht, ← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hnat : Nat.multinomial Finset.univ s * ∏ j, t j ^ s j ≤
      Nat.multinomial Finset.univ t * ∏ j, t j ^ t j := by
    have hS := Nat.multinomial_spec (s := Finset.univ) (f := s)
    have hT := Nat.multinomial_spec (s := Finset.univ) (f := t)
    rw [hs] at hS
    rw [ht] at hT
    have hpos : 0 < (∏ j, (s j).factorial) * ∏ j, (t j).factorial :=
      Nat.mul_pos (Finset.prod_pos fun j _ => Nat.factorial_pos _)
        (Finset.prod_pos fun j _ => Nat.factorial_pos _)
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    have hle : ∏ j, ((t j).factorial * t j ^ s j) ≤ ∏ j, ((s j).factorial * t j ^ t j) :=
      Finset.prod_le_prod' fun j _ => h64_fact (s j) (t j)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hle
    calc (Nat.multinomial Finset.univ s * (∏ j, t j ^ s j)) *
          ((∏ j, (s j).factorial) * (∏ j, (t j).factorial))
        = ((∏ j, (s j).factorial) * Nat.multinomial Finset.univ s) *
            ((∏ j, (t j).factorial) * (∏ j, t j ^ s j)) := by ring
      _ ≤ n.factorial * ((∏ j, (s j).factorial) * (∏ j, t j ^ t j)) := by
          rw [hS]; exact Nat.mul_le_mul_left _ hle
      _ = ((∏ j, (t j).factorial) * Nat.multinomial Finset.univ t) *
            ((∏ j, (s j).factorial) * (∏ j, t j ^ t j)) := by rw [hT]
      _ = (Nat.multinomial Finset.univ t * (∏ j, t j ^ t j)) *
          ((∏ j, (s j).factorial) * (∏ j, (t j).factorial)) := by ring
  exact_mod_cast hnat

/-- `1 ≤ (n+1)^d · t̄^{⊗n}(T_t)`. -/
theorem h64_lower_prob {d n : ℕ} (hn : 0 < n) (t : Fin d → ℕ) (ht : IsType d n t) :
    1 ≤ (n + 1 : ℝ) ^ d * iidProb (typeFrac n t) (typeClass n t) := by
  classical
  set S : Finset (Fin d → ℕ) := Finset.univ.image (fun x : Fin n → Fin d => typeOf x) with hS
  have hsum : ∑ s ∈ S, iidProb (typeFrac n t) (typeClass n s) = 1 := by
    rw [← h64_total (n := n) (typeFrac n t) (h64_frac_prob hn t ht)]
    exact Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x)) _
  have hcard : S.card ≤ (n + 1) ^ d := by
    have hinj : Set.InjOn (fun (s : Fin d → ℕ) (j : Fin d) => (⟨min (s j) n, by omega⟩ : Fin (n + 1)))
        (S : Set (Fin d → ℕ)) := by
      intro a ha b hb hab
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hb
      funext j
      have h1 := congrFun hab j
      simp only [Fin.mk.injEq] at h1
      have hx : typeOf x j ≤ n := by
        have := Finset.single_le_sum (f := fun i => typeOf x i) (fun i _ => Nat.zero_le _)
          (Finset.mem_univ j)
        rwa [h64_type_sum] at this
      have hy : typeOf y j ≤ n := by
        have := Finset.single_le_sum (f := fun i => typeOf y i) (fun i _ => Nat.zero_le _)
          (Finset.mem_univ j)
        rwa [h64_type_sum] at this
      omega
    have := Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
    simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using this
  calc (1 : ℝ) = ∑ s ∈ S, iidProb (typeFrac n t) (typeClass n s) := hsum.symm
    _ ≤ ∑ _s ∈ S, iidProb (typeFrac n t) (typeClass n t) := by
        refine Finset.sum_le_sum fun s hs => h64_max hn t s ht ?_
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hs
        exact h64_type_sum x
    _ = (S.card : ℝ) * iidProb (typeFrac n t) (typeClass n t) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n + 1 : ℝ) ^ d * iidProb (typeFrac n t) (typeClass n t) := by
        apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun x _ =>
          Finset.prod_nonneg fun k _ => (h64_frac_prob hn t ht).1 _)
        exact_mod_cast hcard

theorem h64_main {d n : ℕ} (hn : 0 < n) (t : Fin d → ℕ) (ht : IsType d n t) :
    ((n + 1 : ℝ) ^ d)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * shannonEntropy (typeFrac n t)) ≤
        ((typeClass n t).card : ℝ) ∧
      (typeClass n t).card = Nat.multinomial Finset.univ t ∧
      ((typeClass n t).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * shannonEntropy (typeFrac n t)) := by
  have hid := h64_selfid hn t
  have hcardid : ((typeClass n t).card : ℝ) =
      (2 : ℝ) ^ ((n : ℝ) * shannonEntropy (typeFrac n t)) *
        iidProb (typeFrac n t) (typeClass n t) := by
    rw [h64_iid, ← mul_assoc, mul_comm _ ((typeClass n t).card : ℝ), mul_assoc, hid, mul_one]
  have h2 : (0 : ℝ) < 2 ^ ((n : ℝ) * shannonEntropy (typeFrac n t)) := by positivity
  refine ⟨?_, h64_card t ht, ?_⟩
  · rw [hcardid]
    have hlow := h64_lower_prob hn t ht
    have hpos : (0 : ℝ) < (n + 1 : ℝ) ^ d := by positivity
    rw [inv_mul_le_iff₀ hpos]
    calc (2 : ℝ) ^ ((n : ℝ) * shannonEntropy (typeFrac n t))
        = 2 ^ ((n : ℝ) * shannonEntropy (typeFrac n t)) * 1 := (mul_one _).symm
      _ ≤ 2 ^ ((n : ℝ) * shannonEntropy (typeFrac n t)) *
          ((n + 1 : ℝ) ^ d * iidProb (typeFrac n t) (typeClass n t)) := by gcongr
      _ = (n + 1 : ℝ) ^ d * (2 ^ ((n : ℝ) * shannonEntropy (typeFrac n t)) *
          iidProb (typeFrac n t) (typeClass n t)) := by ring
  · rw [hcardid]
    calc 2 ^ ((n : ℝ) * shannonEntropy (typeFrac n t)) * iidProb (typeFrac n t) (typeClass n t)
        ≤ 2 ^ ((n : ℝ) * shannonEntropy (typeFrac n t)) * 1 := by
          gcongr; exact h64_le_one _ (h64_frac_prob hn t ht) _
      _ = _ := mul_one _

theorem h65_main {d n : ℕ} (hn : 0 < n) (t : Fin d → ℕ) (ht : IsType d n t)
    (P : Fin d → ℝ) (hP : IsProbVec P) :
    ((n + 1 : ℝ) ^ d)⁻¹ * expNegMul n (relEntropy (typeFrac n t) P) ≤
        iidProb P (typeClass n t) ∧
      iidProb P (typeClass n t) ≤ expNegMul n (relEntropy (typeFrac n t) P) := by
  obtain ⟨hlow, -, hup⟩ := h64_main hn t ht
  rw [h64_iid]
  by_cases hD : ∃ j, 0 < typeFrac n t j ∧ P j = 0
  · have hE : relEntropy (typeFrac n t) P = ⊤ := by unfold relEntropy; rw [if_pos hD]
    have hzero : ∏ j, P j ^ t j = 0 := by
      obtain ⟨j, hj, hPj⟩ := hD
      have htj : 0 < t j := by
        by_contra h
        push Not at h
        have : t j = 0 := by omega
        simp [typeFrac, this] at hj
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hPj, zero_pow htj.ne'])
    rw [hE, hzero]
    simp [expNegMul]
  · have hpos : ∀ j, 0 < t j → 0 < P j := by
      intro j hj
      rcases (hP.1 j).lt_or_eq with h | h
      · exact h
      · exact absurd ⟨j, div_pos (by exact_mod_cast hj) (by exact_mod_cast hn), h.symm⟩ hD
    have hE : expNegMul n (relEntropy (typeFrac n t) P) =
        (2 : ℝ) ^ ((n : ℝ) * shannonEntropy (typeFrac n t)) * ∏ j, P j ^ t j := by
      unfold expNegMul relEntropy
      rw [if_neg hD, if_neg (EReal.coe_ne_top _), EReal.toReal_coe]
      exact h64_letter hn t P hpos
    have hprod : 0 ≤ ∏ j, P j ^ t j := Finset.prod_nonneg fun j _ => pow_nonneg (hP.1 j) _
    rw [hE]
    constructor
    · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hlow hprod
    · exact mul_le_mul_of_nonneg_right hup hprod

end HarrowThesis.QuantumTypes

open HarrowThesis.QuantumTypes in
theorem solution {d n : ℕ} (hn : 0 < n) (t : Fin d → ℕ) (ht : IsType d n t) :
    ((n + 1 : ℝ) ^ d)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * shannonEntropy (typeFrac n t)) ≤
        ((typeClass n t).card : ℝ) ∧
      (typeClass n t).card = Nat.multinomial Finset.univ t ∧
      ((typeClass n t).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * shannonEntropy (typeFrac n t)) :=
  h64_main hn t ht
