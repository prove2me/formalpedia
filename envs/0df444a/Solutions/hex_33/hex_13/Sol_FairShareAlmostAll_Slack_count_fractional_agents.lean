-- Prove2me | solution 1 for FairShareAlmostAll.Slack.count_fractional_agents
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:51:40.511024+00:00
-- url     : https://prove2.me/submissions/5641024c-2700-4809-b5ff-1abb101f2e20

import Mathlib
import Definitions.hex_5f.hex_5f.Def_AnyPriceShare_Bidding_Basic
import Definitions.hex_87.hex_4d.Def_FairShareAlmostAll_Slack_FiniteAllocation
import Definitions.hex_89.hex_1e.Def_FairShareAlmostAll_Slack_Instance
import Definitions.hex_71.hex_e3.Def_FairShareAlmostAll_Slack_Buckets
import Definitions.hex_a4.hex_8c.Def_FairShareAlmostAll_Slack_ConfigurationPolytope
import Theorems.hex_aa.hex_ab.Thm_FairShareAlmostAll_Slack_bucket_supply

open FairShareAlmostAll.Slack

namespace FSAA_COUNT

lemma log_q_ge {q : ℕ} (hq : 16 ≤ q) : 1 ≤ Real.log (q : ℝ) := by
  have hq16r : (16 : ℝ) ≤ q := by exact_mod_cast hq
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

lemma cap_le_one {q : ℕ} (hq : 16 ≤ q) : cap q ≤ 1 := by
  have hq16r : (16 : ℝ) ≤ q := by exact_mod_cast hq
  have hl := log_q_ge hq
  unfold cap
  rw [div_le_one (by positivity)]
  nlinarith

lemma log_one_add_inv_ge {q : ℕ} (hq : 1 ≤ q) :
    1 / (2 * (q : ℝ)) ≤ Real.log (1 + 1 / (q : ℝ)) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0 : ℝ) < 1 + 1 / (q : ℝ) := by positivity
  have h := Real.one_sub_inv_le_log_of_pos hpos
  refine le_trans ?_ h
  have : 1 - (1 + 1 / (q : ℝ))⁻¹ = 1 / ((q : ℝ) + 1) := by
    field_simp; ring
  rw [this]
  apply one_div_le_one_div_of_le (by positivity)
  linarith

lemma threshold_bound {q : ℕ} (hq : 16 ≤ q) {z : ℝ} (hz : 0 < z) (hzc : z ≤ cap q) :
    (thresholdIndex q z : ℝ) ≤ 2 + 2 * (q : ℝ) * Real.log (1 / z) := by
  have hq1 : 1 ≤ q := by omega
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hz1 : z ≤ 1 := le_trans hzc (cap_le_one hq)
  have hL : 0 ≤ Real.log (1 / z) := Real.log_nonneg (by rw [le_div_iff₀ hz]; linarith)
  have hlg := log_one_add_inv_ge hq1
  have hlpos : 0 < Real.log (1 + 1 / (q : ℝ)) := lt_of_lt_of_le (by positivity) hlg
  set a := Real.log (1 / z) / Real.log (1 + 1 / (q : ℝ)) with ha
  have ha0 : 0 ≤ a := div_nonneg hL hlpos.le
  have hceil := Nat.ceil_lt_add_one (R := ℝ) ha0
  have hab : a ≤ 2 * (q : ℝ) * Real.log (1 / z) := by
    rw [ha, div_le_iff₀ hlpos]
    have : 1 ≤ 2 * (q : ℝ) * Real.log (1 + 1 / (q : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hlg (by positivity : (0 : ℝ) ≤ 2 * q)
      rwa [show 2 * (q : ℝ) * (1 / (2 * q)) = 1 by field_simp] at this
    nlinarith
  unfold thresholdIndex
  push_cast
  linarith

lemma card_filter_range {m a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) :
    (Finset.univ.filter (fun g : Fin m => a ≤ g.val ∧ g.val < b)).card = b - a := by
  have hlt : ∀ v ∈ Finset.Ico a b, v < m := by
    intro v hv; rw [Finset.mem_Ico] at hv; omega
  have : Finset.univ.filter (fun g : Fin m => a ≤ g.val ∧ g.val < b) =
      (Finset.Ico a b).attachFin hlt := by
    ext g; simp [Finset.mem_attachFin]
  rw [this, Finset.card_attachFin, Nat.card_Ico]

lemma bucket_card_eq {q m k : ℕ} (hk : 0 < k) (hkm : prefixSize q k ≤ m) :
    (bucket q m k).card = prescribedSize q k := by
  classical
  have hsucc : prefixSize q k = prefixSize q (k - 1) + prescribedSize q k := by
    unfold prefixSize
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp [Finset.sum_range_succ]
  have : bucket q m k =
      Finset.univ.filter (fun g : Fin m => prefixSize q (k - 1) ≤ g.val ∧ g.val < prefixSize q k) := by
    unfold bucket; rfl
  rw [this, card_filter_range (by omega) hkm]
  omega

lemma pow_ge_inv {q : ℕ} (hq : 1 ≤ q) {z : ℝ} (hz : 0 < z) :
    1 / z ≤ (1 + 1 / (q : ℝ)) ^ (⌈Real.log (1 / z) / Real.log (1 + 1 / (q : ℝ))⌉₊) := by
  have hlg := log_one_add_inv_ge hq
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlpos : 0 < Real.log (1 + 1 / (q : ℝ)) := lt_of_lt_of_le (by positivity) hlg
  have hb : (0 : ℝ) < 1 + 1 / (q : ℝ) := by positivity
  set N := ⌈Real.log (1 / z) / Real.log (1 + 1 / (q : ℝ))⌉₊
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
  have h1 : Real.log (1 / z) / Real.log (1 + 1 / (q : ℝ)) ≤ N := Nat.le_ceil _
  rwa [div_le_iff₀ hlpos] at h1

lemma cutoff_le_threshold {n m : ℕ} (X : Instance n m) (q : ℕ) (h : ConstructionAssumptions X q)
    (i : Fin n) {z : ℝ} (hz : 0 < z) (hzb : z ≤ X.entitlement i) :
    cutoff X q i ≤ thresholdIndex q z := by
  have hbs := bucket_supply X q h
  have hq16 : 16 ≤ q := h.2.1
  have hq1 : 1 ≤ q := by omega
  set H := bucketCount q m
  set k := thresholdIndex q z with hk
  have hk1 : 1 ≤ k := by rw [hk]; unfold thresholdIndex; omega
  have hH2 : 2 ≤ H := hbs.2.1
  by_cases hkH : H ≤ k
  · have : cutoff X q i ≤ H := by
      unfold cutoff
      apply Nat.sInf_le
      exact ⟨by omega, le_rfl, Or.inl rfl⟩
    omega
  · push Not at hkH
    unfold cutoff
    apply Nat.sInf_le
    refine ⟨hk1, hkH.le, Or.inr ?_⟩
    have hpre : prefixSize q k < m := hbs.2.2.2.1 k (by omega) hkH
    rw [bucket_card_eq (by omega) hpre.le]
    have hb : 0 < X.entitlement i := X.entitlement_pos i
    have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hpow := pow_ge_inv hq1 hz
    have hk' : k - 1 = ⌈Real.log (1 / z) / Real.log (1 + 1 / (q : ℝ))⌉₊ := by
      rw [hk]; unfold thresholdIndex; omega
    unfold prescribedSize
    rw [hk']
    refine le_trans ?_ (Nat.le_ceil _)
    calc (q : ℝ) / X.entitlement i ≤ (q : ℝ) / z := by
          apply div_le_div_of_nonneg_left (by positivity) hz hzb
      _ = (q : ℝ) * (1 / z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)


lemma two_positive {n m : ℕ} (X : Instance n m) (q : ℕ) (D : Fin n → FiniteLaw (Finset (Fin m)))
    (x : Fin n → Finset (Fin m) → ℝ) (hF : Feasible X q D x)
    (i : Fin n) (hi : i ∈ fractionalAgents X q D x) :
    ∃ Pp ∈ configurationSupport q (D i), ∃ Pm ∈ configurationSupport q (D i),
      Pp ≠ Pm ∧ 0 < x i Pp ∧ 0 < x i Pm := by
  classical
  unfold fractionalAgents integralAgents at hi
  simp only [Finset.mem_sdiff, Finset.mem_filter, not_and] at hi
  obtain ⟨hact, hno⟩ := hi
  have hsum := hF.2.2.1 i hact
  set S := configurationSupport q (D i)
  have hnn : ∀ P, 0 ≤ x i P := hF.1 i
  obtain ⟨Pp, hPp, hpos⟩ : ∃ P ∈ S, 0 < x i P := by
    by_contra hc
    push Not at hc
    have : ∑ P ∈ S, x i P = 0 :=
      Finset.sum_eq_zero (fun P hP => le_antisymm (hc P hP) (hnn P))
    linarith
  have hle : x i Pp ≤ 1 := hsum ▸ Finset.single_le_sum (fun P _ => hnn P) hPp
  have hne1 : x i Pp ≠ 1 := fun h => hno hact ⟨Pp, hPp, h⟩
  have hrest : ∑ P ∈ S.erase Pp, x i P = 1 - x i Pp := by
    rw [← Finset.sum_erase_add _ _ hPp] at hsum; linarith
  obtain ⟨Pm, hPm, hpos'⟩ : ∃ P ∈ S.erase Pp, 0 < x i P := by
    by_contra hc
    push Not at hc
    have : ∑ P ∈ S.erase Pp, x i P = 0 :=
      Finset.sum_eq_zero (fun P hP => le_antisymm (hc P hP) (hnn P))
    have : x i Pp < 1 := lt_of_le_of_ne hle hne1
    linarith
  exact ⟨Pp, hPp, Pm, Finset.mem_of_mem_erase hPm, (Finset.ne_of_mem_erase hPm).symm, hpos, hpos'⟩

lemma feasible_add {n m : ℕ} (X : Instance n m) (q : ℕ) (D : Fin n → FiniteLaw (Finset (Fin m)))
    (x d : Fin n → Finset (Fin m) → ℝ) (hx : Feasible X q D x)
    (hd1 : ∀ i P, i ∉ active X ∨ P ∉ configurationSupport q (D i) → d i P = 0)
    (hd2 : ∀ i ∈ active X, ∑ P ∈ configurationSupport q (D i), d i P = 0)
    (hd3 : ∀ j ∈ Finset.Icc 2 (bucketCount q m),
      ∑ i ∈ active X, ∑ P ∈ configurationSupport q (D i), request X q j i P * d i P = 0)
    (hd4 : ∀ i P, |d i P| ≤ x i P) :
    Feasible X q D (fun i P => x i P + d i P) := by
  refine ⟨fun i P => ?_, fun i P h => ?_, fun i hi => ?_, fun j hj => ?_⟩
  · have := hd4 i P
    linarith [neg_abs_le (d i P)]
  · show x i P + d i P = 0
    rw [hx.2.1 i P h, hd1 i P h]; ring
  · show ∑ P ∈ configurationSupport q (D i), (x i P + d i P) = 1
    rw [Finset.sum_add_distrib, hx.2.2.1 i hi, hd2 i hi]; ring
  · have := hx.2.2.2 j hj
    show ∑ i ∈ active X, ∑ P ∈ configurationSupport q (D i), request X q j i P * (x i P + d i P) ≤ _
    simp only [mul_add, Finset.sum_add_distrib]
    rw [hd3 j hj]; linarith

end FSAA_COUNT

open FSAA_COUNT in
theorem solution {n m : ℕ} (X : Instance n m) (q : ℕ) (h : SlackAssumptions X q)
    (D : Fin n → FiniteLaw (Finset (Fin m)))
    (hD : ∀ i ∈ active X, certificate (X.value i) (X.entitlement i) (target X i) (D i))
    (x : Fin n → Finset (Fin m) → ℝ) (hx : Vertex X q D x)
    (z : ℝ) (hz : 0 < z) (hzc : z ≤ cap q) :
    (fractionalAbove X q D x z).card ≤ thresholdIndex q z ∧
    (thresholdIndex q z : ℝ) ≤ 2 + 2 * (q : ℝ) * Real.log (1 / z) := by
  classical
  refine ⟨?_, threshold_bound h.1.2.1 hz hzc⟩
  set F := fractionalAbove X q D x z with hFdef
  set k := thresholdIndex q z with hk
  have hk1 : 1 ≤ k := by rw [hk]; unfold thresholdIndex; omega
  have hxF := hx.1
  have hFmem : ∀ i ∈ F, i ∈ fractionalAgents X q D x ∧ z ≤ X.entitlement i := by
    intro i hi; rw [hFdef] at hi; unfold fractionalAbove at hi; simpa using hi
  have hfracact : ∀ i ∈ fractionalAgents X q D x, i ∈ active X := by
    intro i hi; unfold fractionalAgents at hi; exact (Finset.mem_sdiff.mp hi).1
  have hFact : F ⊆ active X := fun i hi => hfracact i (hFmem i hi).1
  have hcut : ∀ i ∈ F, cutoff X q i ≤ k := fun i hi =>
    cutoff_le_threshold X q h.1 i hz (hFmem i hi).2
  by_contra hcon
  push Not at hcon
  have hch : ∀ i, ∃ Pp : Finset (Fin m), ∃ Pm : Finset (Fin m), i ∈ F →
      (Pp ∈ configurationSupport q (D i) ∧ Pm ∈ configurationSupport q (D i) ∧
        Pp ≠ Pm ∧ 0 < x i Pp ∧ 0 < x i Pm) := by
    intro i
    by_cases hi : i ∈ F
    · obtain ⟨Pp, hPp, Pm, hPm, hne, h1, h2⟩ := two_positive X q D x hxF i (hFmem i hi).1
      exact ⟨Pp, Pm, fun _ => ⟨hPp, hPm, hne, h1, h2⟩⟩
    · exact ⟨∅, ∅, fun h => absurd h hi⟩
  choose Pp Pm hPP using hch
  let coeff : Fin k → Fin n → ℝ := fun r i =>
    if r.val = 0 then tailFraction X q i (Pp i) - tailFraction X q i (Pm i)
    else request X q (r.val + 1) i (Pp i) - request X q (r.val + 1) i (Pm i)
  let M : Matrix (Fin k) F ℝ := Matrix.of fun r i => coeff r i.val
  have hker : LinearMap.ker (Matrix.mulVecLin M) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    exact hcon
  obtain ⟨δ, hδker, hδne⟩ := (Submodule.ne_bot_iff _).mp hker
  have hrow : ∀ r : Fin k, ∑ i : F, coeff r i.val * δ i = 0 := by
    intro r
    have := congrFun (LinearMap.mem_ker.mp hδker) r
    simpa [Matrix.mulVec, dotProduct, M] using this
  let δ' : Fin n → ℝ := fun i => if h : i ∈ F then δ ⟨i, h⟩ else 0
  have hδ'zero : ∀ i, i ∉ F → δ' i = 0 := fun i hi => by simp [δ', hi]
  have hrow' : ∀ r : Fin k, ∑ i ∈ F, coeff r i * δ' i = 0 := by
    intro r
    rw [← hrow r, ← Finset.sum_coe_sort F]
    apply Finset.sum_congr rfl
    rintro ⟨i, hi⟩ _
    simp [δ', hi]
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  set μ0 := F.inf' hFne (fun i => min (x i (Pp i)) (x i (Pm i))) with hμ0
  have hμ0pos : 0 < μ0 := by
    rw [hμ0, Finset.lt_inf'_iff]
    intro i hi
    obtain ⟨-, -, -, h1, h2⟩ := hPP i hi
    exact lt_min h1 h2
  set S := ∑ i ∈ F, |δ' i| + 1 with hS
  have hSpos : 0 < S := by positivity
  set t := μ0 / S with ht
  have htpos : 0 < t := div_pos hμ0pos hSpos
  have hstep : ∀ i ∈ F, t * |δ' i| ≤ min (x i (Pp i)) (x i (Pm i)) := by
    intro i hi
    have h1 : |δ' i| ≤ S := by
      have := Finset.single_le_sum (f := fun i => |δ' i|) (fun i _ => abs_nonneg _) hi
      linarith
    have h2 : μ0 ≤ min (x i (Pp i)) (x i (Pm i)) := Finset.inf'_le _ hi
    calc t * |δ' i| = μ0 * (|δ' i| / S) := by rw [ht]; ring
      _ ≤ μ0 * 1 := by
          apply mul_le_mul_of_nonneg_left _ hμ0pos.le
          rw [div_le_one hSpos]; exact h1
      _ ≤ _ := by linarith
  let d : Fin n → Finset (Fin m) → ℝ := fun i P =>
    t * ((if P = Pp i then δ' i else 0) - (if P = Pm i then δ' i else 0))
  have hinner : ∀ (c : Finset (Fin m) → ℝ) (i : Fin n),
      ∑ P ∈ configurationSupport q (D i), c P * d i P = t * (δ' i * (c (Pp i) - c (Pm i))) := by
    intro c i
    by_cases hi : i ∈ F
    · obtain ⟨hp, hm, -, -, -⟩ := hPP i hi
      rw [Finset.sum_congr rfl (g := fun P => t * (if P = Pp i then c P * δ' i else 0) -
        t * (if P = Pm i then c P * δ' i else 0))]
      · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq',
          Finset.sum_ite_eq', if_pos hp, if_pos hm]
        ring
      · intro P _
        simp only [d]
        split_ifs <;> ring
    · simp [d, hδ'zero i hi]
  have hd1 : ∀ i P, i ∉ active X ∨ P ∉ configurationSupport q (D i) → d i P = 0 := by
    intro i P hP
    by_cases hi : i ∈ F
    · obtain ⟨hp, hm, -, -, -⟩ := hPP i hi
      have hne : P ≠ Pp i ∧ P ≠ Pm i := by
        rcases hP with hP | hP
        · exact absurd (hFact hi) hP
        · constructor <;> rintro rfl <;> contradiction
      simp [d, hne.1, hne.2]
    · simp [d, hδ'zero i hi]
  have hd2 : ∀ i ∈ active X, ∑ P ∈ configurationSupport q (D i), d i P = 0 := by
    intro i _
    have := hinner (fun _ => 1) i
    simp only [one_mul, sub_self, mul_zero] at this
    exact this
  have hd3 : ∀ j ∈ Finset.Icc 2 (bucketCount q m),
      ∑ i ∈ active X, ∑ P ∈ configurationSupport q (D i), request X q j i P * d i P = 0 := by
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [Finset.sum_congr rfl (fun i _ => hinner (request X q j i) i)]
    rw [← Finset.sum_subset hFact (fun i _ hi => by rw [hδ'zero i hi]; ring)]
    rw [← Finset.mul_sum]
    apply mul_eq_zero_of_right
    by_cases hjk : j ≤ k
    · let r : Fin k := ⟨j - 1, by omega⟩
      have hc : ∀ i, coeff r i = request X q j i (Pp i) - request X q j i (Pm i) := by
        intro i
        simp only [coeff, r]
        rw [if_neg (by omega), show j - 1 + 1 = j by omega]
      rw [← hrow' r]
      apply Finset.sum_congr rfl
      intro i _
      rw [hc]; ring
    · let r0 : Fin k := ⟨0, by omega⟩
      have hc : ∀ i, coeff r0 i = tailFraction X q i (Pp i) - tailFraction X q i (Pm i) := by
        intro i; simp [coeff, r0]
      have hreq : ∀ i ∈ F, ∀ P, request X q j i P = (bucket q m j).card * tailFraction X q i P := by
        intro i hi P
        unfold request
        rw [if_neg (by have := hcut i hi; omega)]
      calc ∑ i ∈ F, δ' i * (request X q j i (Pp i) - request X q j i (Pm i))
          = ∑ i ∈ F, ((bucket q m j).card : ℝ) * (coeff r0 i * δ' i) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hreq i hi, hreq i hi, hc]; ring
        _ = 0 := by rw [← Finset.mul_sum, hrow' r0, mul_zero]
  have hd4 : ∀ i P, |d i P| ≤ x i P := by
    intro i P
    by_cases hi : i ∈ F
    · obtain ⟨-, -, hne, -, -⟩ := hPP i hi
      have hs := hstep i hi
      by_cases h1 : P = Pp i
      · subst h1
        have : d i (Pp i) = t * δ' i := by simp [d, hne]
        rw [this, abs_mul, abs_of_pos htpos]
        exact le_trans hs (min_le_left _ _)
      · by_cases h2 : P = Pm i
        · subst h2
          have : d i (Pm i) = -(t * δ' i) := by simp [d, h1]
          rw [this, abs_neg, abs_mul, abs_of_pos htpos]
          exact le_trans hs (min_le_right _ _)
        · have : d i P = 0 := by simp [d, h1, h2]
          rw [this, abs_zero]; exact hxF.1 i P
    · have : d i P = 0 := by simp [d, hδ'zero i hi]
      rw [this, abs_zero]; exact hxF.1 i P
  have hfeas1 := feasible_add X q D x d hxF hd1 hd2 hd3 hd4
  have hfeas2 := feasible_add X q D x (fun i P => -d i P) hxF
    (fun i P hP => by rw [hd1 i P hP, neg_zero])
    (fun i hi => by rw [Finset.sum_neg_distrib, hd2 i hi, neg_zero])
    (fun j hj => by simp only [mul_neg, Finset.sum_neg_distrib]; rw [hd3 j hj, neg_zero])
    (fun i P => by rw [abs_neg]; exact hd4 i P)
  have hyw := hx.2 _ _ hfeas1 hfeas2 (fun i P => by ring)
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hδne
  have hi := i0.prop
  obtain ⟨-, -, hne, -, -⟩ := hPP i0.val hi
  have hδi : δ' i0.val = δ i0 := by simp [δ', hi]
  have h1 := congrFun (congrFun hyw i0.val) (Pp i0.val)
  have h2 : d i0.val (Pp i0.val) = t * δ' i0.val := by simp [d, hne]
  have h3 : d i0.val (Pp i0.val) = 0 := by linarith
  rw [h2, hδi] at h3
  rcases mul_eq_zero.mp h3 with h4 | h4
  · linarith
  · exact hi0 h4
