-- Prove2me | solution 1 for EqualPay.lemma_D_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:43:10.061663+00:00
-- url     : https://prove2.me/submissions/68538285-ef9c-40e0-adae-8899005c2e44

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_29.hex_43.Def_EqualPay_RewardClasses
import Definitions.hex_50.hex_c4.Def_EqualPay_BEST
import Definitions.hex_2d.hex_26.Def_EqualPay_Alg6

set_option autoImplicit false
open EqualPay

namespace EPD2

variable {n : ℕ}

lemma f_nonneg (I : Instance n n) (hI : I.IsValid) (S : Finset (Fin n)) : 0 ≤ I.f S := by
  have := hI.1.2.1 (Finset.empty_subset S); rw [hI.1.2.2] at this; exact this

lemma f_mono (I : Instance n n) (hI : I.IsValid) {S T : Finset (Fin n)} (h : S ⊆ T) : I.f S ≤ I.f T :=
  hI.1.2.1 h

lemma xos_clause {f : Finset (Fin n) → ℝ} (hx : IsXOS f) (S : Finset (Fin n)) :
    ∃ w : Fin n → ℝ, (∀ j, 0 ≤ w j) ∧ f S = ∑ j ∈ S, w j ∧ ∀ X, ∑ j ∈ X, w j ≤ f X := by
  obtain ⟨K, hK, w, hw, hf⟩ := hx
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
    (fun k => ∑ j ∈ S, w k j)
  refine ⟨w k, hw k, by rw [hf S, hk], fun X => ?_⟩
  rw [hf X]
  exact Finset.le_sup' (fun k => ∑ j ∈ X, w k j) (Finset.mem_univ k)

lemma xos_subadditive {f : Finset (Fin n) → ℝ} (hx : IsXOS f) : IsSubadditive f := by
  intro S T
  obtain ⟨w, hw, hS, hX⟩ := xos_clause hx (S ∪ T)
  rw [hS]
  have := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := w)
  have h0 : 0 ≤ ∑ j ∈ S ∩ T, w j := Finset.sum_nonneg fun j _ => hw j
  linarith [hX S, hX T]

/-- Lemma 2.7: marginals inside `S` sum to at most the value of the subset. -/
lemma xos_marginals {f : Finset (Fin n) → ℝ} (hx : IsXOS f) (S W : Finset (Fin n)) (hW : W ⊆ S) :
    ∑ i ∈ W, (f S - f (S.erase i)) ≤ f W := by
  obtain ⟨w, hw, hS, hX⟩ := xos_clause hx S
  calc ∑ i ∈ W, (f S - f (S.erase i)) ≤ ∑ i ∈ W, w i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := hX (S.erase i)
        have h2 : ∑ j ∈ S, w j = w i + ∑ j ∈ S.erase i, w j := (Finset.add_sum_erase _ _ (hW hi)).symm
        linarith
    _ ≤ f W := hX W

lemma sum_le_card_max_single {f : Finset (Fin n) → ℝ} (hsub : IsSubadditive f) (hf0 : f ∅ = 0)
    (W : Finset (Fin n)) : f W ≤ ∑ i ∈ W, f {i} := by
  classical
  induction W using Finset.induction_on with
  | empty => simp [hf0]
  | insert a W ha ih =>
    rw [Finset.sum_insert ha, Finset.insert_eq]
    have := hsub {a} W; linarith

section owner
variable (I : Instance n n) (hown : I.owner = id)
include hown

lemma actions_eq (i : Fin n) : I.actions i = {i} := by
  ext j; simp [Instance.actions, hown]

lemma rest_eq (S : Finset (Fin n)) (i : Fin n) : I.rest S i = S.erase i := by
  ext j; simp [Instance.rest, hown, and_comm]

lemma part_eq_of_mem (S : Finset (Fin n)) (i : Fin n) (h : i ∈ S) : I.part S i = {i} := by
  ext j; simp [Instance.part, hown]; intro hj; subst hj; exact h

lemma part_eq_of_not_mem (S : Finset (Fin n)) (i : Fin n) (h : i ∉ S) : I.part S i = ∅ := by
  ext j; simp [Instance.part, hown]; intro hj hj'; subst hj'; exact h hj

lemma restrict_eq (S B : Finset (Fin n)) : I.restrictAgents S B = S ∩ B := by
  ext j; simp [Instance.restrictAgents, hown]

/-- `α^eq(a, S)` induces `S` as soon as every member's cost is covered by its scaled marginal. -/
lemma NE_alphaEq (hI : I.IsValid) (a : ℝ) (S : Finset (Fin n))
    (hS : ∀ i ∈ S, I.c i ≤ a * (I.f S - I.f (S.erase i))) : I.IsNE (alphaEq a S) S := by
  intro i D hD
  rw [actions_eq I hown, Finset.subset_singleton_iff] at hD
  by_cases hi : i ∈ S
  · simp only [alphaEq, if_pos hi]
    rw [part_eq_of_mem I hown S i hi, rest_eq I hown]
    rcases hD with rfl | rfl
    · simp only [Finset.union_empty, Instance.cost, Finset.sum_empty, Finset.sum_singleton, sub_zero]
      have := hS i hi; nlinarith
    · rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hi]
  · simp only [alphaEq, if_neg hi, zero_mul, zero_sub, neg_le_neg_iff]
    rw [part_eq_of_not_mem I hown S i hi]
    rcases hD with rfl | rfl
    · simp [Instance.cost]
    · simp [Instance.cost, hI.1.1 i]


lemma demand_marg (hI : I.IsValid) {p : Fin n → ℝ} {T : Finset (Fin n)} (hT : IsDemand I.f p T)
    {i : Fin n} (hi : i ∈ T) : p i ≤ I.f T - I.f (T.erase i) := by
  have h := hT (T.erase i)
  rw [← Finset.add_sum_erase T p hi] at h; linarith

lemma demandV_subset (hI : I.IsValid) (U : Finset (Fin n)) (k : ℕ) {V : Finset (Fin n)}
    (hV : IsDemand I.f (alg6PricesV U I k) V) : V ⊆ U := by
  intro i hi
  by_contra hiU
  have h := demand_marg I hown hI hV hi
  simp only [alg6PricesV, if_neg hiU] at h
  have h1 := hI.2 V
  have h2 := f_nonneg I hI (V.erase i)
  linarith

end owner

lemma alphaEq_equalPay (a : ℝ) (B : Finset (Fin n)) : IsEqualPay (alphaEq a B) := by
  intro i j hi hj; simp only [alphaEq] at hi hj ⊢; split_ifs at hi hj ⊢ <;> simp_all

lemma sum_alphaEq (a : ℝ) (B : Finset (Fin n)) : ∑ i, alphaEq a B i = B.card * a := by
  simp [alphaEq, Finset.sum_ite_mem]

lemma alphaEq_IR (a : ℝ) (B : Finset (Fin n)) (h0 : 0 ≤ a) (h1 : a ≤ 1) (hs : B.card * a ≤ 1) :
    IsIRContract (alphaEq a B) := by
  refine ⟨fun i => ?_, by rw [sum_alphaEq]; exact hs⟩
  simp only [alphaEq]; split_ifs
  · exact ⟨h0, h1⟩
  · exact ⟨le_rfl, zero_le_one⟩

lemma div_le_one' {c f : ℝ} (hc : 0 ≤ c) (h : c ≤ f) : c / f ≤ 1 := by
  rcases (hc.trans h).lt_or_eq with hf | hf
  · exact (div_le_one hf).mpr h
  · rw [← hf]; simp

lemma cand_good (I : Instance n n) (hown : I.owner = id) (hI : I.IsValid)
    (φ : (Fin n → ℝ) → Finset (Fin n) → ℝ) (tr : Alg6Trace n) (htr : IsAlg6Run I φ tr) :
    ∀ x ∈ tr.candidates I, IsEqualPay x.1 ∧ IsIRContract x.1 ∧ I.IsNE x.1 x.2 := by
  intro x hx
  rcases hx with ⟨i, hci, rfl⟩ | rfl | ⟨k, j, hk8, hkn, hj, rfl⟩
  · have hc0 := hI.1.1 i
    have hf0 := f_nonneg I hI {i}
    refine ⟨alphaEq_equalPay _ _, alphaEq_IR _ _ (div_nonneg hc0 hf0) (div_le_one' hc0 hci)
      (by simpa using div_le_one' hc0 hci), ?_⟩
    apply NE_alphaEq I hown hI
    intro i' hi'
    rw [Finset.mem_singleton] at hi'; subst hi'
    simp only [Finset.erase_singleton, hI.1.2.2, sub_zero]
    rcases hf0.lt_or_eq with hf | hf
    · rw [div_mul_cancel₀ _ hf.ne']
    · rw [← hf] at hci ⊢; simp; linarith
  · refine ⟨alphaEq_equalPay _ _, alphaEq_IR _ _ le_rfl zero_le_one (by simp), ?_⟩
    intro i D hD
    simp only [alphaEq, Finset.mem_univ, if_true, zero_mul, zero_sub, neg_le_neg_iff]
    have : I.cost (I.part (Finset.univ.filter fun i => I.c i = 0) i) = 0 := by
      apply Finset.sum_eq_zero; intro j hj; simp [Instance.part] at hj; exact hj.1
    rw [this]; exact Finset.sum_nonneg fun j _ => hI.1.1 j
  · obtain ⟨-, hU, hUc, hV⟩ := (htr.1 k j hk8 hkn hj)
    have hVU := demandV_subset I hown hI _ k hV
    have hk : (8 : ℝ) ≤ k := by exact_mod_cast hk8
    have hk0 : (0 : ℝ) < k := by linarith
    have hVcard : ((tr.V k j).card : ℝ) ≤ k / 8 := by
      have h1 : (tr.V k j).card ≤ k / 8 := (Finset.card_le_card hVU).trans (hUc ▸ min_le_right _ _)
      have h2 : ((k / 8 : ℕ) : ℝ) ≤ (k : ℝ) / 8 := Nat.cast_div_le
      exact (Nat.cast_le.mpr h1).trans h2
    refine ⟨alphaEq_equalPay _ _, alphaEq_IR _ _ (by positivity) (by rw [div_le_one hk0]; linarith) ?_, ?_⟩
    · calc ((tr.V k j).card : ℝ) * (4 / k) ≤ k / 8 * (4 / k) := by gcongr
        _ = 1 / 2 := by field_simp; ring
        _ ≤ 1 := by norm_num
    · apply NE_alphaEq I hown hI
      intro i hi
      have h := demand_marg I hown hI hV hi
      simp only [alg6PricesV, if_pos (hVU hi)] at h
      have : I.c i = 4 / k * (I.c i * k / 4) := by field_simp
      rw [this]; gcongr

lemma phi_ge_util (I : Instance n n) (φ : (Fin n → ℝ) → Finset (Fin n) → ℝ) (hφ : I.IsBESTOn φ)
    (α : Fin n → ℝ) (hα : IsIRContract α) (S : Finset (Fin n)) : I.principalUtil α S ≤ φ α S :=
  (hφ.1 α hα S).1

lemma util_nonneg (I : Instance n n) (hI : I.IsValid) (α : Fin n → ℝ) (hα : IsIRContract α)
    (S : Finset (Fin n)) : 0 ≤ I.principalUtil α S :=
  mul_nonneg (by linarith [hα.2]) (f_nonneg I hI S)


lemma maxOn_eq (g : Fin n → ℝ) (B : Finset (Fin n)) (i : Fin n) (hi : i ∈ B)
    (hmax : ∀ j ∈ B, g j ≤ g i) : EqualPay.maxOn g B = g i := by
  unfold EqualPay.maxOn
  rw [dif_pos ⟨i, hi⟩]
  exact le_antisymm (Finset.sup'_le _ _ hmax) (Finset.le_sup' g hi)

lemma floor_div8 (k : ℕ) (hk : 8 ≤ k) : (k : ℝ) / 16 ≤ ((k / 8 : ℕ) : ℝ) := by
  have h : k ≤ 16 * (k / 8) := by omega
  have : (k : ℝ) ≤ 16 * ((k / 8 : ℕ) : ℝ) := by exact_mod_cast h
  linarith

theorem lemma_D_2_core (I : Instance n n) (hown : I.owner = id) (hI : I.IsValid) (hxos : IsXOS I.f)
    (φ : (Fin n → ℝ) → Finset (Fin n) → ℝ) (hφ : I.IsBESTOn φ) (t : ℝ) (ht₀ : 0 ≤ t)
    (Ss : Finset (Fin n)) (hSA : Ss ⊆ alg6Aprime I) (ht : t * Ss.card ≤ 1)
    (hdrop : ∀ i ∈ Ss, I.c i ≤ t * (I.f Ss - I.f (Ss.erase i))) (tr : Alg6Trace n)
    (htr : IsAlg6Run I φ tr) :
    ∃ x ∈ tr.candidates I, I.f Ss / 256 ≤ φ x.1 x.2 := by
  classical
  have hsub := xos_subadditive hxos
  have hfSs0 := f_nonneg I hI Ss
  -- the zero candidate
  have hzero : (alphaEq 0 Finset.univ, Finset.univ.filter fun i => I.c i = 0) ∈ tr.candidates I :=
    Or.inr (Or.inl rfl)
  have hgood := cand_good I hown hI φ tr htr
  have hphi0 : ∀ x ∈ tr.candidates I, 0 ≤ φ x.1 x.2 := fun x hx =>
    (util_nonneg I hI x.1 (hgood x hx).2.1 x.2).trans (phi_ge_util I φ hφ x.1 (hgood x hx).2.1 x.2)
  rcases Ss.eq_empty_or_nonempty with hSe | hSne
  · refine ⟨_, hzero, ?_⟩
    rw [hSe, hI.1.2.2]; simpa using hphi0 _ hzero
  -- the best single agent of `A'`
  have hAne : (alg6Aprime I).Nonempty := hSne.mono hSA
  obtain ⟨is, his, hismax⟩ := Finset.exists_max_image (alg6Aprime I) (fun i => I.f {i}) hAne
  set M := I.f {is} with hM
  have hM0 : 0 ≤ M := f_nonneg I hI _
  have hisA : I.c is ≤ I.f {is} / 2 := by simpa [alg6Aprime] using his
  have hcis0 := hI.1.1 is
  have hcand1 : (alphaEq (I.c is / I.f {is}) {is}, {is}) ∈ tr.candidates I :=
    Or.inl ⟨is, by linarith, rfl⟩
  have hphi1 : M / 2 ≤ φ (alphaEq (I.c is / I.f {is}) {is}) {is} := by
    refine le_trans ?_ (phi_ge_util I φ hφ _ (hgood _ hcand1).2.1 _)
    rw [Instance.principalUtil, sum_alphaEq]
    simp only [Finset.card_singleton, Nat.cast_one, one_mul]
    rcases hM0.lt_or_eq with hMp | hMz
    · rw [← hM, sub_mul, div_mul_cancel₀ _ hMp.ne']; linarith
    · rw [← hM, ← hMz]; simp
  -- every member of `Ss` has value at most `M`
  have hSM : ∀ i ∈ Ss, I.f {i} ≤ M := fun i hi => hismax i (hSA hi)
  have hfSsum : I.f Ss ≤ Ss.card * M := by
    calc I.f Ss ≤ ∑ i ∈ Ss, I.f {i} := sum_le_card_max_single hsub hI.1.2.2 Ss
      _ ≤ ∑ _i ∈ Ss, M := Finset.sum_le_sum hSM
      _ = Ss.card * M := by simp
  by_cases hcaseA : I.f Ss ≤ 2 * M
  · exact ⟨_, hcand1, by linarith⟩
  push Not at hcaseA
  by_cases hcaseB : Ss.card < 8
  · refine ⟨_, hcand1, ?_⟩
    have : (Ss.card : ℝ) ≤ 7 := by exact_mod_cast (by omega : Ss.card ≤ 7)
    nlinarith
  push Not at hcaseB
  -- the main case
  set k := Ss.card with hk
  have hkR : (8 : ℝ) ≤ k := by exact_mod_cast hcaseB
  have hk0 : (0 : ℝ) < k := by linarith
  have hkn : k ≤ n := by simpa using Finset.card_le_univ Ss
  have hMp : 0 < M := by
    by_contra h; push Not at h
    have : M = 0 := le_antisymm h hM0
    rw [this] at hcaseA hfSsum; linarith
  set r := I.f Ss / M with hr
  have hr2 : 2 < r := by rw [hr, lt_div_iff₀ hMp]; linarith
  have hrk : r ≤ k := by rw [hr, div_le_iff₀ hMp]; linarith
  set j := Nat.log 2 ⌊r⌋₊ with hj
  have hfl0 : ⌊r⌋₊ ≠ 0 := by
    have : (1 : ℝ) ≤ r := by linarith
    have h1 : 1 ≤ ⌊r⌋₊ := (Nat.one_le_floor_iff r).mpr this
    omega
  have h2j : (2 : ℝ) ^ j ≤ r := by
    have h1 : 2 ^ j ≤ ⌊r⌋₊ := Nat.pow_log_le_self 2 hfl0
    have h2 : ((2 ^ j : ℕ) : ℝ) ≤ (⌊r⌋₊ : ℝ) := by exact_mod_cast h1
    push_cast at h2
    exact h2.trans (Nat.floor_le (by linarith))
  have h2j1 : r < (2 : ℝ) ^ (j + 1) := by
    have h1 : ⌊r⌋₊ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : ⌊r⌋₊ + 1 ≤ 2 ^ (j + 1) := h1
    have h3 : ((⌊r⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    linarith [Nat.lt_floor_add_one r]
  have hjn : j ≤ Nat.log 2 n := by
    apply Nat.log_mono_right
    have : ⌊r⌋₊ ≤ k := Nat.floor_le_of_le hrk
    omega
  set y := alg6Y I j with hy
  have hyval : y = 2 ^ j * M := by
    rw [hy, alg6Y, maxOn_eq _ _ is his hismax]
  have hyle : y ≤ I.f Ss := by
    rw [hyval]; have := mul_le_mul_of_nonneg_right h2j hM0; rwa [hr, div_mul_cancel₀ _ hMp.ne'] at this
  have hyge : I.f Ss / 2 ≤ y := by
    rw [hyval]
    have := mul_lt_mul_of_pos_right h2j1 hMp
    rw [hr, div_mul_cancel₀ _ hMp.ne', pow_succ] at this
    linarith
  obtain ⟨hT, hU, hUc, hV⟩ := htr.1 k j hcaseB hkn hjn
  set T := tr.T k j
  set U := tr.U k j
  set V := tr.V k j
  set p := alg6Prices I k j with hp
  have hpge1 : ∀ i, I.c i * k / 2 ≤ p i := fun i => le_max_left _ _
  have hpge2 : ∀ i, y / (2 * k) ≤ p i := fun i => le_max_right _ _
  have hp0 : ∀ i, 0 ≤ p i := fun i => le_trans (by have := hI.1.1 i; positivity) (hpge1 i)
  -- marginal bounds inside `Ss`
  have hmarg : ∀ i ∈ Ss, I.c i * k ≤ I.f Ss - I.f (Ss.erase i) := by
    intro i hi
    have h1 := hdrop i hi
    have hm0 : 0 ≤ I.f Ss - I.f (Ss.erase i) := by
      linarith [f_mono I hI (Finset.erase_subset i Ss)]
    have : t * k ≤ 1 := ht
    nlinarith
  -- f(T) ≥ f(Ss)/6
  set A0 := Ss.filter fun i => y / (2 * k) ≤ I.c i * k / 2 with hA0
  set A1 := Ss.filter fun i => ¬ (y / (2 * k) ≤ I.c i * k / 2) with hA1
  have hpT0 : 0 ≤ ∑ i ∈ T, p i := Finset.sum_nonneg fun i _ => hp0 i
  have hT0 : I.f A0 / 2 ≤ I.f T := by
    have h := hT A0
    have hpA0 : ∑ i ∈ A0, p i = ∑ i ∈ A0, I.c i * k / 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [hA0, Finset.mem_filter] at hi
      simp only [hp, alg6Prices]; exact max_eq_left hi.2
    have hcm : ∑ i ∈ A0, I.c i * k / 2 ≤ (1 / 2) * I.f A0 := by
      have := xos_marginals hxos Ss A0 (Finset.filter_subset _ _)
      calc ∑ i ∈ A0, I.c i * k / 2 ≤ ∑ i ∈ A0, (I.f Ss - I.f (Ss.erase i)) / 2 :=
            Finset.sum_le_sum fun i hi => by
              have := hmarg i (Finset.filter_subset _ _ hi); linarith
        _ = (1 / 2) * ∑ i ∈ A0, (I.f Ss - I.f (Ss.erase i)) := by rw [Finset.mul_sum]; congr 1; ext; ring
        _ ≤ (1 / 2) * I.f A0 := by linarith
    linarith
  have hT1 : I.f A1 - I.f Ss / 2 ≤ I.f T := by
    have h := hT A1
    have hpA1 : ∑ i ∈ A1, p i = ∑ _i ∈ A1, y / (2 * k) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [hA1, Finset.mem_filter] at hi
      simp only [hp, alg6Prices]; push Not at hi; exact max_eq_right hi.2.le
    have hcard : (A1.card : ℝ) ≤ k := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ Ss)
    have : ∑ i ∈ A1, p i ≤ y / 2 := by
      rw [hpA1, Finset.sum_const, nsmul_eq_mul]
      calc (A1.card : ℝ) * (y / (2 * k)) ≤ k * (y / (2 * k)) := by
            have hy0 : 0 ≤ y := by linarith
            gcongr
        _ = y / 2 := by field_simp
    linarith
  have hsplit : I.f Ss ≤ I.f A0 + I.f A1 := by
    have := hsub A0 A1
    rw [hA0, hA1, Finset.filter_union_filter_not_eq] at this; exact this
  have hfT : I.f Ss / 6 ≤ I.f T := by linarith
  -- marginals in `T`
  have hmargT : ∀ i ∈ T, p i ≤ I.f T - I.f (T.erase i) := fun i hi => demand_marg I hown hI hT hi
  -- f(U) ≥ f(Ss)/64
  have hfU : I.f Ss / 64 ≤ I.f U := by
    by_cases hTsmall : T.card ≤ k / 8
    · have hUT : U = T := Finset.eq_of_subset_of_card_le hU (by rw [hUc]; omega)
      rw [hUT]; linarith
    · push Not at hTsmall
      have hUcard : U.card = k / 8 := by rw [hUc]; omega
      have h1 := xos_marginals hxos T U hU
      have h2 : ∑ i ∈ U, y / (2 * k) ≤ ∑ i ∈ U, (I.f T - I.f (T.erase i)) :=
        Finset.sum_le_sum fun i hi => (hpge2 i).trans (hmargT i (hU hi))
      rw [Finset.sum_const, nsmul_eq_mul, hUcard] at h2
      have h3 := floor_div8 k hcaseB
      have hy0 : 0 ≤ y := by linarith
      have : (k : ℝ) / 16 * (y / (2 * k)) = y / 32 := by field_simp; ring
      have h4 : (k : ℝ) / 16 * (y / (2 * k)) ≤ ((k / 8 : ℕ) : ℝ) * (y / (2 * k)) := by gcongr
      linarith
  -- f(V) ≥ f(U)/2
  have hVU := demandV_subset I hown hI U k hV
  have hfV : I.f U / 2 ≤ I.f V := by
    have h := hV U
    have hpV0 : 0 ≤ ∑ i ∈ V, alg6PricesV U I k i := by
      apply Finset.sum_nonneg; intro i hi
      simp only [alg6PricesV, if_pos (hVU hi)]; have := hI.1.1 i; positivity
    have hpU : ∑ i ∈ U, alg6PricesV U I k i ≤ (1 / 2) * I.f U := by
      have h1 := xos_marginals hxos T U hU
      calc ∑ i ∈ U, alg6PricesV U I k i = ∑ i ∈ U, I.c i * k / 4 :=
            Finset.sum_congr rfl fun i hi => by simp [alg6PricesV, hi]
        _ ≤ ∑ i ∈ U, (I.f T - I.f (T.erase i)) / 2 := Finset.sum_le_sum fun i hi => by
              have := (hpge1 i).trans (hmargT i (hU hi)); linarith
        _ = (1 / 2) * ∑ i ∈ U, (I.f T - I.f (T.erase i)) := by
              rw [Finset.mul_sum]; congr 1; ext; ring
        _ ≤ (1 / 2) * I.f U := by linarith
    linarith
  -- the candidate of iteration `(k, j)`
  have hcand3 : (alphaEq (4 / (k : ℝ)) V, V) ∈ tr.candidates I :=
    Or.inr (Or.inr ⟨k, j, hcaseB, hkn, hjn, rfl⟩)
  refine ⟨_, hcand3, ?_⟩
  refine le_trans ?_ (phi_ge_util I φ hφ _ (hgood _ hcand3).2.1 _)
  rw [Instance.principalUtil, sum_alphaEq]
  have hVcard : (V.card : ℝ) ≤ k / 8 := by
    have h1 : V.card ≤ k / 8 := (Finset.card_le_card hVU).trans (hUc ▸ min_le_right _ _)
    exact (Nat.cast_le.mpr h1).trans Nat.cast_div_le
  have hfV0 := f_nonneg I hI V
  have : (V.card : ℝ) * (4 / k) ≤ 1 / 2 := by
    calc (V.card : ℝ) * (4 / k) ≤ k / 8 * (4 / k) := by gcongr
      _ = 1 / 2 := by field_simp; ring
  nlinarith


end EPD2

open EqualPay EPD2 in
theorem solution {n : ℕ} (I : Instance n n) (hown : I.owner = id) (hI : I.IsValid) (hxos : IsXOS I.f)
    (φ : (Fin n → ℝ) → Finset (Fin n) → ℝ) (hφ : I.IsBESTOn φ) (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (Ss : Finset (Fin n)) (hSA : Ss ⊆ alg6Aprime I) (ht : t ≤ 1 / (Ss.card : ℝ))
    (hds : I.IsDropoutStable (alphaEq t Ss) Ss) (tr : Alg6Trace n) (htr : IsAlg6Run I φ tr) :
    ∃ x ∈ tr.candidates I, IsEqualPay x.1 ∧ IsIRContract x.1 ∧ I.IsNE x.1 x.2 ∧ I.f Ss / 256 ≤ φ x.1 x.2 := by
  have htc : t * Ss.card ≤ 1 := by
    rcases Nat.eq_zero_or_pos Ss.card with h | h
    · rw [h]; simp
    · have hc : (0 : ℝ) < Ss.card := by exact_mod_cast h
      rw [le_div_iff₀ hc] at ht; exact ht
  have hdrop : ∀ i ∈ Ss, I.c i ≤ t * (I.f Ss - I.f (Ss.erase i)) := by
    intro i hi
    have h := hds i
    simp only [alphaEq, if_pos hi] at h
    rw [rest_eq I hown, part_eq_of_mem I hown Ss i hi] at h
    simp only [Instance.cost, Finset.sum_singleton] at h
    nlinarith
  obtain ⟨x, hx, hval⟩ := lemma_D_2_core I hown hI hxos φ hφ t ht₀ Ss hSA htc hdrop tr htr
  have := cand_good I hown hI φ tr htr x hx
  exact ⟨x, hx, this.1, this.2.1, this.2.2, hval⟩
