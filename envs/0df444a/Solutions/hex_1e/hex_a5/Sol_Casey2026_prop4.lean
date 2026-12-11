-- Prove2me | solution 1 for Casey2026.prop4
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:32:33.630722+00:00
-- url     : https://prove2.me/submissions/fc8db211-f16c-4f36-b7d8-57cde46cdb3b

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib

set_option autoImplicit false

open Casey2026 Finset

theorem solution {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] (E : Election V C) (W : Finset C)
    (hclone : ∀ c ∈ W, ∃ c' ∉ W, ∀ i, c' ∈ E.approves i ↔ c ∈ E.approves i) :
    EJRPlus E W ↔ FJRPlus E W := by
  classical
  -- helper: maxPay ≥ 0
  have hmaxnn : ∀ (P : PaymentSystem V C) (i : V), 0 ≤ maxPay P W i := by
    intro P i
    revert hclone
    unfold maxPay
    induction W using Finset.induction with
    | empty => intro _; simp
    | insert c s hc ih =>
        intro hcl
        rw [Finset.fold_insert hc]
        refine le_trans (ih ?_) (le_max_right _ _)
        intro c' hc'
        obtain ⟨cp, hcp1, hcp2⟩ := hcl c' (Finset.mem_insert_of_mem hc')
        exact ⟨cp, fun h => hcp1 (Finset.mem_insert_of_mem h), hcp2⟩
  -- helper: Supports of uniformLevel (adapted from lane142 lemma1, own file)
  have hsuppU : ∀ {ℓ : ℕ} (hℓ : 1 ≤ ℓ), Supports E (uniformLevel E W ℓ) W := by
    intro ℓ hℓ
    have hℓQ : (0 : ℚ) < ℓ := by exact_mod_cast hℓ
    have hpayU : ∀ (i : V) (c : C), (uniformLevel E W ℓ).pay i c =
        if sat E W i < ℓ ∧ c ∈ E.approves i ∩ W then 1 / (ℓ : ℚ) else 0 := fun i c => rfl
    have hremU : ∀ i : V, (uniformLevel E W ℓ).rem i =
        if sat E W i < ℓ then ((ℓ : ℚ) - sat E W i) / ℓ else 1 := fun i => rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c
      rw [hpayU]; split_ifs
      · exact div_nonneg zero_le_one hℓQ.le
      · exact le_rfl
    · intro i
      rw [hremU]; split_ifs
      · apply div_nonneg _ hℓQ.le
        have hle : (sat E W i : ℚ) ≤ ℓ := by
          by_cases h : sat E W i < ℓ
          · exact_mod_cast le_of_lt h
          · have h2 : ℓ ≤ sat E W i := Nat.le_of_not_lt h
            have h3 : (ℓ : ℚ) ≤ sat E W i := by exact_mod_cast h2
            linarith
        linarith
      · exact zero_le_one
    · intro i
      apply Finset.sum_eq_zero
      intro c hc
      rw [Finset.mem_filter] at hc
      rw [hpayU, if_neg]
      rintro ⟨-, hmem⟩
      exact hc.2 (Finset.mem_inter.mp hmem).1
    · intro i
      by_cases hi : sat E W i < ℓ
      · rw [hremU, if_pos hi]
        have hstep : (∑ c, (uniformLevel E W ℓ).pay i c) =
            ∑ c, (if sat E W i < ℓ ∧ c ∈ E.approves i ∩ W then 1 / (ℓ : ℚ) else 0) :=
          Finset.sum_congr rfl (fun c _ => hpayU i c)
        rw [hstep, ← Finset.sum_filter]
        have h2 : Finset.univ.filter (fun c => sat E W i < ℓ ∧ c ∈ E.approves i ∩ W) =
            E.approves i ∩ W := by ext c; simp [hi]
        rw [h2, Finset.sum_const, nsmul_eq_mul]
        have hsat : (sat E W i : ℚ) * (1 / (ℓ : ℚ)) + ((ℓ : ℚ) - sat E W i) / ℓ = 1 := by
          field_simp; ring
        have hcard : ((E.approves i ∩ W).card : ℚ) = (sat E W i : ℚ) := rfl
        rw [hcard]; linarith [hsat]
      · rw [hremU, if_neg hi]
        have hz : (∑ c, (uniformLevel E W ℓ).pay i c) = 0 := by
          apply Finset.sum_eq_zero
          intro c _; rw [hpayU, if_neg]; rintro ⟨h, -⟩; exact hi h
        rw [hz]; norm_num
    · intro c hc
      apply Finset.sum_eq_zero
      intro i _
      rw [hpayU, if_neg]
      rintro ⟨-, hmem⟩
      exact hc (Finset.mem_inter.mp hmem).2
  -- helper: devPot of uniformLevel on levelSet is 1/ℓ
  have hpotU : ∀ {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (i : V), sat E W i < ℓ →
      devPot E (uniformLevel E W ℓ) W i ℓ = 1 / (ℓ : ℚ) := by
    intro ℓ hℓ i hi
    have hℓQ : (0 : ℚ) < ℓ := by exact_mod_cast hℓ
    have hpayU : ∀ (j : V) (c : C), (uniformLevel E W ℓ).pay j c =
        if sat E W j < ℓ ∧ c ∈ E.approves j ∩ W then 1 / (ℓ : ℚ) else 0 := fun j c => rfl
    have hremU : ∀ j : V, (uniformLevel E W ℓ).rem j =
        if sat E W j < ℓ then ((ℓ : ℚ) - sat E W j) / ℓ else 1 := fun j => rfl
    have hmaxU : maxPay (uniformLevel E W ℓ) W i ≤ 1 / (ℓ : ℚ) := by
      unfold maxPay
      rw [Finset.fold_max_le]
      refine ⟨div_nonneg zero_le_one hℓQ.le, ?_⟩
      intro c _hc
      rw [hpayU]; split_ifs <;> [exact le_rfl; exact div_nonneg zero_le_one hℓQ.le]
    unfold devPot
    rw [hremU, if_pos hi]
    have hdiff : ((ℓ : ℚ) - sat E W i) ≠ 0 := by
      have hlt : (sat E W i : ℚ) < ℓ := by exact_mod_cast hi
      exact sub_ne_zero.mpr (ne_of_gt hlt)
    have hratio : (((ℓ : ℚ) - sat E W i) / ℓ) / ((ℓ : ℚ) - sat E W i) = 1 / (ℓ : ℚ) := by field_simp
    rw [hratio]
    exact max_eq_left hmaxU
  -- helper: devPower of uniformLevel = (count)/ℓ
  have hdevU : ∀ {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (c : C),
      devPower E (uniformLevel E W ℓ) W ℓ c =
        ((approversIn E (levelSet E W ℓ) c).card : ℚ) / (ℓ : ℚ) := by
    intro ℓ hℓ c
    unfold devPower
    have hmem : ∀ i ∈ approversIn E (levelSet E W ℓ) c, sat E W i < ℓ := by
      intro i hi
      unfold approversIn levelSet at hi
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    rw [Finset.sum_congr rfl (g := fun _i => (1 : ℚ) / (ℓ : ℚ)) (fun i hi => hpotU hℓ i (hmem i hi))]
    rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_comm]; ring
  -- helper: any supporting P has devPot ≥ 1/ℓ on levelSet (lane142 lemma1 argument, adapted)
  have hmin : ∀ {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (P : PaymentSystem V C), Supports E P W →
      ∀ i ∈ levelSet E W ℓ, (1 : ℚ) / (ℓ : ℚ) ≤ devPot E P W i ℓ := by
    intro ℓ hℓ P hP i hiL
    have hℓQ : (0 : ℚ) < ℓ := by exact_mod_cast hℓ
    have hi : sat E W i < ℓ := by
      unfold levelSet at hiL
      exact (Finset.mem_filter.mp hiL).2
    obtain ⟨hpaynn, hremnn, hunapp, htot, hlose⟩ := hP
    unfold devPot
    set D := max (P.rem i / ((ℓ : ℚ) - sat E W i)) (maxPay P W i) with hD
    have hremle : P.rem i / ((ℓ : ℚ) - sat E W i) ≤ D := le_max_left _ _
    have hpayle : ∀ c ∈ W, P.pay i c ≤ D := by
      intro c hc
      have h1 : P.pay i c ≤ maxPay P W i := by
        unfold maxPay
        rw [Finset.le_fold_max]
        exact Or.inr ⟨c, hc, le_refl _⟩
      exact le_trans h1 (le_max_right _ _)
    have hpay0 : ∀ c : C, c ∉ E.approves i ∩ W → P.pay i c = 0 := by
      intro c hc
      by_cases hcA : c ∈ E.approves i
      · have hcW : c ∉ W := by
          intro hmem
          exact hc (Finset.mem_inter.mpr ⟨hcA, hmem⟩)
        have hsum0 := hlose c hcW
        exact (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
          (f := fun j => P.pay j c) (by intro j _; exact hpaynn j c)).mp hsum0 i (Finset.mem_univ i)
      · have hsum0 := hunapp i
        have hmem : c ∈ Finset.univ.filter (fun c => c ∉ E.approves i) := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ c, hcA⟩
        exact (Finset.sum_eq_zero_iff_of_nonneg
          (s := Finset.univ.filter (fun c => c ∉ E.approves i))
          (f := fun c => P.pay i c) (by intro c _; exact hpaynn i c)).mp hsum0 c hmem
    have hsumW : (∑ c, P.pay i c) = ∑ c ∈ E.approves i ∩ W, P.pay i c := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro c _ hc
      exact hpay0 c hc
    have hsumle : (∑ c ∈ E.approves i ∩ W, P.pay i c) ≤ (sat E W i : ℚ) * D := by
      have hle : (∑ c ∈ E.approves i ∩ W, P.pay i c) ≤
          ∑ _c ∈ E.approves i ∩ W, D := by
        apply Finset.sum_le_sum
        intro c hc
        exact hpayle c (Finset.mem_inter.mp hc).2
      refine le_trans hle (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      rfl
    have hdiffpos : (0 : ℚ) < (ℓ : ℚ) - sat E W i := by
      have hlt : (sat E W i : ℚ) < ℓ := by exact_mod_cast hi
      linarith
    have hrembound : P.rem i ≤ ((ℓ : ℚ) - sat E W i) * D := by
      have hle := (div_le_iff₀ hdiffpos).mp hremle
      linarith [hle]
    have hone : (1 : ℚ) ≤ (ℓ : ℚ) * D := by
      have ht := htot i
      rw [hsumW] at ht
      have hle1 : P.rem i + (∑ c ∈ E.approves i ∩ W, P.pay i c) ≤
          ((ℓ : ℚ) - sat E W i) * D + (sat E W i : ℚ) * D :=
        add_le_add hrembound hsumle
      rw [ht] at hle1
      linarith [hle1]
    rw [div_le_iff₀ hℓQ]
    linarith [hone]
  constructor
  · -- (→) EJRPlus → FJRPlus with witness uniformLevel
    intro hE ℓ h1 hk
    have hℓQ : (0 : ℚ) < ℓ := by exact_mod_cast h1
    have hℓne : (ℓ : ℚ) ≠ 0 := ne_of_gt hℓQ
    have hpayU : ∀ (i : V) (c : C), (uniformLevel E W ℓ).pay i c =
        if sat E W i < ℓ ∧ c ∈ E.approves i ∩ W then 1 / (ℓ : ℚ) else 0 := fun i c => rfl
    -- uniform deviation bound from EJRPlus
    have hdevlt : ∀ c ∉ W, devPower E (uniformLevel E W ℓ) W ℓ c < quota E := by
      intro c hcW
      rw [hdevU h1]
      by_contra hcon
      push_neg at hcon
      -- hcon : quota E ≤ card / ℓ
      have hcard : (ℓ : ℚ) * quota E ≤ ((approversIn E (levelSet E W ℓ) c).card : ℚ) := by
        have h2 := mul_le_mul_of_nonneg_left hcon hℓQ.le
        rw [mul_div_cancel₀ _ hℓne] at h2
        exact h2
      apply hE ℓ h1 hk (approversIn E (levelSet E W ℓ) c)
      refine ⟨hcard, ?_, c, hcW, ?_⟩
      · intro i hi
        unfold approversIn levelSet at hi
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      · intro i hi
        unfold approversIn at hi
        exact (Finset.mem_filter.mp hi).2
    refine ⟨uniformLevel E W ℓ, hsuppU h1, ?_, hdevlt⟩
    -- Capped via clones
    intro c hcW
    obtain ⟨cp, hcpW, hcp⟩ := hclone c hcW
    have hsetEq : approversIn E (levelSet E W ℓ) c = approversIn E (levelSet E W ℓ) cp := by
      ext i
      unfold approversIn
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1i, hcapp⟩
        exact ⟨h1i, (hcp i).mpr hcapp⟩
      · rintro ⟨h1i, hcpapp⟩
        exact ⟨h1i, (hcp i).mp hcpapp⟩
    have hsumEq : (∑ i ∈ approversIn E Finset.univ c, (uniformLevel E W ℓ).pay i c) =
        devPower E (uniformLevel E W ℓ) W ℓ cp := by
      rw [hdevU h1, ← hsetEq]
      -- capped sum = sum over level approvers of 1/ℓ
      have hsub : approversIn E (levelSet E W ℓ) c ⊆ approversIn E Finset.univ c := by
        intro i hi
        unfold approversIn at hi ⊢
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ i, hi.2⟩
      rw [← Finset.sum_subset hsub (fun i hiU hiNot => ?_)]
      · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℚ) / (ℓ : ℚ)) ?_]
        · rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_comm]; ring
        · intro i hi
          unfold approversIn levelSet at hi
          rw [Finset.mem_filter, Finset.mem_filter] at hi
          obtain ⟨⟨_, hslt⟩, hcapp⟩ := hi
          rw [hpayU, if_pos ⟨hslt, Finset.mem_inter.mpr ⟨hcapp, hcW⟩⟩]
      · -- pay = 0 outside levelSet approvers: either sat ≥ ℓ, or not approver (then not in univ-approvers either, but i is in univ-approvers by scope of sum_subset? actually i ∈ univ-approvers \ level-approvers)
        have hiSat : ¬ sat E W i < ℓ := by
          intro hslt
          apply hiNot
          unfold approversIn levelSet
          rw [Finset.mem_filter, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ i, hslt⟩, ?_⟩
          unfold approversIn at hiU
          rw [Finset.mem_filter] at hiU
          exact hiU.2
        rw [hpayU, if_neg]
        rintro ⟨hslt, -⟩
        exact hiSat hslt
    rw [hsumEq]
    exact le_of_lt (hdevlt cp hcpW)
  · -- (←) FJRPlus → EJRPlus
    intro hF ℓ h1 hk S hdev
    obtain ⟨hcard, hsat, c, hcW, hmem⟩ := hdev
    obtain ⟨P, hPsupp, _, hPdev⟩ := hF ℓ h1 hk
    have hℓQ : (0 : ℚ) < ℓ := by exact_mod_cast h1
    have hℓne : (ℓ : ℚ) ≠ 0 := ne_of_gt hℓQ
    have hSsub : S ⊆ approversIn E (levelSet E W ℓ) c := by
      intro i hi
      unfold approversIn levelSet
      rw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ i, hsat i hi⟩, hmem i hi⟩
    have hsumge : (S.card : ℚ) / (ℓ : ℚ) ≤ devPower E P W ℓ c := by
      unfold devPower
      have h1sum : (∑ _i ∈ S, (1 : ℚ) / (ℓ : ℚ)) ≤
          ∑ i ∈ approversIn E (levelSet E W ℓ) c, devPot E P W i ℓ := by
        apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hSsub ?_)
        · apply Finset.sum_le_sum
          intro i hi
          exact hmin h1 P hPsupp i (by
            unfold levelSet
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ i, hsat i hi⟩)
        · intro i _ _
          unfold devPot
          exact le_trans (hmaxnn P i) (le_max_right _ _)
      have h2 : (∑ _i ∈ S, (1 : ℚ) / (ℓ : ℚ)) = (S.card : ℚ) / (ℓ : ℚ) := by
        rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_comm]; ring
      rw [h2] at h1sum
      exact h1sum
    have hge : quota E ≤ devPower E P W ℓ c := by
      have h2 := mul_le_mul_of_nonneg_left hsumge hℓQ.le
      rw [mul_div_cancel₀ _ hℓne] at h2
      exact le_trans (by
        have hc2 : (ℓ : ℚ) * quota E ≤ (S.card : ℚ) := hcard
        exact (le_div_iff₀ hℓQ).mpr (by linarith [hc2])) hsumge
    exact absurd (hPdev c hcW) (not_lt.mpr hge)
