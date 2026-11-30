-- Prove2me | solution 1 for KColoringFaster.ListBootstrap.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:35:21.565237+00:00
-- url     : https://prove2.me/submissions/df4ce8d9-9e1c-457a-b5dd-cce1ec2713ed

import Theorems.hex_80.hex_16.Thm_KColoringFaster_ListBootstrap_lemma_4_1
import Theorems.hex_64.hex_ef.Thm_KColoringFaster_ListBootstrap_theorem_3_5
import Theorems.hex_e5.hex_22.Thm_KColoringFaster_ListBootstrap_corollary_3_8
import Theorems.hex_d6.hex_ab.Thm_KColoringFaster_ListBootstrap_bootstrap_core
import Definitions.hex_64.hex_75.Def_KCF_Sim_E

open Classical

open KColoringFaster.ListBootstrap CongruencyTU KColoringFaster.RAM

theorem outputAfter_zero' (P : Program) (c : ℕ → Bool) (x : List ℤ) :
    outputAfter P noOracle c x 0 = x := by
  unfold outputAfter outputOf
  simp only [run, initState, if_true, Int.toNat_natCast, readBlock]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [if_neg (by omega), List.getD_eq_getElem _ _ (by simpa using h2)]
  congr 1; omega

def I1' : ListInstance := ⟨1, ⊥, fun _ => {0}⟩

theorem I1'_col : ListColorable I1' :=
  ⟨fun _ => 0, fun _ => by simp [I1'], fun u v h => by simp [I1'] at h; exact h.elim⟩

theorem encList_I1'_len : (encList I1').length = 4 := by
  simp [encList, I1', adjBits, encFinset]

theorem expErr_lt_one (c : ℝ) (hc : 0 < c) : expErr c I1'.n < 1 := by
  simp only [expErr, I1']
  have := Real.exp_lt_exp.mpr (show -(c * ((1 : ℕ) : ℝ)) < 0 by simp; linarith)
  rwa [Real.exp_zero] at this

theorem budget_zero_of_nonpos (p : Polynomial ℕ) (x : List ℤ) (T : ℝ) (hT : T ≤ 0) :
    budget p x T = 0 := by
  unfold budget; apply Nat.ceil_eq_zero.mpr
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hT

theorem solution (k : ℕ) (hk : 3 ≤ k) (a : ℝ) (ha : a < 2) :
    ∃ ε : ℝ, 0 < ε ∧
      ((∃ c : ℝ, 0 < c ∧ RandDecides encList ListInstance.n (MaxListLE (k - 1)) ListColorable
          (fun I => a ^ I.n) (expErr c) (expErr c)) →
        RandDecides encList ListInstance.n (MaxListLE k) ListColorable
          (fun I => (2 - ε) ^ I.n) (expErr 1) zeroErr) := by
  obtain ⟨β₀, hβ, Δ₁, CS, hCS, cS, hcS, himp⟩ :=
    lemma_4_1 k (by omega) (max a 1) (le_max_right _ _) (max_lt ha one_lt_two)
  have hTB : ∃ (P : Program) (p q : Polynomial ℕ),
      RandDecidesBy P p q encListQ (fun J => J.I.n) (fun _ => True) (fun J => ListColorable J.I)
        (fun J => (2 : ℝ) ^ (J.I.n - J.supportedQ.card) + (2 : ℝ) ^ (J.I.n - J.supportedR.card))
        (expErr 1) zeroErr := by
    obtain ⟨P, p, q, h1, _⟩ := corollary_3_8
    exact ⟨P, p, q, h1⟩
  obtain ⟨ε, hε, hcore⟩ := bootstrap_core k hk β₀ hβ Δ₁ (max CS 1) (le_max_right _ _)
    (max_lt hCS one_lt_two) cS hcS
    (fun α Δ h1 h2 h3 => theorem_3_5 k (by omega) α Δ h1 h2 h3) hTB
  refine ⟨ε, hε, fun ⟨c, hc, hdec⟩ => hcore ?_⟩
  by_cases ha0 : a ≤ 0
  · exfalso
    obtain ⟨P, p, q, hP⟩ := hdec
    have hI : MaxListLE (k - 1) I1' := fun v => by simp [I1']; omega
    obtain ⟨_, hY, _⟩ := hP I1' hI
    have := hY I1'_col
    rw [budget_zero_of_nonpos p _ _ (by simpa [I1'] using ha0)] at this
    have e0 : coinFrac P (encList I1') 0 (· = [1]) = 0 := by
      unfold coinFrac
      simp only [outputAfter_zero']
      have : encList I1' ≠ [1] := fun h => by
        have := congrArg List.length h; rw [encList_I1'_len] at this; simp at this
      simp [this]
    rw [e0] at this
    linarith [expErr_lt_one c hc]
  push_neg at ha0
  have hyp : ∃ c' : ℝ, 0 < c' ∧ RandDecides encList ListInstance.n (MaxListLE (k - 1))
      ListColorable (fun I => (max a 1) ^ I.n) (expErr c') (expErr c') :=
    ⟨c, hc, hdec.mono (fun _ h => h)
      (fun I _ => pow_le_pow_left₀ ha0.le (le_max_left _ _) _) (fun _ => le_rfl) (fun _ => le_rfl)⟩
  obtain ⟨P, p, q, hP⟩ := himp hyp
  by_cases hC0 : CS ≤ 0
  · exfalso
    have hI : MaxListLE k I1' := fun v => by simp [I1']; omega
    obtain ⟨_, hS⟩ := hP I1' hI
    have hw : IsListColoring I1' (fun _ => 0) :=
      ⟨fun _ => by simp [I1'], fun u v h => by simp [I1'] at h; exact h.elim⟩
    have hbad : badCount k Δ₁ I1' (fun _ => 0) = 0 := by
      unfold badCount
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro v _ hv
      have := hv.1
      simp [IsActive, I1'] at this
      omega
    have := hS _ hw (by rw [hbad]; simp; exact (mul_pos hβ (by simp [I1'])).le)
    rw [budget_zero_of_nonpos p _ _ (by simpa [I1'] using hC0)] at this
    have e0 : coinFrac P (encList I1') 0 (IsColoringOutput I1') = 0 := by
      unfold coinFrac
      simp only [outputAfter_zero']
      have : ¬ IsColoringOutput I1' (encList I1') := by
        rintro ⟨w, _, h⟩
        have := congrArg List.length h
        rw [encList_I1'_len] at this; simp [encColoring, I1'] at this
      simp [this]
    rw [e0] at this
    linarith [expErr_lt_one cS hcS]
  push_neg at hC0
  refine ⟨P, p, q, fun I hI => ?_⟩
  obtain ⟨hR, hS⟩ := hP I hI
  have hB : budget p (encList I) (CS ^ I.n) ≤ budget p (encList I) ((max CS 1) ^ I.n) := by
    unfold budget
    apply Nat.ceil_mono
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ hC0.le (le_max_left _ _) _
  refine ⟨(allRuns_extend P q _ _ _ hB hR (IsColoringOutput I)).1, fun w hw hb => ?_⟩
  rw [(allRuns_extend P q _ _ _ hB hR (IsColoringOutput I)).2]
  exact hS w hw hb
