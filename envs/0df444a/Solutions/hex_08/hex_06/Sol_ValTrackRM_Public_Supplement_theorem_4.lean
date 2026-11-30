-- Prove2me | solution 1 for ValTrackRM.Public.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:49:18.845877+00:00
-- url     : https://prove2.me/submissions/05b9c8e0-85df-40b6-8b57-5cb45301996f

import Mathlib
import Definitions.hex_32.hex_ab.Def_ValTrackRM_Public_Supplement_Stochastic

open ValTrackRM
open ValTrackRM.Public
open ValTrackRM.Public.Supplement
set_option maxHeartbeats 0

theorem solution
    (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (r : ℕ → ℝ)
    (hr0 : r 0 = 0) (hr : ∀ j < m, r j < r (j + 1))
    (sel : (Fin k → Fin (m + 1)) → Fin k) (hsel : isMin sel)
    (ν : ℕ → PMF (Fin (m + 1))) (T : ℕ) :
    stochasticRevenue r k (expKernel r sel ν) ν T = jointA1Revenue r sel ν T ∧
    (∀ V : Fin T → Fin (m + 1),
      expRevenue r sel (List.ofFn V) = opt r k (List.ofFn V) / qSum r m) ∧
    stochasticRevenue r k (expKernel r sel ν) ν T = expectedOpt r k ν T / qSum r m ∧
    cStar r m * expectedOpt r k ν T ≤ stochasticRevenue r k (expKernel r sel ν) ν T := by
      -- strict monotonicity of r on [0, m]
      have hrmono : ∀ a b : ℕ, a < b → b ≤ m → r a < r b := by
        intro a b hab hbm
        induction b with
        | zero => omega
        | succ b ih =>
          rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | h
          · exact lt_trans (ih h (by omega)) (hr b (by omega))
          · subst h; exact hr a (by omega)
      have hrpos : ∀ j : ℕ, 1 ≤ j → j ≤ m → 0 < r j := by
        intro j hj1 hjm
        have := hrmono 0 j (by omega) hjm
        rwa [hr0] at this
      have hrnonneg : ∀ j : ℕ, j ≤ m → 0 ≤ r j := by
        intro j hjm
        rcases Nat.eq_zero_or_pos j with h | h
        · subst h; rw [hr0]
        · exact le_of_lt (hrpos j h hjm)
      have hqj_nonneg : ∀ j : ℕ, 1 ≤ j → j ≤ m → 0 ≤ qj r j := by
        intro j hj1 hjm
        unfold qj
        have h1 := hrpos j hj1 hjm
        have h2 := hrnonneg (j - 1) (by omega)
        have h3 : r (j - 1) < r j := hrmono (j - 1) j (by omega) hjm
        rw [sub_nonneg, div_le_one h1]; exact le_of_lt h3
      have hqj_mul : ∀ j : ℕ, 1 ≤ j → j ≤ m → qj r j * r j = r j - r (j - 1) := by
        intro j hj1 hjm
        unfold qj
        have h1 := hrpos j hj1 hjm
        field_simp
      have hqTot_pos : ∀ ℓ : ℕ, ℓ < m → 0 < qTot r m ℓ := by
        intro ℓ hℓ
        unfold qTot
        have hmpos : 0 < qj r m := by
          unfold qj
          have h1 := hrpos m hm le_rfl
          have h3 : r (m - 1) < r m := hrmono (m - 1) m (by omega) le_rfl
          rw [sub_pos, div_lt_one h1]; exact h3
        calc (0:ℝ) < qj r m := hmpos
          _ ≤ ∑ p ∈ Finset.Ioc ℓ m, qj r p := by
            apply Finset.single_le_sum (f := fun p => qj r p)
            · intro p hp; simp only [Finset.mem_Ioc] at hp; exact hqj_nonneg p (by omega) hp.2
            · simp only [Finset.mem_Ioc]; omega
      have hqSum_eq : qSum r m = qTot r m 0 := by
        unfold qSum qTot
        rfl
      have hqSum_pos : 0 < qSum r m := by rw [hqSum_eq]; exact hqTot_pos 0 (by omega)
      have hlevSnoc : ∀ (V : List (Fin (m + 1))) (v : Fin (m + 1)),
          levels sel (V ++ [v]) = levelStep sel (levels sel V) v := by
        intro V v
        unfold levels
        rw [List.foldl_append]
        rfl
      have hsoldSnoc : ∀ (V : List (Fin (m + 1))) (v : Fin (m + 1)),
          soldLaw r sel (V ++ [v]) = lawStep r sel (levels sel V) v (soldLaw r sel V) := by
        intro V v
        unfold soldLaw
        rw [List.reverse_append]
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
        rw [soldLawRev, List.reverse_reverse]
      -- pushforward of a function through one Algorithm 1 step
      have hG : ∀ (L : Fin k → Fin (m + 1)) (v : Fin (m + 1)) (μ : (Fin k → Bool) → ℝ)
          (φ : (Fin k → Bool) → ℝ),
          ∑ s', lawStep r sel L v μ s' * φ s' =
            ∑ s, μ s * (if s (sel L) = false ∧ ((L (sel L) : ℕ) < m) then
              ∑ p ∈ Finset.Ioc (L (sel L) : ℕ) m, offerProb r m (L (sel L)) p *
                (if r p ≤ r v then φ (Function.update s (sel L) true) else φ s)
              else φ s) := by
        intro L v μ φ
        unfold lawStep
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        split_ifs with hc
        · simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          split_ifs <;> simp
        · simp
      -- Block B: OPT equals the sum of the levels
      have hOpt : ∀ V : List (Fin (m + 1)), opt r k V = ∑ i, r (levels sel V i) := by
        clear hG hsoldSnoc hqSum_pos hqSum_eq hqTot_pos hqj_mul hqj_nonneg
        have hO1 : ∀ x : ℕ, x ≤ m → r x = ∑ j ∈ Finset.Icc 1 m,
            (r j - r (j - 1)) * (if j ≤ x then (1:ℝ) else 0) := by
          intro x
          induction x with
          | zero =>
            intro _
            rw [hr0]; symm
            apply Finset.sum_eq_zero
            intro j hj
            rw [Finset.mem_Icc] at hj
            rw [if_neg (by omega), mul_zero]
          | succ x ih =>
            intro hx
            have hsplit : ∀ j : ℕ, (if j ≤ x + 1 then (1:ℝ) else 0) =
                (if j ≤ x then 1 else 0) + (if x + 1 = j then 1 else 0) := by
              intro j
              by_cases h1 : j ≤ x
              · rw [if_pos (by omega), if_pos h1, if_neg (by omega)]; ring
              · by_cases h2 : x + 1 = j
                · rw [if_pos (by omega), if_neg h1, if_pos h2]; ring
                · rw [if_neg (by omega), if_neg h1, if_neg h2]; ring
            rw [Finset.sum_congr rfl (fun j _ => by rw [hsplit j, mul_add]),
              Finset.sum_add_distrib, ← ih (by omega)]
            simp only [mul_ite, mul_one, mul_zero]
            rw [Finset.sum_ite_eq, if_pos (by rw [Finset.mem_Icc]; omega), Nat.add_sub_cancel]
            ring
        have hSC : ∀ {α : Type} (S : Finset α) (f : α → Fin (m + 1)),
            ∑ t ∈ S, r (f t) = ∑ j ∈ Finset.Icc 1 m,
              (r j - r (j - 1)) * ((S.filter fun t => j ≤ (f t).val).card : ℝ) := by
          intro α S f
          rw [Finset.sum_congr rfl (fun t _ => hO1 (f t).val (by have := (f t).isLt; omega))]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [← Finset.mul_sum, Finset.sum_boole]
        have hCnt : ∀ (V : List (Fin (m + 1))) (j : ℕ),
            (Finset.univ.filter fun t : Fin V.length => j ≤ (V.get t).val).card =
              V.countP (fun x => decide (j ≤ x.val)) := by
          intro V j
          induction V with
          | nil => simp
          | cons a l ih =>
            rw [Finset.card_filter] at ih ⊢
            rw [List.countP_cons, ← ih]
            have hs := Fin.sum_univ_succ (n := l.length)
              (fun i => if j ≤ ((a :: l).get i).val then (1:ℕ) else 0)
            refine hs.trans ?_
            simp only [List.get_cons_zero, List.get_cons_succ]
            by_cases ha : j ≤ a.val
            · simp [ha, add_comm]
            · simp [ha]
        have hInv : ∀ (V : List (Fin (m + 1))) (j : ℕ), 1 ≤ j →
            (Finset.univ.filter fun i => j ≤ (levels sel V i).val).card =
              min k (V.countP (fun x => decide (j ≤ x.val))) := by
          intro V
          induction V using List.reverseRecOn with
          | nil =>
            intro j hj
            have h0 : levels sel ([] : List (Fin (m+1))) = fun _ => 0 := rfl
            rw [h0, Finset.filter_false_of_mem (fun i _ => by simp; omega)]
            simp
          | append_singleton V v ih =>
            intro j hj
            rw [hlevSnoc, List.countP_append]
            have ihj := ih j hj
            unfold levelStep
            have hmin : ∀ i, (levels sel V (sel (levels sel V))).val ≤ (levels sel V i).val :=
              fun i => Fin.le_iff_val_le_val.mp (hsel _ i)
            by_cases hji : j ≤ (levels sel V (sel (levels sel V))).val
            · have hall : ∀ i, j ≤ (levels sel V i).val := fun i => le_trans hji (hmin i)
              have hk1 : (Finset.univ.filter fun i => j ≤ (levels sel V i).val) = Finset.univ :=
                Finset.filter_true_of_mem (fun i _ => hall i)
              have hk2 : (Finset.univ.filter fun i => j ≤ (Function.update (levels sel V)
                  (sel (levels sel V)) (max (levels sel V (sel (levels sel V))) v) i).val) =
                  Finset.univ := by
                apply Finset.filter_true_of_mem
                intro i _
                by_cases h : i = sel (levels sel V)
                · rw [h, Function.update_self]
                  exact le_trans hji (Fin.le_iff_val_le_val.mp (le_max_left _ _))
                · rw [Function.update_of_ne h]; exact hall i
              rw [hk1, Finset.card_univ, Fintype.card_fin] at ihj
              rw [hk2, Finset.card_univ, Fintype.card_fin]
              omega
            · have hE : ∀ (F : Fin k → Fin (m+1)), (Finset.univ.filter fun i => j ≤ (F i).val).card =
                  (if j ≤ (F (sel (levels sel V))).val then 1 else 0) +
                    ∑ i ∈ Finset.univ.erase (sel (levels sel V)), (if j ≤ (F i).val then 1 else 0) := by
                intro F
                rw [Finset.card_filter]
                exact (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
              have herase : ∑ i ∈ Finset.univ.erase (sel (levels sel V)),
                  (if j ≤ (Function.update (levels sel V) (sel (levels sel V))
                    (max (levels sel V (sel (levels sel V))) v) i).val then 1 else 0) =
                  ∑ i ∈ Finset.univ.erase (sel (levels sel V)),
                    (if j ≤ (levels sel V i).val then 1 else 0) := by
                refine Finset.sum_congr rfl (fun i hi => ?_)
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
              have hcardlt : (Finset.univ.filter fun i => j ≤ (levels sel V i).val).card < k := by
                have := Finset.card_lt_card
                  ((Finset.filter_ssubset (p := fun i => j ≤ (levels sel V i).val)).mpr ⟨sel (levels sel V), Finset.mem_univ _, hji⟩)
                simpa using this
              rw [hE (levels sel V), if_neg hji] at ihj hcardlt
              rw [hE, Function.update_self, herase]
              have hmx : (j ≤ (max (levels sel V (sel (levels sel V))) v).val) ↔ j ≤ v.val := by
                constructor
                · intro h
                  rcases le_total (levels sel V (sel (levels sel V))) v with h' | h'
                  · rwa [max_eq_right h'] at h
                  · rw [max_eq_left h'] at h; omega
                · intro h; exact le_trans h (Fin.le_iff_val_le_val.mp (le_max_right _ _))
              have hcv : List.countP (fun x => decide (j ≤ x.val)) [v] = if j ≤ v.val then 1 else 0 := by
                by_cases hv : j ≤ v.val <;> simp [hv]
              rw [hcv]
              by_cases hv : j ≤ v.val
              · rw [if_pos (hmx.mpr hv), if_pos hv]; omega
              · rw [if_neg (fun h => hv (hmx.mp h)), if_neg hv]; omega
        intro V
        have hdnn : ∀ j ∈ Finset.Icc 1 m, 0 ≤ r j - r (j - 1) := by
          intro j hj; rw [Finset.mem_Icc] at hj
          have := hrmono (j-1) j (by omega) hj.2; linarith
        set c : ℕ → ℕ := fun j =>
          (Finset.univ.filter fun t : Fin V.length => j ≤ (V.get t).val).card with hc
        have hLc : ∀ j, 1 ≤ j →
            (Finset.univ.filter fun i => j ≤ (levels sel V i).val).card = min k (c j) := by
          intro j hj; rw [hInv V j hj, hc]; simp only; rw [hCnt]
        have hRHS : ∑ i, r (levels sel V i) =
            ∑ j ∈ Finset.Icc 1 m, (r j - r (j - 1)) * ((min k (c j) : ℕ) : ℝ) := by
          rw [hSC Finset.univ (levels sel V)]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [hLc j (Finset.mem_Icc.mp hj).1]
        unfold opt
        apply le_antisymm
        · apply Finset.sup'_le
          intro S hS
          rw [Finset.mem_filter] at hS
          rw [hSC S V.get, hRHS]
          apply Finset.sum_le_sum
          intro j hj
          apply mul_le_mul_of_nonneg_left _ (hdnn j hj)
          have h1 : (S.filter fun t => j ≤ (V.get t).val).card ≤ S.card := Finset.card_filter_le _ _
          have h2 : (S.filter fun t => j ≤ (V.get t).val).card ≤ c j :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
          exact_mod_cast (le_min (h1.trans hS.2) h2)
        · have hcanti : ∀ a b, a ≤ b → c b ≤ c a := by
            intro a b hab
            apply Finset.card_le_card
            intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; omega
          have hcm : c (m + 1) = 0 := by
            show (Finset.univ.filter fun t : Fin V.length => m + 1 ≤ (V.get t).val).card = 0
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro t _; have := (V.get t).isLt; omega
          have hex : ∃ j, c j < k := ⟨m + 1, by rw [hcm]; omega⟩
          classical
          have hJ : c (Nat.find hex) < k := Nat.find_spec hex
          have hJmin : ∀ j < Nat.find hex, k ≤ c j := fun j hj => not_lt.mp (Nat.find_min hex hj)
          obtain ⟨J, hJdef⟩ : ∃ J, J = Nat.find hex := ⟨_, rfl⟩
          rw [← hJdef] at hJ hJmin
          obtain ⟨E, hE⟩ : ∃ E : Finset (Fin V.length),
              E = Finset.univ.filter fun t : Fin V.length => (V.get t).val + 1 = J := ⟨_, rfl⟩
          obtain ⟨A, hA⟩ : ∃ A : Finset (Fin V.length),
              A = Finset.univ.filter fun t : Fin V.length => J ≤ (V.get t).val := ⟨_, rfl⟩
          obtain ⟨Tt, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (min_le_right (k - c J) E.card)
          have hTmem : ∀ t ∈ Tt, (V.get t).val + 1 = J := by
            intro t ht; have := hTsub ht; rw [hE, Finset.mem_filter] at this; exact this.2
          have hdisj : Disjoint A Tt := by
            rw [Finset.disjoint_left]; intro t htA htT
            have h1 := hTmem t htT; rw [hA, Finset.mem_filter] at htA; omega
          have hAcard : A.card = c J := by rw [hA]
          have hScard : (A ∪ Tt).card = c J + min (k - c J) E.card := by
            rw [Finset.card_union_of_disjoint hdisj, hAcard, hTcard]
          have hSle : (A ∪ Tt).card ≤ k := by rw [hScard]; omega
          apply Finset.le_sup'_of_le _ (b := A ∪ Tt)
            (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hSle⟩)
          rw [hSC (A ∪ Tt) V.get, hRHS]
          apply le_of_eq
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [Finset.mem_Icc] at hj
          suffices hh : ((A ∪ Tt).filter fun t => j ≤ (V.get t).val).card = min k (c j) by
            rw [hh]
          by_cases hjJ : J ≤ j
          · have : (A ∪ Tt).filter (fun t => j ≤ (V.get t).val) =
                Finset.univ.filter (fun t => j ≤ (V.get t).val) := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, hA]
              constructor
              · rintro ⟨_, h⟩; exact h
              · intro h; exact ⟨Or.inl (by omega), h⟩
            rw [this]
            have := hcanti J j hjJ
            show c j = min k (c j)
            omega
          · have : (A ∪ Tt).filter (fun t => j ≤ (V.get t).val) = A ∪ Tt := by
              apply Finset.filter_true_of_mem
              intro t ht
              rcases Finset.mem_union.mp ht with h | h
              · rw [hA, Finset.mem_filter] at h; omega
              · have := hTmem t h; omega
            rw [this, hScard]
            have hJ1 : k ≤ c (J - 1) := hJmin (J - 1) (by omega)
            have hEb : c (J - 1) ≤ c J + E.card := by
              have hsub : (Finset.univ.filter fun t : Fin V.length => J - 1 ≤ (V.get t).val) ⊆ A ∪ E := by
                intro t ht
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hA, hE] at ht ⊢
                omega
              rw [← hAcard]
              exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have := hJmin j (by omega)
            omega
      -- Block A: expected revenue is the level sum over q
      have hExp : ∀ V : List (Fin (m + 1)), expRevenue r sel V = (∑ i, r (levels sel V i)) / qSum r m := by
        have hsumOffer : ∀ ℓ : ℕ, ℓ < m → ∑ p ∈ Finset.Ioc ℓ m, offerProb r m ℓ p = 1 := by
          intro ℓ hℓ
          unfold offerProb
          rw [← Finset.sum_div]
          exact div_self (ne_of_gt (hqTot_pos ℓ hℓ))
        have hrle : ∀ p v : ℕ, p ≤ m → v ≤ m → (r p ≤ r v ↔ p ≤ v) := by
          intro p v hp hv
          constructor
          · intro h
            by_contra hc
            have := hrmono v p (by omega) hp
            linarith
          · intro h
            rcases Nat.lt_or_eq_of_le h with h' | h'
            · exact le_of_lt (hrmono p v h' hv)
            · rw [h']
        have hU : ∀ (V : List (Fin (m + 1))) (i : Fin k),
            ∑ s, soldLaw r sel V s * (if s i = false then (1:ℝ) else 0) =
              qTot r m (levels sel V i) / qSum r m := by
          intro V
          induction V using List.reverseRecOn with
          | nil =>
            intro i
            simp only [soldLaw, List.reverse_nil, soldLawRev, levels, List.foldl_nil]
            rw [Finset.sum_eq_single (fun _ => false)]
            · simp only [if_true, one_mul, Fin.val_zero]
              rw [← hqSum_eq, div_self (ne_of_gt hqSum_pos)]
            · intro b _ hb; simp [hb]
            · intro h; exact absurd (Finset.mem_univ _) h
          | append_singleton V v ih =>
            intro i
            rw [hsoldSnoc, hlevSnoc]
            have hG' := hG (levels sel V) v (soldLaw r sel V) (fun s => if s i = false then (1:ℝ) else 0)
            rw [hG']
            clear hG'
            by_cases hi : i = sel (levels sel V)
            · subst hi
              simp only [Function.update_self, Bool.true_eq_false, if_false]
              unfold levelStep
              rw [Function.update_self, Fin.coe_max]
              by_cases hℓ : ((levels sel V (sel (levels sel V)) : ℕ) < m)
              · set ℓ := ((levels sel V (sel (levels sel V)) : ℕ)) with hℓdef
                have hA : ∑ p ∈ Finset.Ioc ℓ m, offerProb r m ℓ p * (if r p ≤ r v then (0:ℝ) else 1)
                    = qTot r m (max ℓ (v : ℕ)) / qTot r m ℓ := by
                  unfold offerProb qTot
                  rw [Finset.sum_div]
                  have hfil : Finset.Ioc (max ℓ (v : ℕ)) m = (Finset.Ioc ℓ m).filter (fun p => (v : ℕ) < p) := by
                    ext p; simp only [Finset.mem_Ioc, Finset.mem_filter]; omega
                  rw [hfil, Finset.sum_filter]
                  refine Finset.sum_congr rfl fun p hp => ?_
                  simp only [Finset.mem_Ioc] at hp
                  have := hrle p v hp.2 (by omega)
                  by_cases hpv : (v : ℕ) < p
                  · have : ¬ r p ≤ r v := by rw [this]; omega
                    simp [hpv, this]
                  · have : r p ≤ r v := by rw [this]; omega
                    simp [hpv, this]
                have hcongr : ∀ s : Fin k → Bool,
                    (if s (sel (levels sel V)) = false ∧ ℓ < m then
                      ∑ p ∈ Finset.Ioc ℓ m, offerProb r m ℓ p *
                        (if r p ≤ r v then (0:ℝ) else if s (sel (levels sel V)) = false then 1 else 0)
                      else if s (sel (levels sel V)) = false then 1 else 0) =
                    (if s (sel (levels sel V)) = false then (1:ℝ) else 0) *
                      (qTot r m (max ℓ (v : ℕ)) / qTot r m ℓ) := by
                  intro s
                  by_cases hs : s (sel (levels sel V)) = false
                  · simp only [hs, true_and, hℓ, if_true, one_mul]
                    rw [← hA]
                  · simp [hs]
                simp_rw [hcongr, ← mul_assoc]
                rw [← Finset.sum_mul, ih]
                have h1 := hqTot_pos ℓ hℓ
                field_simp
                exact mul_comm _ _
              · have hℓm : ((levels sel V (sel (levels sel V)) : ℕ)) = m := by
                  have := (levels sel V (sel (levels sel V))).isLt; omega
                have hmax : max ((levels sel V (sel (levels sel V)) : ℕ)) (v : ℕ) =
                    ((levels sel V (sel (levels sel V)) : ℕ)) := by
                  have := v.isLt; omega
                rw [hmax, ← ih]
                refine Finset.sum_congr rfl fun s _ => ?_
                simp [hℓ]
            · have hupd : ∀ s : Fin k → Bool,
                  (if Function.update s (sel (levels sel V)) true i = false then (1:ℝ) else 0) =
                    (if s i = false then (1:ℝ) else 0) := by
                intro s; rw [Function.update_of_ne hi]
              simp only [hupd]
              unfold levelStep
              rw [Function.update_of_ne hi, ← ih i]
              refine Finset.sum_congr rfl fun s _ => ?_
              congr 1
              by_cases hc : s (sel (levels sel V)) = false ∧ ((levels sel V (sel (levels sel V)) : ℕ) < m)
              · rw [if_pos hc]
                simp_rw [ite_self]
                rw [← Finset.sum_mul, hsumOffer _ hc.2, one_mul]
              · rw [if_neg hc]
        have hstep : ∀ (V : List (Fin (m + 1))) (v : Fin (m + 1)),
            stepRev r sel V v = (r (max ((levels sel V (sel (levels sel V)) : ℕ)) (v : ℕ)) -
              r ((levels sel V (sel (levels sel V)) : ℕ))) / qSum r m := by
          have htele : ∀ a b : ℕ, a ≤ b → ∑ p ∈ Finset.Ioc a b, (r p - r (p - 1)) = r b - r a := by
            intro a b hab
            induction b, hab using Nat.le_induction with
            | base => simp
            | succ b hab ih =>
              rw [Finset.sum_Ioc_succ_top hab, ih, Nat.add_sub_cancel]
              ring
          have hC : ∀ ℓ w : ℕ, ℓ < m → w ≤ m →
              ∑ p ∈ Finset.Ioc ℓ m, offerProb r m ℓ p * (if r p ≤ r w then r p else 0) =
                (r (max ℓ w) - r ℓ) / qTot r m ℓ := by
            intro ℓ w hℓ hw
            unfold offerProb
            have h1 : ∀ p ∈ Finset.Ioc ℓ m, qj r p / qTot r m ℓ * (if r p ≤ r w then r p else 0) =
                (if p ≤ w then r p - r (p - 1) else 0) / qTot r m ℓ := by
              intro p hp
              simp only [Finset.mem_Ioc] at hp
              by_cases hpw : p ≤ w
              · have h2 : r p ≤ r w := (hrle p w hp.2 hw).mpr hpw
                rw [if_pos h2, if_pos hpw, ← hqj_mul p (by omega) hp.2]; ring
              · have h2 : ¬ r p ≤ r w := fun h => hpw ((hrle p w hp.2 hw).mp h)
                rw [if_neg h2, if_neg hpw]; simp
            rw [Finset.sum_congr rfl h1, ← Finset.sum_div, ← Finset.sum_filter]
            have hfil : (Finset.Ioc ℓ m).filter (fun p => p ≤ w) = Finset.Ioc ℓ (max ℓ w) := by
              ext p; simp only [Finset.mem_Ioc, Finset.mem_filter]; omega
            rw [hfil, htele ℓ (max ℓ w) (le_max_left _ _)]
          intro V v
          unfold stepRev
          by_cases hℓ : ((levels sel V (sel (levels sel V)) : ℕ) < m)
          · have key : ∀ s : Fin k → Bool, soldLaw r sel V s *
                (if s (sel (levels sel V)) = false ∧ ((levels sel V (sel (levels sel V)) : ℕ) < m) then
                  ∑ p ∈ Finset.Ioc ((levels sel V (sel (levels sel V)) : ℕ)) m,
                    offerProb r m ((levels sel V (sel (levels sel V)) : ℕ)) p *
                      (if r p ≤ r v then r p else 0) else 0) =
                soldLaw r sel V s * (if s (sel (levels sel V)) = false then (1:ℝ) else 0) *
                  ((r (max ((levels sel V (sel (levels sel V)) : ℕ)) (v : ℕ)) -
                    r ((levels sel V (sel (levels sel V)) : ℕ))) /
                    qTot r m ((levels sel V (sel (levels sel V)) : ℕ))) := by
              intro s
              rw [hC _ _ hℓ (by have := v.isLt; omega)]
              by_cases hs : s (sel (levels sel V)) = false
              · simp [hs, hℓ]
              · simp [hs]
            rw [Finset.sum_congr rfl (fun s _ => key s), ← Finset.sum_mul, hU]
            have h1 := hqTot_pos _ hℓ
            have h2 := hqSum_pos
            field_simp
          · have hmax : max ((levels sel V (sel (levels sel V)) : ℕ)) (v : ℕ) =
                ((levels sel V (sel (levels sel V)) : ℕ)) := by
              have := v.isLt; have := (levels sel V (sel (levels sel V))).isLt; omega
            rw [hmax, sub_self, zero_div]
            apply Finset.sum_eq_zero
            intro s _
            simp [hℓ]
        have hrev : ∀ (V : List (Fin (m + 1))) (v : Fin (m + 1)),
            expRevenue r sel (V ++ [v]) = expRevenue r sel V + stepRev r sel V v := by
          intro V v
          unfold expRevenue
          rw [List.length_append, List.length_singleton,
            Finset.sum_Icc_succ_top (by omega : 1 ≤ V.length + 1)]
          congr 1
          · refine Finset.sum_congr rfl fun t ht => ?_
            simp only [Finset.mem_Icc] at ht
            unfold stepRevenue valIdx
            rw [List.take_append_of_le_length (by omega), List.getD_append _ _ _ _ (by omega)]
          · unfold stepRevenue valIdx
            simp
        have hsum : ∀ (V : List (Fin (m + 1))) (v : Fin (m + 1)),
            ∑ i, r (levels sel (V ++ [v]) i) = ∑ i, r (levels sel V i) +
              (r (max ((levels sel V (sel (levels sel V)) : ℕ)) (v : ℕ)) -
                r ((levels sel V (sel (levels sel V)) : ℕ))) := by
          intro V v
          rw [hlevSnoc]
          unfold levelStep
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (sel (levels sel V))),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ (sel (levels sel V)))]
          rw [Function.update_self, Fin.coe_max]
          rw [Finset.sum_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])]
          ring
        intro V
        induction V using List.reverseRecOn with
        | nil => simp [expRevenue, levels, hr0]
        | append_singleton V v ih =>
          rw [hrev, ih, hstep, hsum, add_div]
      have hP2 : ∀ V : Fin T → Fin (m + 1),
          expRevenue r sel (List.ofFn V) = opt r k (List.ofFn V) / qSum r m := by
        intro V; rw [hExp, hOpt]
      -- Block C: the Exp kernel reproduces the joint law
      have hP1 : stochasticRevenue r k (expKernel r sel ν) ν T = jointA1Revenue r sel ν T := by
        clear hP2 hExp hOpt
        have hOP : ∀ ℓ p : ℕ, ℓ < m → p ∈ Finset.Ioc ℓ m → 0 ≤ offerProb r m ℓ p := by
          intro ℓ p hℓ hp
          simp only [Finset.mem_Ioc] at hp
          exact div_nonneg (hqj_nonneg p (by omega) hp.2) (hqTot_pos ℓ hℓ).le
        have hSoldNN : ∀ V s, 0 ≤ soldLaw r sel V s := by
          intro V
          unfold soldLaw
          generalize V.reverse = R
          induction R with
          | nil => intro s; simp only [soldLawRev]; split_ifs <;> norm_num
          | cons j R ih =>
            intro s'
            rw [soldLawRev]
            unfold lawStep
            apply Finset.sum_nonneg
            intro s _
            apply mul_nonneg (ih s)
            by_cases hc : s (sel (levels sel R.reverse)) = false ∧
                ((levels sel R.reverse (sel (levels sel R.reverse)) : ℕ) < m)
            · rw [if_pos hc]
              apply Finset.sum_nonneg
              intro p hp
              apply mul_nonneg (hOP _ p hc.2 hp)
              split_ifs <;> norm_num
            · rw [if_neg hc]
              split_ifs <;> norm_num
        have hWNN : ∀ n (W : Fin n → Fin (m + 1)), 0 ≤ valuationWeight ν W := by
          intro n W
          exact Finset.prod_nonneg fun i _ => ENNReal.toReal_nonneg
        have hν1 : ∀ t, ∑ v : Fin (m + 1), (ν t v).toReal = 1 := by
          intro t
          have h1 := (ν t).tsum_coe
          rw [tsum_fintype] at h1
          rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top _ _), h1, ENNReal.toReal_one]
        have hinvle : ∀ s : Fin k → Bool, inventory s ≤ k := by
          intro s
          unfold inventory
          exact (Finset.card_filter_le _ _).trans (by simp)
        have hinvpos : ∀ (s : Fin k → Bool) (i : Fin k), s i = false → 0 < inventory s := by
          intro s i hi
          unfold inventory
          exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
        have hinvupd : ∀ (s : Fin k → Bool) (i : Fin k), s i = false →
            inventory (Function.update s i true) = inventory s - 1 := by
          intro s i hi
          unfold inventory
          have : (Finset.univ.filter fun j => Function.update s i true j = false) =
              (Finset.univ.filter fun j => s j = false).erase i := by
            ext j
            by_cases hj : j = i
            · subst hj; simp
            · simp [Function.update_of_ne hj, hj]
          rw [this, Finset.card_erase_of_mem (by simp [hi])]
        have hinv0 : ∀ (s : Fin k → Bool) (i : Fin k), inventory s = 0 → s i = true := by
          intro s i hs
          by_contra hc
          have := hinvpos s i (by simpa using hc)
          omega
        have hRI : ∀ (ℓ : ℕ) (f : ℕ → ℝ), ∑ p : Fin (m + 1),
            (if ℓ < p.val + 1 ∧ p.val < m then f (p.val + 1) else 0) = ∑ p ∈ Finset.Ioc ℓ m, f p := by
          intro ℓ f
          rw [Fin.sum_univ_eq_sum_range (fun p => if ℓ < p + 1 ∧ p < m then f (p + 1) else 0),
            ← Finset.sum_filter]
          symm
          apply Finset.sum_nbij' (fun p => p - 1) (fun p => p + 1)
          · intro a ha; simp at ha ⊢; try omega
          · intro a ha; simp at ha ⊢; try omega
          · intro a ha; simp at ha ⊢; try omega
          · intro a ha; simp at ha ⊢; try omega
          · intro a ha; simp only [Finset.mem_Ioc] at ha; congr 1; omega
        have hT1 : ∀ (L : Fin k → Fin (m + 1)) (s : Fin k → Bool) (v : Fin (m + 1)) (b : ℕ),
            ∑ p : Price m, unitPrice r sel L s p *
                (if nextStock r (inventory s) p v = b then (1:ℝ) else 0) =
              (if s (sel L) = false ∧ ((L (sel L) : ℕ) < m) then
                ∑ p ∈ Finset.Ioc (L (sel L) : ℕ) m, offerProb r m (L (sel L)) p *
                  (if r p ≤ r v then (if inventory (Function.update s (sel L) true) = b then (1:ℝ) else 0)
                    else (if inventory s = b then (1:ℝ) else 0))
              else (if inventory s = b then (1:ℝ) else 0)) := by
          intro L s v b
          by_cases h : s (sel L) = false ∧ ((L (sel L) : ℕ) < m)
          · rw [if_pos h, ← hRI]
            refine Finset.sum_congr rfl fun p _ => ?_
            have hpos := hinvpos s _ h.1
            have hupd := hinvupd s _ h.1
            rw [unitPrice, if_pos h]
            by_cases hc : (L (sel L) : ℕ) < p.val + 1 ∧ p.val < m
            · rw [if_pos hc, if_pos hc]
              congr 1
              by_cases hrv : r (p.val + 1) ≤ r v
              · rw [if_pos hrv, hupd]
                simp [nextStock, buys, hpos, hc.2, hrv]
              · rw [if_neg hrv]
                simp [nextStock, buys, hrv]
            · rw [if_neg hc, if_neg hc, zero_mul]
          · rw [if_neg h, Finset.sum_eq_single (Fin.last m)]
            · simp [unitPrice, h, reject, nextStock, buys]
            · intro p _ hp
              have : p.val ≠ m := fun h' => hp (Fin.ext (by simp [h']))
              simp [unitPrice, h, reject, this]
            · simp
        have hT2 : ∀ (L : Fin k → Fin (m + 1)) (s : Fin k → Bool) (v : Fin (m + 1)),
            ∑ p : Price m, unitPrice r sel L s p * payment r (inventory s) p v =
              (if s (sel L) = false ∧ ((L (sel L) : ℕ) < m) then
                ∑ p ∈ Finset.Ioc (L (sel L) : ℕ) m, offerProb r m (L (sel L)) p *
                  (if r p ≤ r v then r p else 0)
              else 0) := by
          intro L s v
          by_cases h : s (sel L) = false ∧ ((L (sel L) : ℕ) < m)
          · rw [if_pos h, ← hRI]
            refine Finset.sum_congr rfl fun p _ => ?_
            have hpos := hinvpos s _ h.1
            rw [unitPrice, if_pos h]
            by_cases hc : (L (sel L) : ℕ) < p.val + 1 ∧ p.val < m
            · rw [if_pos hc, if_pos hc]
              congr 1
              by_cases hrv : r (p.val + 1) ≤ r v
              · rw [if_pos hrv]; simp [payment, buys, hpos, hc.2, hrv]
              · rw [if_neg hrv]; simp [payment, buys, hrv]
            · rw [if_neg hc, if_neg hc, zero_mul]
          · rw [if_neg h]
            apply Finset.sum_eq_zero
            intro p _
            by_cases hp : p.val = m
            · simp [payment, buys, hp]
            · simp [unitPrice, h, reject, hp]
        have hA1snoc : ∀ (V : List (Fin (m + 1))) (v : Fin (m + 1)) (b : ℕ),
            a1Stock r sel (V ++ [v]) b = ∑ s, soldLaw r sel V s *
              ∑ p, unitPrice r sel (levels sel V) s p *
                (if nextStock r (inventory s) p v = b then (1:ℝ) else 0) := by
          intro V v b
          unfold a1Stock
          rw [hsoldSnoc, hG (levels sel V) v (soldLaw r sel V) (fun s => if inventory s = b then (1:ℝ) else 0)]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hT1]
        have hSN : ∀ (n : ℕ) (g : List (Fin (m + 1)) → ℝ),
            ∑ W' : Fin (n + 1) → Fin (m + 1), valuationWeight ν W' * g (List.ofFn W') =
              ∑ W : Fin n → Fin (m + 1), ∑ v, valuationWeight ν W * (ν (n + 1) v).toReal *
                g (List.ofFn W ++ [v]) := by
          intro n g
          rw [← (Fin.snocEquiv (fun _ => Fin (m + 1))).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun W _ => Finset.sum_congr rfl fun v _ => ?_
          congr 1
          · unfold valuationWeight
            rw [Fin.prod_univ_castSucc]
            simp
          · congr 1
            rw [List.ofFn_succ', List.concat_eq_append]
            simp
        have hcol : ∀ (s : Fin k → Bool) (y : ℝ),
            ∑ a : Fin (k + 1), (if inventory s = (a : ℕ) then y else 0) = y := by
          intro s y
          rw [Finset.sum_eq_single (⟨inventory s, Nat.lt_succ_of_le (hinvle s)⟩ : Fin (k + 1))]
          · simp
          · intro a _ ha
            rw [if_neg]
            intro h; apply ha; ext; simp [h]
          · simp
        have hShuf : ∀ (n : ℕ) (c : Fin (m + 1) → ℝ) (h : ℕ → Price m → Fin (m + 1) → ℝ),
            ∑ a : Fin (k + 1), ∑ p : Price m, ∑ v : Fin (m + 1),
                jointA1Price r sel ν n a p * c v * h a p v =
              ∑ W : Fin n → Fin (m + 1), ∑ v, valuationWeight ν W * c v *
                ∑ s, soldLaw r sel (List.ofFn W) s *
                  ∑ p, unitPrice r sel (levels sel (List.ofFn W)) s p * h (inventory s) p v := by
          intro n c h
          have e : ∀ (a : Fin (k + 1)) (p : Price m) (v : Fin (m + 1)),
              jointA1Price r sel ν n a p * c v * h a p v =
                ∑ W : Fin n → Fin (m + 1), ∑ s, (if inventory s = (a : ℕ) then
                  valuationWeight ν W * c v * (soldLaw r sel (List.ofFn W) s *
                    (unitPrice r sel (levels sel (List.ofFn W)) s p * h (inventory s) p v)) else 0) := by
            intro a p v
            unfold jointA1Price a1Joint
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun W _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => ?_
            split_ifs with hs
            · rw [hs]; ring
            · ring
          simp only [e]
          rw [Finset.sum_comm]
          conv_lhs => enter [2, p]; rw [Finset.sum_comm]
          conv_lhs => enter [2, p, 2, v]; rw [Finset.sum_comm]
          conv_lhs => enter [2, p, 2, v, 2, W]; rw [Finset.sum_comm]
          simp only [hcol]
          rw [Finset.sum_comm]
          conv_lhs => enter [2, v]; rw [Finset.sum_comm]
          conv_lhs => enter [2, v, 2, W]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun W _ => Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
        have hJ0 : ∀ n (a : ℕ) (p : Price m), jointA1Stock r sel ν n a = 0 →
            jointA1Price r sel ν n a p = 0 := by
          intro n a p hJ
          have hind : ∀ s : Fin k → Bool, (0:ℝ) ≤ if inventory s = a then 1 else 0 := by
            intro s; split_ifs <;> norm_num
          have hA1NN : ∀ V : List (Fin (m + 1)), 0 ≤ a1Stock r sel V a := fun V =>
            Finset.sum_nonneg fun s _ => mul_nonneg (hSoldNN _ s) (hind s)
          unfold jointA1Stock at hJ
          have hJ' := (Finset.sum_eq_zero_iff_of_nonneg (fun W _ => mul_nonneg (hWNN n W)
            (hA1NN (List.ofFn W)))).mp hJ
          unfold jointA1Price
          apply Finset.sum_eq_zero
          intro W _
          rcases mul_eq_zero.mp (hJ' W (Finset.mem_univ _)) with hw | hA
          · rw [hw, zero_mul]
          · unfold a1Stock at hA
            have hA' := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => mul_nonneg (hSoldNN _ s)
              (hind s))).mp hA
            unfold a1Joint
            rw [Finset.sum_eq_zero, mul_zero]
            intro s _
            have := hA' s (Finset.mem_univ _)
            by_cases hs : inventory s = a
            · simp only [hs, if_true, mul_one] at this; rw [this, zero_mul]
            · rw [if_neg hs, mul_zero]
        have hKey : ∀ n (a : ℕ) (p : Price m),
            stochasticStock r k (expKernel r sel ν) ν n a = jointA1Stock r sel ν n a →
            stochasticStock r k (expKernel r sel ν) ν n a * expKernel r sel ν (n + 1) a p =
              jointA1Price r sel ν n a p := by
          intro n a p hS
          rw [hS]
          unfold expKernel
          simp only [Nat.add_sub_cancel]
          split_ifs with h
          · rcases h with h0 | hJ
            · subst h0
              unfold jointA1Stock jointA1Price
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun W _ => ?_
              unfold a1Stock a1Joint
              rw [mul_assoc, Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun s _ => ?_
              by_cases hs : inventory s = 0
              · rw [if_pos hs, if_pos hs, unitPrice, if_neg]
                · ring
                · intro hc; rw [hinv0 s _ hs] at hc; exact Bool.noConfusion hc.1
              · rw [if_neg hs, if_neg hs]; ring
            · rw [hJ, zero_mul, hJ0 n a p hJ]
          · have hne : jointA1Stock r sel ν n a ≠ 0 := (not_or.mp h).2
            field_simp
        have hStock : ∀ n (b : ℕ), b ≤ k →
            stochasticStock r k (expKernel r sel ν) ν n b = jointA1Stock r sel ν n b := by
          intro n
          induction n with
          | zero =>
            intro b hb
            simp only [stochasticStock, jointA1Stock]
            rw [Fintype.sum_unique]
            simp only [valuationWeight, Finset.univ_eq_empty, Finset.prod_empty, one_mul, List.ofFn_zero,
              a1Stock, soldLaw, List.reverse_nil, soldLawRev]
            simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
            have : inventory (fun _ : Fin k => false) = k := by simp [inventory]
            rw [this]
            by_cases hbk : b = k
            · simp [hbk]
            · rw [if_neg hbk, if_neg (Ne.symm hbk)]
          | succ n ih =>
            intro b hb
            rw [stochasticStock]
            have e1 : ∀ (a : Fin (k + 1)) (p : Price m),
                stochasticStock r k (expKernel r sel ν) ν n a * expKernel r sel ν (n + 1) a p =
                  jointA1Price r sel ν n a p := fun a p => hKey n a p (ih a (by omega))
            simp only [e1]
            have := hShuf n (fun v => (ν (n + 1) v).toReal)
              (fun a p v => if nextStock r a p v = b then (1:ℝ) else 0)
            rw [this]
            unfold jointA1Stock
            rw [hSN n (fun V => a1Stock r sel V b)]
            refine Finset.sum_congr rfl fun W _ => Finset.sum_congr rfl fun v _ => ?_
            rw [hA1snoc]
        have hE5 : ∀ (V : List (Fin (m + 1))) (v : Fin (m + 1)),
            expRevenue r sel (V ++ [v]) = expRevenue r sel V + stepRev r sel V v := by
          intro V v
          unfold expRevenue stepRevenue
          rw [List.length_append, List.length_singleton, Finset.sum_Icc_succ_top (by omega)]
          congr 1
          · refine Finset.sum_congr rfl fun t ht => ?_
            simp only [Finset.mem_Icc] at ht
            unfold valIdx
            rw [List.take_append_of_le_length (by omega), List.getD_append _ _ _ _ (by omega)]
          · unfold valIdx
            simp
        have hR : ∀ n, stochasticRevenue r k (expKernel r sel ν) ν (n + 1) =
            stochasticRevenue r k (expKernel r sel ν) ν n +
              ∑ W : Fin n → Fin (m + 1), ∑ v, valuationWeight ν W * (ν (n + 1) v).toReal *
                stepRev r sel (List.ofFn W) v := by
          intro n
          unfold stochasticRevenue
          rw [Finset.sum_Icc_succ_top (by omega)]
          congr 1
          simp only [Nat.add_sub_cancel]
          have e1 : ∀ (a : Fin (k + 1)) (p : Price m),
              stochasticStock r k (expKernel r sel ν) ν n a * expKernel r sel ν (n + 1) a p =
                jointA1Price r sel ν n a p := fun a p => hKey n a p (hStock n a (by omega))
          simp only [e1]
          have := hShuf n (fun v => (ν (n + 1) v).toReal) (fun a p v => payment r a p v)
          rw [this]
          refine Finset.sum_congr rfl fun W _ => Finset.sum_congr rfl fun v _ => ?_
          congr 1
          unfold stepRev
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hT2]
        have hJR : ∀ n, jointA1Revenue r sel ν (n + 1) = jointA1Revenue r sel ν n +
              ∑ W : Fin n → Fin (m + 1), ∑ v, valuationWeight ν W * (ν (n + 1) v).toReal *
                stepRev r sel (List.ofFn W) v := by
          intro n
          unfold jointA1Revenue
          rw [hSN n (expRevenue r sel)]
          simp only [hE5, mul_add, Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun W _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum, hν1, mul_one]
        clear hcol hShuf hJ0 hKey hStock hT1 hT2 hA1snoc hSN hRI
        induction T with
        | zero =>
          simp [stochasticRevenue, jointA1Revenue, expRevenue, valuationWeight]
        | succ n ih => rw [hR, hJR, ih]
      have hP3 : stochasticRevenue r k (expKernel r sel ν) ν T = expectedOpt r k ν T / qSum r m := by
        rw [hP1]
        unfold jointA1Revenue expectedOpt
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun W _ => ?_
        rw [hP2 W, mul_div_assoc]
      refine ⟨hP1, hP2, hP3, ?_⟩
      rw [hP3]
      unfold cStar
      rw [one_div_mul_eq_div]
