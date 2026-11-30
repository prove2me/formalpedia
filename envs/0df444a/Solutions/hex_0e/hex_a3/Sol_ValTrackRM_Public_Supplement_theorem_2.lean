-- Prove2me | solution 1 for ValTrackRM.Public.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T08:13:49.482027+00:00
-- url     : https://prove2.me/submissions/c450daa9-cea6-426a-bdd5-770a78f3768a

import Mathlib
import Definitions.hex_41.hex_bd.Def_ValTrackRM_Public_Supplement_Inventory

open ValTrackRM
open ValTrackRM.Public
open ValTrackRM.Public.Supplement
set_option maxHeartbeats 0

theorem solution
    (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (r : ℕ → ℝ)
    (hr0 : r 0 = 0) (hr : ∀ j < m, r j < r (j + 1))
    (sel : (Fin k → Fin (m + 1)) → Fin k) (hsel : isMin sel)
    (V : List (Fin (m + 1))) :
    cStar r m * opt r k V ≤ fixedRevenue r k (primeKernel r sel V) V := by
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
      have hrnn : ∀ p, p ≤ m → 0 ≤ r p := by
        intro p
        induction p with
        | zero => intro _; rw [hr0]
        | succ n ih => intro h; have := hr n (by omega); linarith [ih (by omega)]
      have hqj : ∀ p, 1 ≤ p → p ≤ m → 0 ≤ qj r p := by
        intro p h1 h2
        have hlt : r (p - 1) < r p := by
          have := hr (p - 1) (by omega); rwa [Nat.sub_add_cancel h1] at this
        have hpos : 0 < r p := lt_of_le_of_lt (hrnn (p-1) (by omega)) hlt
        unfold qj
        have : r (p - 1) / r p ≤ 1 := div_le_one_of_le₀ hlt.le hpos.le
        linarith
      have hoff : ∀ ℓ p, ℓ < p → p ≤ m → 0 ≤ offerProb r m ℓ p := by
        intro ℓ p h1 h2
        unfold offerProb
        apply div_nonneg (hqj p (by omega) h2)
        unfold qTot
        apply Finset.sum_nonneg
        intro q hq
        rw [Finset.mem_Ioc] at hq
        exact hqj q (by omega) hq.2
      have hμ : ∀ W : List (Fin (m+1)), ∀ s, 0 ≤ soldLaw r sel W s := by
        intro W
        unfold soldLaw
        generalize W.reverse = R
        induction R with
        | nil => intro s; simp only [soldLawRev]; split_ifs <;> norm_num
        | cons j R ih =>
          intro s'
          dsimp only [soldLawRev, lawStep]
          apply Finset.sum_nonneg
          intro s _
          apply mul_nonneg (ih s)
          split
          · apply Finset.sum_nonneg
            intro p hp
            rw [Finset.mem_Ioc] at hp
            apply mul_nonneg (hoff _ _ hp.1 hp.2)
            split_ifs <;> norm_num
          · split <;> norm_num
      have hinv_le : ∀ s : Fin k → Bool, inventory s ≤ k := by
        intro s; unfold inventory
        calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
          _ = k := by simp
      have hinv_pos : ∀ (s : Fin k → Bool) (i : Fin k), s i = false → 1 ≤ inventory s := by
        intro s i hi; unfold inventory
        apply Finset.card_pos.mpr
        exact ⟨i, by simp [hi]⟩
      have hinv_upd : ∀ (s : Fin k → Bool) (i : Fin k), s i = false →
          inventory (Function.update s i true) = inventory s - 1 := by
        intro s i hi; unfold inventory
        have : Finset.univ.filter (fun j => Function.update s i true j = false)
            = (Finset.univ.filter fun j => s j = false).erase i := by
          ext j; by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        rw [this, Finset.card_erase_of_mem (by simp [hi])]
      have hdecomp : ∀ (W : List (Fin (m+1))) (a : ℕ) (p : Price m),
          a1Stock r sel W a = (∑ s, soldLaw r sel W s *
              if inventory s = a ∧ s (sel (levels sel W)) = true then 1 else 0) +
            (∑ s, soldLaw r sel W s *
              if inventory s = a ∧ s (sel (levels sel W)) = false then 1 else 0) ∧
          a1Joint r sel W a p = (∑ s, soldLaw r sel W s *
              if inventory s = a ∧ s (sel (levels sel W)) = true then 1 else 0) * reject p +
            (∑ s, soldLaw r sel W s *
              if inventory s = a ∧ s (sel (levels sel W)) = false then 1 else 0) *
            (if (levels sel W (sel (levels sel W))).val < m then
              (if (levels sel W (sel (levels sel W))).val < p.val + 1 ∧ p.val < m then
                offerProb r m (levels sel W (sel (levels sel W))).val (p.val+1) else 0)
             else reject p) ∧
          (a = 0 → (∑ s, soldLaw r sel W s *
              if inventory s = a ∧ s (sel (levels sel W)) = false then 1 else 0) = 0) := by
        intro W a p
        refine ⟨?_, ?_, ?_⟩
        · simp only [a1Stock, ← Finset.sum_add_distrib, ← mul_add]
          apply Finset.sum_congr rfl; intro s _; congr 1
          cases h : s (sel (levels sel W)) <;> by_cases ha : inventory s = a <;> simp [ha]
        · simp only [a1Joint, Finset.sum_mul, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro s _
          rw [mul_assoc, mul_assoc, ← mul_add]; congr 1
          unfold unitPrice
          cases h : s (sel (levels sel W)) <;> by_cases ha : inventory s = a <;> simp [h, ha]
        · intro ha; apply Finset.sum_eq_zero; intro s _
          rw [if_neg]; · simp
          rintro ⟨h1, h2⟩; have := hinv_pos s _ h2; omega
      have hP1 : ∀ (t a : ℕ) (p : Price m), a1Stock r sel (V.take (t-1)) a ≠ 0 →
          primeKernel r sel V t a p =
            a1Joint r sel (V.take (t-1)) a p / a1Stock r sel (V.take (t-1)) a := by
        intro t a p hA
        obtain ⟨h1, h2, h3⟩ := hdecomp (V.take (t-1)) a p
        unfold primeKernel soldConditional
        simp only []
        rw [h2, h1]; rw [h1] at hA
        generalize (∑ s, soldLaw r sel (V.take (t-1)) s *
              if inventory s = a ∧ s (sel (levels sel (V.take (t-1)))) = true then 1 else 0) = B at *
        generalize (∑ s, soldLaw r sel (V.take (t-1)) s *
              if inventory s = a ∧ s (sel (levels sel (V.take (t-1)))) = false then 1 else 0) = C at *
        have hℓ := (levels sel (V.take (t-1)) (sel (levels sel (V.take (t-1))))).isLt
        generalize ((levels sel (V.take (t-1)) (sel (levels sel (V.take (t-1))))).val) = ℓ at *
        have hpm := p.isLt
        by_cases ha : a = 0
        · rw [h3 ha] at hA ⊢; simp only [ha, true_or, if_true]; field_simp; ring
        by_cases hl : ℓ = m
        · simp only [hl, or_true, if_true, lt_irrefl, if_false]; field_simp
        have hlm : ℓ < m := by omega
        simp only [ha, hA, hl, false_or, if_false, hlm, if_true]
        unfold reject
        by_cases hp : p.val = m
        · simp only [hp, if_true, lt_irrefl, and_false, if_false]; field_simp; ring
        · simp only [hp, if_false]
          by_cases hq : ℓ < p.val + 1
          · have : p.val < m := by omega
            simp only [hq, this, and_self, if_true]; field_simp; ring
          · simp only [hq, false_and, if_false]; ring
      have hI : ∀ (t a : ℕ) (p : Price m),
          a1Stock r sel (V.take (t-1)) a * primeKernel r sel V t a p =
            a1Joint r sel (V.take (t-1)) a p := by
        intro t a p
        by_cases hA : a1Stock r sel (V.take (t-1)) a = 0
        · rw [hA, zero_mul]
          obtain ⟨h1, h2, h3⟩ := hdecomp (V.take (t-1)) a p
          rw [h2]; rw [h1] at hA
          have hB : 0 ≤ (∑ s, soldLaw r sel (V.take (t-1)) s *
              if inventory s = a ∧ s (sel (levels sel (V.take (t-1)))) = true then 1 else 0) := by
            apply Finset.sum_nonneg; intro s _
            apply mul_nonneg (hμ _ s); split_ifs <;> norm_num
          have hC : 0 ≤ (∑ s, soldLaw r sel (V.take (t-1)) s *
              if inventory s = a ∧ s (sel (levels sel (V.take (t-1)))) = false then 1 else 0) := by
            apply Finset.sum_nonneg; intro s _
            apply mul_nonneg (hμ _ s); split_ifs <;> norm_num
          have hB0 : (∑ s, soldLaw r sel (V.take (t-1)) s *
              if inventory s = a ∧ s (sel (levels sel (V.take (t-1)))) = true then 1 else 0) = 0 := by
            linarith
          have hC0 : (∑ s, soldLaw r sel (V.take (t-1)) s *
              if inventory s = a ∧ s (sel (levels sel (V.take (t-1)))) = false then 1 else 0) = 0 := by
            linarith
          rw [hB0, hC0]; ring
        · rw [hP1 t a p hA]; field_simp
      have hII : ∀ (W : List (Fin (m+1))) (v : Fin (m+1)) (b : ℕ),
          a1Stock r sel (W ++ [v]) b = ∑ a : Fin (k+1), ∑ p : Price m,
            a1Joint r sel W a.val p * if nextStock r a.val p v = b then 1 else 0 := by
        intro W v b
        have hstep : soldLaw r sel (W ++ [v]) = lawStep r sel (levels sel W) v (soldLaw r sel W) := by
          simp [soldLaw, soldLawRev]
        unfold a1Stock a1Joint
        rw [hstep]
        have hrhs : (∑ a : Fin (k+1), ∑ p : Price m, (∑ s, soldLaw r sel W s *
            (if inventory s = a.val then unitPrice r sel (levels sel W) s p else 0)) *
              if nextStock r a.val p v = b then 1 else 0) =
            ∑ s, soldLaw r sel W s * ∑ p : Price m, unitPrice r sel (levels sel W) s p *
              if nextStock r (inventory s) p v = b then 1 else 0 := by
          simp only [Finset.sum_mul]
          calc _ = ∑ a : Fin (k+1), ∑ s, ∑ p : Price m, soldLaw r sel W s *
                (if inventory s = a.val then unitPrice r sel (levels sel W) s p else 0) *
                  (if nextStock r a.val p v = b then 1 else 0) := by
                apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_comm]
            _ = ∑ s, ∑ a : Fin (k+1), ∑ p : Price m, soldLaw r sel W s *
                (if inventory s = a.val then unitPrice r sel (levels sel W) s p else 0) *
                  (if nextStock r a.val p v = b then 1 else 0) := Finset.sum_comm
            _ = _ := by
                apply Finset.sum_congr rfl; intro s _
                rw [Finset.sum_eq_single ⟨inventory s, by have := hinv_le s; omega⟩]
                · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; simp
                · intro c _ hc; apply Finset.sum_eq_zero; intro p _; rw [if_neg]; · simp
                  intro h; apply hc; ext; simp [h]
                · simp
        rw [hrhs]
        dsimp only [lawStep]
        simp only [Finset.sum_mul]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s _
        rw [Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _), ← Finset.mul_sum]
        congr 1
        unfold unitPrice
        set i := sel (levels sel W) with hi
        set ℓ := (levels sel W i).val with hℓ
        by_cases hc : s i = false ∧ ℓ < m
        · simp only [if_pos hc]
          have hsi := hinv_pos s i hc.1
          have hupd := hinv_upd s i hc.1
          trans ∑ q ∈ Finset.Ioc ℓ m, offerProb r m ℓ q * (if r q ≤ r v then
              (if inventory s - 1 = b then (1:ℝ) else 0) else (if inventory s = b then 1 else 0))
          · simp only [Finset.sum_mul]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro q _
            by_cases hq : r q ≤ r v
            · simp only [if_pos hq]
              rw [Finset.sum_eq_single (Function.update s i true)]
              · simp [hupd]
              · intro x _ hx; simp [hx]
              · simp
            · simp only [if_neg hq]
              rw [Finset.sum_eq_single s]
              · simp
              · intro x _ hx; simp [hx]
              · simp
          · have hIoc : Finset.Ioc ℓ m = (Finset.range (m+1)).filter (fun q => ℓ < q) := by
              ext q; simp; omega
            rw [hIoc, Finset.sum_filter, Finset.sum_range_succ']
            rw [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
            simp only [Nat.not_lt_zero, if_false, add_zero, lt_irrefl, and_false, zero_mul]
            simp only [dite_eq_ite, ite_self, add_zero]
            apply Finset.sum_congr rfl; intro x hx; rw [Finset.mem_range] at hx
            rw [dif_pos (show x < m + 1 by omega)]
            simp only [nextStock, buys, hx, and_true, true_and]
            have h0 : 0 < inventory s := hsi
            by_cases hlx : ℓ < x + 1
            · simp only [hlx, if_true]; by_cases hrv : r (x+1) ≤ r v <;> simp [hrv, h0]
            · simp [hlx]
        · simp only [if_neg hc]
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          rw [Finset.sum_eq_single (Fin.last m)]
          · simp [reject, nextStock, buys]
          · intro p _ hp; simp only [reject]; rw [if_neg]; · simp
            intro h; exact hp (Fin.ext (by simp [h]))
          · simp
      have part2 : ∀ t, t ≤ V.length → ∀ b : ℕ,
          fixedStock r k (primeKernel r sel V) V t b = a1Stock r sel (V.take t) b := by
        intro t
        induction t with
        | zero =>
          intro _ b
          simp only [fixedStock, List.take_zero]
          unfold a1Stock soldLaw
          simp only [List.reverse_nil, soldLawRev, ite_mul, one_mul, zero_mul]
          rw [Finset.sum_ite_eq']
          have : inventory (fun _ : Fin k => false) = k := by simp [inventory]
          simp only [Finset.mem_univ, if_true, this, eq_comm]
        | succ n ih =>
          intro hn b
          rw [fixedStock]
          have hv : V.take (n+1) = V.take n ++ [valIdx V (n+1)] := by
            unfold valIdx
            rw [List.take_add_one]
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show n < V.length by omega)]
          rw [hv, hII]
          apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro p _
          rw [ih (by omega) a.val]
          have := hI (n+1) a.val p
          simp only [Nat.add_sub_cancel] at this
          rw [this]
      have hinvpos : ∀ (s : Fin k → Bool) (i : Fin k), s i = false → 0 < inventory s := by
        intro s i hi
        unfold inventory
        exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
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
      have hJpay : ∀ (W : List (Fin (m+1))) (v : Fin (m+1)),
          ∑ a : Fin (k+1), ∑ p : Price m, a1Joint r sel W a.val p * payment r a.val p v =
            stepRev r sel W v := by
        intro W v
        unfold a1Joint stepRev
        simp only [Finset.sum_mul]
        calc _ = ∑ a : Fin (k+1), ∑ s, ∑ p : Price m, soldLaw r sel W s *
              (if inventory s = a.val then unitPrice r sel (levels sel W) s p else 0) *
                payment r a.val p v := by
              apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_comm]
          _ = ∑ s, ∑ a : Fin (k+1), ∑ p : Price m, soldLaw r sel W s *
              (if inventory s = a.val then unitPrice r sel (levels sel W) s p else 0) *
                payment r a.val p v := Finset.sum_comm
          _ = ∑ s, soldLaw r sel W s * ∑ p : Price m, unitPrice r sel (levels sel W) s p *
                payment r (inventory s) p v := by
              apply Finset.sum_congr rfl; intro s _
              rw [Finset.sum_eq_single ⟨inventory s, by have := hinv_le s; omega⟩]
              · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; simp [mul_assoc]
              · intro c _ hc; apply Finset.sum_eq_zero; intro p _; rw [if_neg]; · simp
                intro h; apply hc; ext; simp [h]
              · simp
          _ = _ := by
              apply Finset.sum_congr rfl; intro s _
              rw [hT2]
      have hFix : fixedRevenue r k (primeKernel r sel V) V = expRevenue r sel V := by
        unfold fixedRevenue expRevenue stepRevenue
        apply Finset.sum_congr rfl
        intro t ht
        simp only [Finset.mem_Icc] at ht
        rw [← hJpay]
        apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro p _
        rw [part2 (t-1) (by omega) a.val, hI t a.val p]
      rw [hFix, hExp, hOpt]
      unfold cStar
      rw [one_div_mul_eq_div]
