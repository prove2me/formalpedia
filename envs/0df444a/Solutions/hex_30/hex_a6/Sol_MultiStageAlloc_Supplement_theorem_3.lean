-- Prove2me | solution 1 for MultiStageAlloc.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:11:07.164358+00:00
-- url     : https://prove2.me/submissions/3e3c5af4-2dd4-4cc6-aa4b-e33567493433

import Mathlib
import Definitions.hex_55.hex_df.Def_MultiStageAlloc_OfflineLP
import Definitions.hex_ff.hex_f3.Def_MultiStageAlloc_Supplement_MatchingAlgorithm

open MultiStageAlloc
open MultiStageAlloc.Supplement

/-- **Theorem 3 (Tight Upper-bound for Multi-stage Matching).** Feng & Niazadeh, *Batching and
Optimal Multi-stage Bipartite Allocations*, arXiv:2211.16581v1, p.30. No multi-stage fractional
matching algorithm can achieve a competitive ratio better than `Γ(K) = 1 - (1 - 1/K)^K` in the
`K`-stage (unweighted) matching problem: for every `K ≥ 1` and every (possibly randomized)
`K`-stage fractional matching algorithm, there is an unweighted instance (all weights and
capacities `1`) with every batch nonempty and `OPT(I) > 0` on which the algorithm's expected total
weight is at most `Γ(K) · OPT(I)`. Hence no such algorithm is `α`-competitive for any `α > Γ(K)`.

**Formalization Note.** `OPT` is the fractional offline LP value of the base mission. A randomized
algorithm is a probability measure over deterministic non-anticipating algorithms (`RandomizedAlgorithm`);
a Dirac measure gives the deterministic case, and integral algorithms are a special case of fractional
ones. The witness has `OPT(I) > 0`, so the ratio of Definition 1 is defined on it. -/
theorem solution (K : ℕ) (hK : 1 ≤ K) {Ω : Type*} [MeasurableSpace Ω]
    (R : RandomizedAlgorithm K Ω) :
    ∃ (n m : ℕ) (I : Instance (Fin n) (Fin m) K),
      (∀ j, I.w j = 1) ∧ (∀ j, I.cap j = 1) ∧
      (∀ k ∈ Finset.Icc 1 K, ∃ i, I.batch i = k) ∧
      0 < OPT I ∧ expectedALG R I ≤ gammaK K * OPT I := by
        classical
        have : NeZero K := ⟨by omega⟩
        have hKpos : (0:ℝ) < K := by exact_mod_cast hK
        obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 - 1 / (K:ℝ) := ⟨_, rfl⟩
        have hKq : (K:ℝ) * q = (K:ℝ) - 1 := by rw [hq]; field_simp
        have hq0 : 0 ≤ q := by
          rw [hq, sub_nonneg, div_le_one hKpos]; exact_mod_cast hK
        have hq1 : q ≤ 1 := by
          rw [hq]; have : 0 ≤ 1/(K:ℝ) := by positivity
          linarith
        have hgam : gammaK K = 1 - q ^ K := by rw [hq]; rfl
        obtain ⟨mem, hmem⟩ : ∃ mem : ℕ → (Fin (K-1) → Fin K) → (Fin (K-1) → Fin K) → Prop,
            ∀ t r c, mem t r c ↔ ∀ l : Fin (K-1), l.val + 1 < t → c l ≠ r l :=
          ⟨_, fun _ _ _ => Iff.rfl⟩
        have hMI : ∀ t r c (p : Fin (K-1)) b, t ≤ p.val + 1 →
            (mem t (Function.update r p b) c ↔ mem t r c) := by
          intro t r c p b ht
          rw [hmem, hmem]
          apply forall_congr'; intro l
          apply imp_congr_right; intro hl
          have : l ≠ p := by intro h; subst h; omega
          rw [Function.update_of_ne this]
        have hMS : ∀ t r c (p : Fin (K-1)), p.val + 1 = t →
            (mem (t+1) r c ↔ mem t r c ∧ c p ≠ r p) := by
          intro t r c p hp
          rw [hmem, hmem]
          constructor
          · intro h; exact ⟨fun l hl => h l (by omega), h p (by omega)⟩
          · rintro ⟨h1, h2⟩ l hl
            by_cases hlp : l = p
            · subst hlp; exact h2
            · apply h1 l
              have : l.val ≠ p.val := fun h => hlp (Fin.ext h)
              omega
        have hM1 : ∀ r c, mem 1 r c := by intro r c; rw [hmem]; intro l hl; omega
        have hManti : ∀ t t' r c, t' ≤ t → mem t r c → mem t' r c := by
          intro t t' r c h h1; rw [hmem] at h1 ⊢; intro l hl; exact h1 l (by omega)
        obtain ⟨β, hβ1, hβ2⟩ : ∃ β : (Fin (K-1) → Fin K) → ℕ, (∀ d, 1 ≤ β d ∧ β d ≤ K) ∧
            ∀ d k, 1 ≤ k → k ≤ K → (k ≤ β d ↔ mem k d 0) := by
          have hne : ∀ d : Fin (K-1) → Fin K, ((Finset.Icc 1 K).filter (fun t => mem t d 0)).Nonempty :=
            fun d => ⟨1, by simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨le_rfl, hK⟩, hM1 _ _⟩⟩
          refine ⟨fun d => ((Finset.Icc 1 K).filter (fun t => mem t d 0)).max' (hne d), ?_, ?_⟩
          · intro d
            have := Finset.max'_mem _ (hne d)
            simp only [Finset.mem_filter, Finset.mem_Icc] at this
            exact this.1
          · intro d k hk1 hkK
            constructor
            · intro h
              have := Finset.max'_mem _ (hne d)
              simp only [Finset.mem_filter, Finset.mem_Icc] at this
              exact hManti _ _ _ _ h this.2
            · intro h
              apply Finset.le_max'
              simp only [Finset.mem_filter, Finset.mem_Icc]
              exact ⟨⟨hk1, hkK⟩, h⟩
        have step : ∀ (p : Fin (K-1)) (a : Fin K) (f : (Fin (K-1) → Fin K) → ℝ),
            (∀ r b, f (Function.update r p b) = f r) →
            (K:ℝ) * ∑ r, (if r p ≠ a then f r else 0) = ((K:ℝ) - 1) * ∑ r, f r := by
          intro p a f hf
          have h1 : ∀ b : Fin K, ∑ r, (if r p ≠ a then f r else 0)
              = ∑ r, (if r p ≠ b then f r else 0) := by
            intro b
            let σ : (Fin (K-1) → Fin K) ≃ (Fin (K-1) → Fin K) :=
              Equiv.piCongrRight (fun l => if l = p then Equiv.swap a b else Equiv.refl (Fin K))
            rw [← Equiv.sum_comp σ]
            apply Finset.sum_congr rfl
            intro r _
            have hσ : σ r = Function.update r p (Equiv.swap a b (r p)) := by
              funext l
              by_cases hl : l = p
              · subst hl; simp [σ]
              · simp [σ, hl]
            rw [hσ, hf, Function.update_self]
            have : (Equiv.swap a b (r p) ≠ a) ↔ (r p ≠ b) := by
              rw [not_iff_not, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
            by_cases hc : r p = b
            · have : ¬ (Equiv.swap a b (r p) ≠ a) := by rw [this]; exact not_not.mpr hc
              rw [if_neg this, if_neg (not_not.mpr hc)]
            · have : (Equiv.swap a b (r p) ≠ a) := by rw [this]; exact hc
              rw [if_pos this, if_pos hc]
          calc (K:ℝ) * ∑ r, (if r p ≠ a then f r else 0)
              = ∑ b : Fin K, ∑ r, (if r p ≠ b then f r else 0) := by
                rw [Finset.sum_congr rfl (fun b _ => (h1 b).symm)]; simp
            _ = ∑ r, ∑ b : Fin K, (if r p ≠ b then f r else 0) := Finset.sum_comm
            _ = ∑ r, ((K:ℝ) - 1) * f r := by
                apply Finset.sum_congr rfl; intro r _
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.filter_ne,
                  Finset.card_erase_of_mem (Finset.mem_univ _)]
                simp [nsmul_eq_mul, Nat.cast_sub hK]
            _ = ((K:ℝ) - 1) * ∑ r, f r := by rw [Finset.mul_sum]
        have stepq : ∀ (p : Fin (K-1)) (a : Fin K) (f : (Fin (K-1) → Fin K) → ℝ),
            (∀ r b, f (Function.update r p b) = f r) →
            ∑ r, (if r p ≠ a then f r else 0) = q * ∑ r, f r := by
          intro p a f hf
          have h := step p a f hf
          rw [← hKq, mul_assoc] at h
          exact mul_left_cancel₀ hKpos.ne' h
        obtain ⟨N, e, hN⟩ : ∃ N : ℕ, ∃ _ : (Fin (K-1) → Fin K) ≃ Fin N,
            Fintype.card (Fin (K-1) → Fin K) = N := ⟨_, Fintype.equivFin _, rfl⟩
        have hsum1 : ∑ _r : Fin (K-1) → Fin K, (1:ℝ) = N := by simp [hN]
        have hcount : ∀ c : Fin (K-1) → Fin K, ∀ s, s + 1 ≤ K →
            ∑ r, (if mem (s+1) r c then (1:ℝ) else 0) = q ^ s * N := by
          intro c s
          induction s with
          | zero => intro _; simp [hM1, hsum1]
          | succ s ih =>
            intro hs
            have hp : s < K - 1 := by omega
            let p : Fin (K-1) := ⟨s, hp⟩
            have e1 : ∀ r, (if mem (s+1+1) r c then (1:ℝ) else 0)
                = if r p ≠ c p then (if mem (s+1) r c then 1 else 0) else 0 := by
              intro r
              rw [hMS (s+1) r c p rfl]
              by_cases h1 : mem (s+1) r c <;> by_cases h2 : r p = c p <;> simp [h1, h2] <;> exact fun h => h2 h.symm
            rw [Finset.sum_congr rfl (fun r _ => e1 r),
              stepq p (c p) _ (fun r b => by rw [hMI (s+1) r c p b (le_refl _)]), ih (by omega)]
            ring
        have hT : ∑ d : Fin (K-1) → Fin K, q ^ (K - β d) = N * q^(K-1) + N * q^K := by
          have hper : ∀ d, q ^ (K - β d) = q^(K-1) + ∑ t ∈ Finset.range (K-1),
              (if mem (t+2) d 0 then q^(K-1-(t+1)) - q^(K-1-t) else 0) := by
            intro d
            obtain ⟨hb1, hbK⟩ := hβ1 d
            rw [← Finset.sum_filter]
            have hf : (Finset.range (K-1)).filter (fun t => mem (t+2) d 0) = Finset.range (β d - 1) := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_range]
              constructor
              · rintro ⟨ht, hm⟩
                have := (hβ2 d (t+2) (by omega) (by omega)).2 hm
                omega
              · intro ht
                exact ⟨by omega, (hβ2 d (t+2) (by omega) (by omega)).1 (by omega)⟩
            rw [hf]
            have := Finset.sum_range_sub (fun t => q^(K-1-t)) (β d - 1)
            rw [this, show K - 1 - (β d - 1) = K - β d by omega]
            simp
          rw [Finset.sum_congr rfl (fun d _ => hper d), Finset.sum_add_distrib, Finset.sum_comm]
          have h2 : ∀ t ∈ Finset.range (K-1), ∑ d : Fin (K-1) → Fin K,
              (if mem (t+2) d 0 then q^(K-1-(t+1)) - q^(K-1-t) else 0) = (q^(K-1) - q^K) * N := by
            intro t ht
            rw [Finset.mem_range] at ht
            have hc := hcount 0 (t+1) (by omega)
            have e2 : ∀ d : Fin (K-1) → Fin K, (if mem (t+2) d 0 then q^(K-1-(t+1)) - q^(K-1-t) else 0)
                = (q^(K-1-(t+1)) - q^(K-1-t)) * (if mem (t+1+1) d 0 then 1 else 0) := by
              intro d; split_ifs <;> simp
            rw [Finset.sum_congr rfl (fun d _ => e2 d), ← Finset.mul_sum, hc]
            have p1 : q^(K-1-(t+1)) * q^(t+1) = q^(K-1) := by rw [← pow_add]; congr 1; omega
            have p2 : q^(K-1-t) * q^(t+1) = q^K := by rw [← pow_add]; congr 1; omega
            linear_combination (N:ℝ) * p1 - (N:ℝ) * p2
          rw [Finset.sum_congr rfl h2]
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, hN, nsmul_eq_mul]
          rw [Nat.cast_sub hK]
          have hpow : q^K = q^(K-1) * q := by rw [← pow_succ]; congr 1; omega
          rw [hpow]
          push_cast
          linear_combination (-(N:ℝ) * q^(K-1)) * hKq
        obtain ⟨I, hIb, hIe, hIw, hIc⟩ : ∃ I : (Fin (K-1) → Fin K) → Instance (Fin N) (Fin N) K,
            (∀ r i, (I r).batch i = β (e.symm i)) ∧
            (∀ r i j, (I r).edge i j ↔ mem (β (e.symm i)) r (e.symm j)) ∧
            (∀ r, (I r).w = fun _ => 1) ∧ (∀ r, (I r).cap = fun _ => 1) :=
          ⟨fun r => { batch := fun i => β (e.symm i),
                      batch_mem := fun i => by simp only [Finset.mem_Icc]; exact hβ1 _,
                      edge := fun i j => mem (β (e.symm i)) r (e.symm j),
                      w := fun _ => 1, w_nonneg := fun _ => zero_le_one,
                      cap := fun _ => 1, cap_pos := fun _ => zero_lt_one },
            fun _ _ => rfl, fun _ _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl⟩
        have hagree : ∀ r (p : Fin (K-1)) b k, k ≤ p.val + 1 →
            AgreeUpTo (I (Function.update r p b)) (I r) k := by
          intro r p b k hk
          refine ⟨by rw [hIw, hIw], by rw [hIc, hIc], fun i hi => ⟨by rw [hIb, hIb], fun j => ?_⟩⟩
          simp only [hIb] at hi
          have hb : β (e.symm i) ≤ k := hi.elim id id
          rw [hIe, hIe]; exact hMI _ _ _ p b (by omega)
        have hbound : ∀ A : MatchingAlgorithm K, ∀ r, 0 ≤ ALG (I r) (A.alloc N N (I r)) ∧
            ALG (I r) (A.alloc N N (I r)) ≤ N := by
          intro A r
          have hf := A.feasible N N (I r)
          unfold ALG; rw [hIw]; simp only [one_mul]
          constructor
          · exact Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun i _ =>
              Finset.sum_nonneg (fun j _ => hf.1 k i j)))
          · rw [Finset.sum_congr rfl (fun k _ => Finset.sum_comm), Finset.sum_comm]
            calc ∑ j, ∑ k ∈ Finset.Icc 1 K, ∑ i, A.alloc N N (I r) k i j ≤ ∑ _j : Fin N, (1:ℝ) :=
                  Finset.sum_le_sum (fun j _ => by have := hf.2.2.2 j; rw [hIc] at this; exact this)
              _ = N := by simp
        have hD : ∀ A : MatchingAlgorithm K,
            ∑ r, ALG (I r) (A.alloc N N (I r)) ≤ N * (1 - q^K) * N := by
          intro A
          have hfeas := fun r => A.feasible N N (I r)
          have hsupp : ∀ r k i j, A.alloc N N (I r) k i j ≠ 0 →
              mem (β (e.symm i)) r (e.symm j) ∧ β (e.symm i) = k := by
            intro r k i j h
            have := (hfeas r).2.1 k i j h
            rw [hIe, hIb] at this; exact this
          have hcap : ∀ r j, ∑ k ∈ Finset.Icc 1 K, ∑ i, A.alloc N N (I r) k i j ≤ 1 := by
            intro r j; have := (hfeas r).2.2.2 j; rw [hIc] at this; exact this
          have hL2 : ∀ r i j, ∑ k ∈ Finset.Icc 1 K, A.alloc N N (I r) k i j
              = A.alloc N N (I r) (β (e.symm i)) i j := by
            intro r i j
            apply Finset.sum_eq_single_of_mem
            · simp only [Finset.mem_Icc]; exact hβ1 _
            · intro k _ hk
              by_contra h
              exact hk (hsupp r k i j h).2.symm
          have hInd : ∀ r (p : Fin (K-1)) b k, k ≤ p.val + 1 →
              A.alloc N N (I (Function.update r p b)) k = A.alloc N N (I r) k :=
            fun r p b k hk => A.nonanticipating N N _ _ k (hagree r p b k hk) k le_rfl
          obtain ⟨y, hy⟩ : ∃ y : (Fin (K-1) → Fin K) → Fin N → Fin N → ℝ,
              ∀ r i j, y r i j = A.alloc N N (I r) (β (e.symm i)) i j := ⟨_, fun _ _ _ => rfl⟩
          have hy_nn : ∀ r i j, 0 ≤ y r i j := fun r i j => by rw [hy]; exact (hfeas r).1 _ i j
          have hy_supp : ∀ r i j, y r i j ≠ 0 → mem (β (e.symm i)) r (e.symm j) :=
            fun r i j h => (hsupp r _ i j (by rw [hy] at h; exact h)).1
          have hy_row : ∀ r i, ∑ j, y r i j ≤ 1 := fun r i => by
            simp only [hy]; exact (hfeas r).2.2.1 _ i
          have hy_col : ∀ r j, ∑ i, y r i j ≤ 1 := fun r j => by
            simp only [hy, ← hL2]; rw [Finset.sum_comm]; exact hcap r j
          have hy_ind : ∀ r (p : Fin (K-1)) b i j, β (e.symm i) ≤ p.val + 1 →
              y (Function.update r p b) i j = y r i j := by
            intro r p b i j h; rw [hy, hy, hInd r p b _ h]
          have hALG : ∀ r, ALG (I r) (A.alloc N N (I r)) = ∑ i, ∑ j, y r i j := by
            intro r
            unfold ALG
            rw [hIw]
            simp only [one_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _
            rw [hy]; exact hL2 r i j
          have hS : ∀ i, ∀ s, β (e.symm i) + s ≤ K →
              ∑ r, ∑ j, (if mem (β (e.symm i) + s) r (e.symm j) then y r i j else 0)
                = q ^ s * ∑ r, ∑ j, y r i j := by
            intro i s
            induction s with
            | zero =>
              intro _
              simp only [add_zero, pow_zero, one_mul]
              apply Finset.sum_congr rfl; intro r _
              apply Finset.sum_congr rfl; intro j _
              split_ifs with h
              · rfl
              · by_contra h'
                exact h (hy_supp r i j (Ne.symm h'))
            | succ s ih =>
              intro hs
              have hb1 := (hβ1 (e.symm i)).1
              have hp : β (e.symm i) + s - 1 < K - 1 := by omega
              let p : Fin (K-1) := ⟨β (e.symm i) + s - 1, hp⟩
              have hpv : p.val + 1 = β (e.symm i) + s := by simp only [p]; omega
              rw [Finset.sum_comm]
              have e1 : ∀ j, ∑ r, (if mem (β (e.symm i) + (s+1)) r (e.symm j) then y r i j else 0)
                  = q * ∑ r, (if mem (β (e.symm i) + s) r (e.symm j) then y r i j else 0) := by
                intro j
                rw [← stepq p (e.symm j p) _ ?_]
                · apply Finset.sum_congr rfl; intro r _
                  rw [← add_assoc, hMS _ r (e.symm j) p hpv]
                  by_cases h1 : mem (β (e.symm i) + s) r (e.symm j) <;>
                    by_cases h2 : r p = e.symm j p <;> simp [h1, h2] <;> intro h <;> exact absurd h.symm h2
                · intro r b
                  rw [hMI _ r (e.symm j) p b (by omega), hy_ind r p b i j (by omega)]
              rw [Finset.sum_congr rfl (fun j _ => e1 j), ← Finset.mul_sum, Finset.sum_comm,
                ih (by omega), pow_succ]
              ring
          have hcolle : ∀ r, ∑ i, (∑ j, if mem K r (e.symm j) then y r i j else 0)
              ≤ ∑ j, (if mem K r (e.symm j) then (1:ℝ) else 0) := by
            intro r
            rw [Finset.sum_comm]
            apply Finset.sum_le_sum; intro j _
            by_cases h : mem K r (e.symm j) <;> simp [h, hy_col r j]
          have hper : ∀ i, ∑ r, ∑ j, y r i j - ∑ r, ∑ j, (if mem K r (e.symm j) then y r i j else 0)
              ≤ (1 - q ^ (K - β (e.symm i))) * N := by
            intro i
            have h := hS i (K - β (e.symm i)) (by have := hβ1 (e.symm i); omega)
            rw [show β (e.symm i) + (K - β (e.symm i)) = K by have := hβ1 (e.symm i); omega] at h
            rw [h]
            have hm : ∑ r, ∑ j, y r i j ≤ N := by
              rw [← hsum1]; exact Finset.sum_le_sum (fun r _ => hy_row r i)
            have hm0 : 0 ≤ ∑ r, ∑ j, y r i j :=
              Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun j _ => hy_nn r i j))
            have hqp : q ^ (K - β (e.symm i)) ≤ 1 := pow_le_one₀ hq0 hq1
            nlinarith
          have hsK : ∑ r, ∑ j, (if mem K r (e.symm j) then (1:ℝ) else 0) = N * (q^(K-1) * N) := by
            rw [Finset.sum_comm]
            have : ∀ j : Fin N, ∑ r, (if mem K r (e.symm j) then (1:ℝ) else 0) = q^(K-1) * N := by
              intro j
              have := hcount (e.symm j) (K-1) (by omega)
              rwa [show K - 1 + 1 = K by omega] at this
            rw [Finset.sum_congr rfl (fun j _ => this j)]
            simp
          have hT' : ∑ i : Fin N, q ^ (K - β (e.symm i)) = N * q^(K-1) + N * q^K := by
            rw [Equiv.sum_comp e.symm (fun d => q ^ (K - β d))]
            exact hT
          have hc1 : ∑ r, ∑ i, ∑ j, y r i j = ∑ i, ∑ r, ∑ j, y r i j := Finset.sum_comm
          have hc2 : ∑ r, ∑ i, ∑ j, (if mem K r (e.symm j) then y r i j else 0)
              = ∑ i, ∑ r, ∑ j, (if mem K r (e.symm j) then y r i j else 0) := Finset.sum_comm
          calc ∑ r, ALG (I r) (A.alloc N N (I r)) = ∑ r, ∑ i, ∑ j, y r i j :=
                Finset.sum_congr rfl (fun r _ => hALG r)
            _ = ∑ i, (∑ r, ∑ j, y r i j - ∑ r, ∑ j, (if mem K r (e.symm j) then y r i j else 0))
                  + ∑ r, ∑ i, ∑ j, (if mem K r (e.symm j) then y r i j else 0) := by
                rw [hc1, hc2, Finset.sum_sub_distrib]; ring
            _ ≤ ∑ i, (1 - q^(K - β (e.symm i))) * N + N * (q^(K-1) * N) :=
                add_le_add (Finset.sum_le_sum (fun i _ => hper i))
                  ((Finset.sum_le_sum (fun r _ => hcolle r)).trans hsK.le)
            _ = N * (1 - q^K) * N := by
                rw [← Finset.sum_mul, Finset.sum_sub_distrib, hT']
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
                ring
        have hOPT : ∀ r, (N:ℝ) ≤ OPT (I r) := by
          intro r
          unfold OPT
          apply le_csSup
          · refine ⟨N, ?_⟩
            rintro v ⟨z, hz, rfl⟩
            unfold offlineValue; rw [hIw]; simp only [one_mul]
            calc ∑ i, ∑ j, z i j ≤ ∑ _i : Fin N, (1:ℝ) := Finset.sum_le_sum (fun i _ => hz.2.2.1 i)
              _ = N := by simp
          · refine ⟨fun i j => if e.symm j = e.symm i + r then 1 else 0, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
            · intro i j; dsimp only; split_ifs <;> norm_num
            · intro i j h
              rw [hIe]
              have hj : e.symm j = e.symm i + r := by by_contra hc; exact h (if_neg hc)
              rw [hmem, hj]
              intro l hl
              have hd : mem (β (e.symm i)) (e.symm i) 0 :=
                (hβ2 _ _ (hβ1 _).1 (hβ1 _).2).1 le_rfl
              rw [hmem] at hd
              have := hd l hl
              simp only [Pi.add_apply]
              intro hc
              apply this
              have h0 := add_right_cancel (hc.trans (zero_add (r l)).symm)
              rw [Pi.zero_apply, h0]
            · intro i
              dsimp only
              have : ∀ j, (e.symm j = e.symm i + r ↔ j = e (e.symm i + r)) :=
                fun j => Equiv.symm_apply_eq e
              simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true, le_refl]
            · intro j
              rw [hIc]
              dsimp only
              have : ∀ i, (e.symm j = e.symm i + r ↔ i = e (e.symm j - r)) := by
                intro i
                rw [eq_comm, ← eq_sub_iff_add_eq, Equiv.symm_apply_eq]
              simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true, le_refl]
            · unfold offlineValue; rw [hIw]
              dsimp only
              have : ∀ i j, (e.symm j = e.symm i + r ↔ j = e (e.symm i + r)) :=
                fun i j => Equiv.symm_apply_eq e
              simp only [one_mul, this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
              simp
        have hne : ∀ k ∈ Finset.Icc 1 K, ∃ i : Fin N, β (e.symm i) = k := by
          intro k hk
          rw [Finset.mem_Icc] at hk
          let d : Fin (K-1) → Fin K := fun l =>
            if l.val + 1 < k then ⟨1, by have := l.isLt; omega⟩ else 0
          refine ⟨e d, ?_⟩
          rw [Equiv.symm_apply_apply]
          apply le_antisymm
          · by_contra h
            push Not at h
            have hbK := (hβ1 d).2
            have hm := (hβ2 d (k+1) (by omega) (by omega)).1 h
            rw [hmem] at hm
            have := hm ⟨k-1, by omega⟩ (by simp only; omega)
            apply this
            simp only [d, Pi.zero_apply]
            split_ifs with hh
            · omega
            · rfl
          · apply (hβ2 d k hk.1 hk.2).2
            rw [hmem]
            intro l hl
            simp only [d, Pi.zero_apply, if_pos hl]
            intro h
            have := congrArg Fin.val h
            simp at this
        have hint : ∀ r, MeasureTheory.Integrable
            (fun ω => ALG (I r) ((R.alg ω).alloc N N (I r))) R.μ := by
          intro r
          have := R.isProb
          refine MeasureTheory.Integrable.of_bound
            (R.measurable_value N N (I r)).aestronglyMeasurable N ?_
          filter_upwards with ω
          rw [Real.norm_eq_abs, abs_le]
          have := hbound (R.alg ω) r
          constructor <;> linarith [this.1, this.2]
        have hsumE : ∑ r, expectedALG R (I r) ≤ N * (1 - q^K) * N := by
          have := R.isProb
          unfold expectedALG
          rw [← MeasureTheory.integral_finsetSum _ (fun r _ => hint r)]
          calc MeasureTheory.integral R.μ (fun ω => ∑ r, ALG (I r) ((R.alg ω).alloc N N (I r)))
              ≤ MeasureTheory.integral R.μ (fun _ω => ((N:ℝ) * (1 - q^K) * N)) :=
                MeasureTheory.integral_mono (MeasureTheory.integrable_finsetSum _ (fun r _ => hint r))
                  (MeasureTheory.integrable_const _) (fun ω => hD (R.alg ω))
            _ = N * (1 - q^K) * N := by simp
        obtain ⟨r, -, hr⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) Finset.univ_nonempty
          (f := fun r => expectedALG R (I r)) (g := fun _ => (1 - q^K) * N)
          (by
            rw [Finset.sum_const, Finset.card_univ, hN, nsmul_eq_mul]
            exact le_of_le_of_eq hsumE (by ring))
        have hNpos : (0:ℝ) < N := by
          rw [← hN]; exact_mod_cast Fintype.card_pos
        have hg0 : 0 ≤ 1 - q^K := by have := pow_le_one₀ (n := K) hq0 hq1; linarith
        refine ⟨N, N, I r, fun j => by simp [hIw], fun j => by simp [hIc], fun k hk => ?_,
          lt_of_lt_of_le hNpos (hOPT r), ?_⟩
        · obtain ⟨i, hi⟩ := hne k hk
          exact ⟨i, by rw [hIb]; exact hi⟩
        · rw [hgam]
          exact hr.trans (mul_le_mul_of_nonneg_left (hOPT r) hg0)
