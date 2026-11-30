-- Prove2me | solution 1 for GreedWorks.OnlineList.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:14:24.59988+00:00
-- url     : https://prove2.me/submissions/deef03da-a196-46b0-bce2-5e9ecf6cc5f8

import Mathlib
import Definitions.hex_aa.hex_84.Def_GreedWorks_OnlineTime_Model
import Definitions.hex_13.hex_f2.Def_GreedWorks_OnlineTime_Greedy
import Definitions.hex_ca.hex_0a.Def_GreedWorks_OnlineList_Supplement_Deterministic

open GreedWorks
open GreedWorks.OnlineList
open GreedWorks.OnlineList.Supplement

/-- Theorem 3 (p. 13). For deterministic processing times with release dates, every outcome
`(m, s)` of the online-time greedy algorithm of §6.1 with parameter `c = 2/3`, run on the
processing times `p_ij = 𝔼[P_ij]`, has total weighted completion time
`Σ_j w_j C_j ≤ 7.216 · 𝔼[Σ_j w_j C^Π_j]` for every admissible policy `Π`; that is,
`ALG ≤ 7.216 OPT`. -/
theorem solution {M : Type*} [Fintype M] [Nonempty M] {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (I : GreedWorks.OnlineTime.StochasticInstance M n Ω)
    (hdet : IsDeterministicTime I) (m : Fin n → M) (s : Fin n → ℝ)
    (hG : GreedWorks.OnlineTime.IsGreedy (2 / 3) I.release (GreedWorks.OnlineTime.mean I)
      I.weight I.eligible m s)
    (pol : GreedWorks.OnlineList.Policy M n) (hpol : GreedWorks.OnlineTime.IsAdmissible I pol) :
    GreedWorks.OnlineTime.nominalValue (GreedWorks.OnlineTime.mean I) I.weight m s ≤
      7.216 * GreedWorks.OnlineTime.policyCost I pol := by
        classical
        obtain ⟨hassign, hrel, hdisj, hnd, hprio⟩ := hG
        set p := GreedWorks.OnlineTime.mean I with hp_def
        set r := I.release with hr_def
        set w := I.weight with hw_def
        have hp1 : ∀ i j, I.eligible i j → 1 ≤ p i j := fun i j h => I.meanAtLeastOne i j h
        have hw : ∀ j, 0 ≤ w j := I.weight_nonneg
        have hr0 : ∀ j, (0:ℝ) ≤ r j := fun j => Nat.cast_nonneg _
        have hmono : ∀ k j, k < j → (r k : ℝ) ≤ r j := fun k j h => by
          exact_mod_cast I.release_monotone h.le
        have hpm : ∀ k, 0 < p (m k) k := fun k => by linarith [hp1 _ _ (hassign k).1]
        obtain ⟨R, hRdef⟩ : ∃ R : Fin n → ℝ, ∀ k,
            R k = GreedWorks.OnlineTime.modRelease (2/3) r p (m k) k := ⟨_, fun _ => rfl⟩
        have hR : ∀ k, (r k : ℝ) ≤ R k ∧ (2/3) * p (m k) k ≤ R k := fun k => by
          rw [hRdef]; exact ⟨le_max_left _ _, le_max_right _ _⟩
        have hrel' : ∀ k, R k ≤ s k := fun k => by rw [hRdef]; exact hrel k
        -- packing on a greedy machine
        have hpack : ∀ (i : M) (K : Finset (Fin n)) (a b : ℝ), a ≤ b →
            (∀ k ∈ K, m k = i ∧ a ≤ s k ∧ s k + p (m k) k ≤ b) →
            ∑ k ∈ K, p (m k) k ≤ b - a := by
          intro i K a b hab hK
          have hdis : (K : Set (Fin n)).PairwiseDisjoint
              (fun k => Set.Ico (s k) (s k + p (m k) k)) := by
            intro x hx y hy hxy
            exact hdisj x y hxy (by rw [(hK x hx).1, (hK y hy).1])
          have hsub : (⋃ k ∈ K, Set.Ico (s k) (s k + p (m k) k)) ⊆ Set.Ico a b := by
            intro t ht
            simp only [Set.mem_iUnion] at ht
            obtain ⟨k, hk, ht⟩ := ht
            exact ⟨le_trans (hK k hk).2.1 ht.1, lt_of_lt_of_le ht.2 (hK k hk).2.2⟩
          have h1 := MeasureTheory.measure_biUnion_finset (μ := MeasureTheory.volume) hdis
            (fun k _ => measurableSet_Ico)
          have h2 := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
          rw [h1, Real.volume_Ico] at h2
          simp only [Real.volume_Ico, add_sub_cancel_left] at h2
          rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => (hpm k).le)] at h2
          exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h2
        -- Lemma 6, per job
        obtain ⟨H, hHdef⟩ : ∃ H : Fin n → Finset (Fin n), ∀ j, H j = Finset.univ.filter
            (fun l => m l = m j ∧ l ≠ j ∧ R j ≤ s l ∧ s l < s j) := ⟨_, fun _ => rfl⟩
        have hmemH : ∀ j l, l ∈ H j ↔ (m l = m j ∧ l ≠ j ∧ R j ≤ s l ∧ s l < s j) := by
          intro j l; rw [hHdef]; simp
        have hA : ∀ j, s j ≤ (5/2) * R j + ∑ l ∈ H j, p (m l) l := by
          intro j
          have hRj := hR j
          have hsum0 : 0 ≤ ∑ l ∈ H j, p (m l) l := Finset.sum_nonneg (fun l _ => (hpm l).le)
          by_cases hE : s j ≤ (5/2) * R j
          · linarith
          push Not at hE
          have hsub : Set.Ico ((5/2) * R j) (s j) ⊆ ⋃ l ∈ H j, Set.Ico (s l) (s l + p (m l) l) := by
            intro t ht
            obtain ⟨l, hl1, hl2, hl3⟩ := hnd j t (by rw [← hRdef]; linarith [ht.1, hr0 j]) ht.2
            simp only [Set.mem_iUnion]
            refine ⟨l, ?_, hl2, hl3⟩
            rw [hmemH]
            refine ⟨hl1, ?_, ?_, ?_⟩
            · rintro rfl; linarith [ht.2]
            · by_contra hlt
              push Not at hlt
              have := (hR l).2
              have := hrel' l
              linarith [ht.1]
            · linarith [ht.2]
          have h2 := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
          have h3 := (MeasureTheory.measure_biUnion_finset_le (μ := MeasureTheory.volume) (H j)
            (fun l => Set.Ico (s l) (s l + p (m l) l)))
          have h4 := h2.trans h3
          simp only [Real.volume_Ico, add_sub_cancel_left] at h4
          rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => (hpm k).le)] at h4
          have := (ENNReal.ofReal_le_ofReal_iff hsum0).1 h4
          linarith
        obtain ⟨T, hT⟩ : ∃ T : M → Fin n → Fin n → ℝ, ∀ i j k, T i j k =
            if w j / p i j ≤ w k / p i k then w j * p i k else w k * p i j := ⟨_, fun _ _ _ => rfl⟩
        have hmemU : ∀ i j k, k ∈ GreedWorks.OnlineTime.waiting r m s i j ↔
            (k < j ∧ m k = i ∧ (r j : ℝ) ≤ s k) := by
          intro i j k; simp [GreedWorks.OnlineTime.waiting]
        have hcost : ∀ j i, GreedWorks.OnlineTime.cost (2/3) r p w m s j i =
            w j * ((5/2) * GreedWorks.OnlineTime.modRelease (2/3) r p i j + p i j) +
              ∑ k ∈ GreedWorks.OnlineTime.waiting r m s i j, T i j k := by
          intro j i
          simp only [GreedWorks.OnlineTime.cost, hT, Finset.sum_ite, not_le, mul_add, Finset.mul_sum]
          norm_num
          ring
        have hTnn : ∀ i j k, I.eligible i j → I.eligible i k → 0 ≤ T i j k := by
          intro i j k hj hk
          rw [hT]; split_ifs
          · exact mul_nonneg (hw j) (by linarith [hp1 i k hk])
          · exact mul_nonneg (hw k) (by linarith [hp1 i j hj])
        -- charging (Lemma 6 summed)
        have hB : ∑ j, w j * (s j + p (m j) j) ≤
            ∑ j, GreedWorks.OnlineTime.cost (2/3) r p w m s j (m j) := by
          obtain ⟨G, hGdef⟩ : ∃ G : Fin n → Fin n → ℝ, ∀ j k, G j k =
              if (k < j ∧ m k = m j ∧ (r j : ℝ) ≤ s k) then T (m j) j k else 0 :=
            ⟨_, fun _ _ => rfl⟩
          obtain ⟨F, hFdef⟩ : ∃ F : Fin n → Fin n → ℝ, ∀ j l, F j l =
              if l ∈ H j then w j * p (m l) l else 0 := ⟨_, fun _ _ => rfl⟩
          have hG0 : ∀ j k, 0 ≤ G j k := by
            intro j k; rw [hGdef]; split_ifs with h
            · apply hTnn _ _ _ (hassign j).1
              rw [← h.2.1]; exact (hassign k).1
            · exact le_refl _
          have hcostG : ∀ j, GreedWorks.OnlineTime.cost (2/3) r p w m s j (m j) =
              w j * ((5/2) * R j + p (m j) j) + ∑ k, G j k := by
            intro j
            rw [hcost, hRdef]
            congr 1
            simp only [hGdef]
            rw [← Finset.sum_filter]
            rfl
          have h1 : ∀ j, w j * (s j + p (m j) j) ≤
              w j * ((5/2) * R j + p (m j) j) + ∑ l, F j l := by
            intro j
            have : ∑ l, F j l = w j * ∑ l ∈ H j, p (m l) l := by
              simp only [hFdef]
              rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
            rw [this]
            have := mul_le_mul_of_nonneg_left (hA j) (hw j)
            nlinarith
          have h2' : ∀ j l, l ∈ H j → F j l ≤ G j l + G l j := by
            intro j l hl
            have hl' := (hmemH j l).1 hl
            obtain ⟨hml, hne, hRs, hss⟩ := hl'
            have hpr := hprio l j hml.symm (by rw [← hRdef]; exact hRs) hss
            rw [hml] at hpr
            have hpj := hpm j
            have hpl : 0 < p (m j) l := by rw [← hml]; exact hpm l
            rw [hFdef, if_pos hl]
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hc : l < j ∧ m l = m j ∧ (r j : ℝ) ≤ s l := ⟨hlt, hml, by linarith [(hR j).1]⟩
              have := hG0 l j
              rw [hGdef j l, if_pos hc, hT, if_pos hpr, hml]
              linarith
            · have hc : j < l ∧ m j = m l ∧ (r l : ℝ) ≤ s j :=
                ⟨hgt, hml.symm, by linarith [(hR l).1, hrel' l]⟩
              have := hG0 j l
              rw [hGdef l j, if_pos hc, hT, hml]
              have hcross : w j * p (m j) l ≤ w l * p (m j) j := by
                rw [div_le_div_iff₀ hpj hpl] at hpr; linarith
              split_ifs <;> linarith
          have h2 : ∀ j l, F j l + F l j ≤ G j l + G l j := by
            intro j l
            by_cases hl : l ∈ H j
            · have hj : j ∉ H l := by
                intro hj
                have := ((hmemH j l).1 hl).2.2.2
                have := ((hmemH l j).1 hj).2.2.2
                linarith
              have : F l j = 0 := by rw [hFdef, if_neg hj]
              linarith [h2' j l hl]
            · have : F j l = 0 := by rw [hFdef, if_neg hl]
              by_cases hj : j ∈ H l
              · linarith [h2' l j hj]
              · have : F l j = 0 := by rw [hFdef, if_neg hj]
                linarith [hG0 j l, hG0 l j]
          have hsumF : ∑ j, ∑ l, F j l ≤ ∑ j, ∑ l, G j l := by
            have e1 : ∑ j, ∑ l, F l j = ∑ j, ∑ l, F j l := Finset.sum_comm
            have e2 : ∑ j, ∑ l, G l j = ∑ j, ∑ l, G j l := Finset.sum_comm
            have : ∑ j, ∑ l, (F j l + F l j) ≤ ∑ j, ∑ l, (G j l + G l j) :=
              Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun l _ => h2 j l))
            simp only [Finset.sum_add_distrib] at this
            linarith
          calc ∑ j, w j * (s j + p (m j) j)
              ≤ ∑ j, (w j * ((5/2) * R j + p (m j) j) + ∑ l, F j l) :=
                Finset.sum_le_sum (fun j _ => h1 j)
            _ ≤ ∑ j, (w j * ((5/2) * R j + p (m j) j) + ∑ l, G j l) := by
                simp only [Finset.sum_add_distrib]; linarith
            _ = _ := by
                apply Finset.sum_congr rfl; intro j _; rw [hcostG]
        obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : Fin n → ℝ → ℝ → ℝ, ∀ k a b, ℓ k a b =
            (MeasureTheory.volume (Set.Ico a b ∩
              Set.Ico ((r k : ℝ) / (23/6)) ((s k + p (m k) k) / (23/6)))).toReal :=
          ⟨_, fun _ _ _ => rfl⟩
        have hℓ0 : ∀ k a b, 0 ≤ ℓ k a b := fun k a b => by rw [hℓdef]; exact ENNReal.toReal_nonneg
        have hℓ : ∀ k a b x, 0 ≤ x → (r k : ℝ) / (23/6) ≤ a → a + x ≤ b →
            a + x ≤ (s k + p (m k) k) / (23/6) → x ≤ ℓ k a b := by
          intro k a b x hx h1 h2 h3
          have sub : Set.Ico a (a + x) ⊆ Set.Ico a b ∩
              Set.Ico ((r k : ℝ) / (23/6)) ((s k + p (m k) k) / (23/6)) :=
            fun t ht => ⟨⟨ht.1, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
          have hm := MeasureTheory.measure_mono (μ := MeasureTheory.volume) sub
          rw [Real.volume_Ico, add_sub_cancel_left] at hm
          have fin : MeasureTheory.volume (Set.Ico a b ∩
              Set.Ico ((r k : ℝ) / (23/6)) ((s k + p (m k) k) / (23/6))) ≠ ⊤ :=
            ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
              (MeasureTheory.measure_mono Set.inter_subset_left)
          have := ENNReal.toReal_mono fin hm
          rw [ENNReal.toReal_ofReal hx] at this
          rw [hℓdef]; exact this
        have hC : ∀ j i (S : ℝ), I.eligible i j → (r j : ℝ) ≤ S →
            GreedWorks.OnlineTime.cost (2/3) r p w m s j i ≤
              (16/3) * (w j * (S + p i j)) +
                ∑ k ∈ GreedWorks.OnlineTime.waiting r m s i j, w k * ℓ k S (S + p i j) := by
          intro j i S hij hS
          rw [hcost]
          set U := GreedWorks.OnlineTime.waiting r m s i j with hU
          set P := p i j with hP
          have hPpos : 0 < P := by linarith [hp1 i j hij]
          have hS0 : 0 ≤ S := le_trans (hr0 j) hS
          have hX : ∀ x : ℝ, 0 ≤ x → ∑ k ∈ U, (if s k + p (m k) k < (23/6) * (S + x) then p (m k) k
              else 0) ≤ (23/6) * (S + x) - r j := by
            intro x hx
            rw [← Finset.sum_filter]
            apply hpack i _ (r j) _ (by nlinarith)
            intro k hk
            rw [Finset.mem_filter, hmemU] at hk
            exact ⟨hk.1.2.1, hk.1.2.2, hk.2.le⟩
          have hk : ∀ k ∈ U, T i j k ≤ w k * ℓ k S (S + P) + (w j / 3) *
              ((if s k + p (m k) k < (23/6) * (S + P/3) then p (m k) k else 0) +
               (if s k + p (m k) k < (23/6) * (S + 2*P/3) then p (m k) k else 0) +
               (if s k + p (m k) k < (23/6) * (S + P) then p (m k) k else 0)) := by
            intro k hkU
            obtain ⟨hkj, hmk, hrs⟩ := (hmemU i j k).1 hkU
            have hq : p i k = p (m k) k := by rw [hmk]
            have hqpos := hpm k
            have hwk := hw k
            have hwj := hw j
            have hrk : (r k : ℝ) / (23/6) ≤ S := by
              have := hmono k j hkj; have := hr0 k; linarith
            have hT1 : T i j k ≤ w j * p (m k) k := by
              rw [hT, hq]; split_ifs with h
              · exact le_refl _
              · push Not at h
                rw [div_lt_div_iff₀ hqpos hPpos] at h; linarith
            have hT2 : T i j k ≤ w k * P := by
              rw [hT, hq]; split_ifs with h
              · rw [div_le_div_iff₀ hPpos hqpos] at h; linarith
              · exact le_refl _
            have hl0 := hℓ0 k S (S + P)
            have hlx : ∀ x, 0 ≤ x → x ≤ P → (23/6) * (S + x) ≤ s k + p (m k) k →
                w k * x ≤ w k * ℓ k S (S + P) := by
              intro x hx0 hxP hC
              exact mul_le_mul_of_nonneg_left (hℓ k S (S + P) x hx0 hrk (by linarith) (by linarith)) hwk
            have hwl := mul_nonneg hwk hl0
            split_ifs with c1 c2 c3 c3 c2 c3 c3
            · nlinarith
            · linarith
            · linarith
            · linarith
            · have := hlx (P/3) (by linarith) (by linarith) (by linarith)
              nlinarith
            · linarith
            · have := hlx (2*P/3) (by linarith) (by linarith) (by linarith)
              nlinarith
            · have := hlx P (by linarith) (by linarith) (by linarith)
              nlinarith
          have hsum := Finset.sum_le_sum hk
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
            Finset.sum_add_distrib] at hsum
          have e1 := hX (P/3) (by linarith)
          have e2 := hX (2*P/3) (by linarith)
          have e3 := hX P (by linarith)
          have hbr : (5/2) * GreedWorks.OnlineTime.modRelease (2/3) r p i j + P +
              (1/3) * (((23/6) * (S + P/3) - r j) + ((23/6) * (S + 2*P/3) - r j) +
                ((23/6) * (S + P) - r j)) ≤ (16/3) * (S + P) := by
            unfold GreedWorks.OnlineTime.modRelease
            rw [← hP]
            rcases le_total (r j : ℝ) ((2/3) * P) with h | h
            · rw [max_eq_right h]; linarith
            · rw [max_eq_left h]; linarith
          have m1 := mul_le_mul_of_nonneg_left hbr (hw j)
          have m2 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add e1 e2) e3) (div_nonneg (hw j) (by norm_num : (0:ℝ) ≤ 3))
          nlinarith
        have core : ∀ (σ : Fin n → M) (S : Fin n → ℝ), (∀ j, I.eligible (σ j) j) →
            (∀ j, (r j : ℝ) ≤ S j) →
            (∀ j k, j ≠ k → σ j = σ k →
              Disjoint (Set.Ico (S j) (S j + p (σ j) j)) (Set.Ico (S k) (S k + p (σ k) k))) →
            ∑ j, w j * (s j + p (m j) j) ≤ 7.216 * ∑ j, w j * (S j + p (σ j) j) := by
          intro σ S hσ hSr hSd
          -- packing of comparator intervals against one greedy job's window
          have hD : ∀ k, ∑ j ∈ Finset.univ.filter (fun j => m k = σ j),
              ℓ k (S j) (S j + p (σ j) j) ≤ (s k + p (m k) k - r k) / (23/6) := by
            intro k
            set B := Set.Ico ((r k : ℝ) / (23/6)) ((s k + p (m k) k) / (23/6)) with hB
            set J := Finset.univ.filter (fun j => m k = σ j) with hJ
            have hdis : (J : Set (Fin n)).PairwiseDisjoint
                (fun j => Set.Ico (S j) (S j + p (σ j) j) ∩ B) := by
              intro x hx y hy hxy
              have hx' := (Finset.mem_filter.1 hx).2
              have hy' := (Finset.mem_filter.1 hy).2
              exact (hSd x y hxy (by rw [← hx', ← hy'])).mono Set.inter_subset_left
                Set.inter_subset_left
            have h1 := MeasureTheory.measure_biUnion_finset (μ := MeasureTheory.volume) hdis
              (fun j _ => measurableSet_Ico.inter measurableSet_Ico)
            have hsub : (⋃ j ∈ J, Set.Ico (S j) (S j + p (σ j) j) ∩ B) ⊆ B := by
              intro t ht; simp only [Set.mem_iUnion] at ht
              obtain ⟨j, _, ht⟩ := ht; exact ht.2
            have h2 := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
            rw [h1] at h2
            have hfin : ∀ j ∈ J, MeasureTheory.volume (Set.Ico (S j) (S j + p (σ j) j) ∩ B) ≠ ⊤ :=
              fun j _ => ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
                (MeasureTheory.measure_mono Set.inter_subset_left)
            have h3 := ENNReal.toReal_mono (by rw [hB, Real.volume_Ico]; exact ENNReal.ofReal_ne_top) h2
            rw [ENNReal.toReal_sum hfin, hB, Real.volume_Ico] at h3
            have hCr : (r k : ℝ) ≤ s k + p (m k) k := by
              linarith [(hR k).1, hrel' k, hpm k]
            rw [ENNReal.toReal_ofReal (by
              have : (r k : ℝ) / (23/6) ≤ (s k + p (m k) k) / (23/6) := by linarith
              linarith)] at h3
            simp only [hℓdef]
            calc _ ≤ _ := h3
              _ = _ := by ring
          have hstep : ∑ j, GreedWorks.OnlineTime.cost (2/3) r p w m s j (m j) ≤
              ∑ j, ((16/3) * (w j * (S j + p (σ j) j)) +
                ∑ k ∈ GreedWorks.OnlineTime.waiting r m s (σ j) j,
                  w k * ℓ k (S j) (S j + p (σ j) j)) := by
            apply Finset.sum_le_sum; intro j _
            exact ((hassign j).2 (σ j) (hσ j)).trans (hC j (σ j) (S j) (hσ j) (hSr j))
          have hdouble : ∑ j, ∑ k ∈ GreedWorks.OnlineTime.waiting r m s (σ j) j,
              w k * ℓ k (S j) (S j + p (σ j) j) ≤
              ∑ k, w k * ((s k + p (m k) k - r k) / (23/6)) := by
            calc ∑ j, ∑ k ∈ GreedWorks.OnlineTime.waiting r m s (σ j) j,
                  w k * ℓ k (S j) (S j + p (σ j) j)
                ≤ ∑ j, ∑ k, (if m k = σ j then w k * ℓ k (S j) (S j + p (σ j) j) else 0) := by
                  apply Finset.sum_le_sum; intro j _
                  rw [← Finset.sum_filter]
                  apply Finset.sum_le_sum_of_subset_of_nonneg
                  · intro k hk
                    rw [hmemU] at hk
                    simp [hk.2.1]
                  · intro k _ _; exact mul_nonneg (hw k) (hℓ0 _ _ _)
              _ = ∑ k, ∑ j, (if m k = σ j then w k * ℓ k (S j) (S j + p (σ j) j) else 0) :=
                  Finset.sum_comm
              _ ≤ _ := by
                  apply Finset.sum_le_sum; intro k _
                  rw [← Finset.sum_filter, ← Finset.mul_sum]
                  exact mul_le_mul_of_nonneg_left (hD k) (hw k)
          have hlast : ∑ k, w k * ((s k + p (m k) k - r k) / (23/6)) ≤
              (6/23) * ∑ k, w k * (s k + p (m k) k) := by
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum; intro k _
            have := mul_nonneg (hw k) (hr0 k)
            nlinarith
          have hOPT : 0 ≤ ∑ j, w j * (S j + p (σ j) j) := by
            apply Finset.sum_nonneg; intro j _
            exact mul_nonneg (hw j) (by linarith [hSr j, hr0 j, hp1 _ _ (hσ j)])
          rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hstep
          linarith
        have := I.probability
        have hdet' : ∀ᵐ ω ∂I.Pr, ∀ i j, I.eligible i j → (I.P i j ω : ℝ) = p i j := by
          rw [MeasureTheory.ae_all_iff]; intro i
          rw [MeasureTheory.ae_all_iff]; intro j
          by_cases he : I.eligible i j
          · obtain ⟨q, hq⟩ := hdet i j he
            have hmean : p i j = q := by
              show ∫ ω, (I.P i j ω : ℝ) ∂I.Pr = q
              rw [MeasureTheory.integral_congr_ae (hq.mono fun ω h => by simp [h] :
                (fun ω => (I.P i j ω : ℝ)) =ᵐ[I.Pr] fun _ => (q:ℝ))]
              simp
            filter_upwards [hq] with ω hω
            intro _; rw [hω, hmean]
          · exact Filter.Eventually.of_forall (fun ω h => absurd h he)
        have hALG : GreedWorks.OnlineTime.nominalValue p w m s = ∑ j, w j * (s j + p (m j) j) := rfl
        have hae : ∀ᵐ ω ∂I.Pr, GreedWorks.OnlineTime.nominalValue p w m s ≤
            7.216 * ∑ j, w j * GreedWorks.OnlineList.completion pol
              (GreedWorks.OnlineTime.realize I ω) j := by
          filter_upwards [hdet'] with ω hω
          obtain ⟨helig, hrelS, hdisjS⟩ := hpol.1 (GreedWorks.OnlineTime.realize I ω)
          have hcomp : ∀ j, GreedWorks.OnlineList.completion pol (GreedWorks.OnlineTime.realize I ω) j
              = GreedWorks.OnlineList.start pol (GreedWorks.OnlineTime.realize I ω) j +
                p (GreedWorks.OnlineList.machine pol (GreedWorks.OnlineTime.realize I ω) j) j := by
            intro j; rw [← hω _ _ (helig j)]; rfl
          rw [hALG]
          simp only [hcomp]
          apply core _ _ helig hrelS
          intro j k hjk hm
          have := hdisjS j k hjk hm
          rwa [hcomp, hcomp] at this
        have hFint : MeasureTheory.Integrable (fun ω => ∑ j, w j * GreedWorks.OnlineList.completion pol
              (GreedWorks.OnlineTime.realize I ω) j) I.Pr :=
          MeasureTheory.integrable_finsetSum _ (fun j _ => (hpol.2.2 j).const_mul (w j))
        have hint := MeasureTheory.integral_mono_ae (MeasureTheory.integrable_const _)
          (hFint.const_mul 7.216) hae
        rw [MeasureTheory.integral_const, MeasureTheory.integral_const_mul] at hint
        simp only [MeasureTheory.probReal_univ, one_smul, MeasureTheory.measure_univ,
          ENNReal.toReal_one] at hint
        exact hint
