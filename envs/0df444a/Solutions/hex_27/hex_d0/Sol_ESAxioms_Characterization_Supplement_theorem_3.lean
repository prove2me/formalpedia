-- Prove2me | solution 1 for ESAxioms.Characterization.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:27:54.981105+00:00
-- url     : https://prove2.me/submissions/56a94cae-97d7-41ab-b575-9c3f573a5b10

import Mathlib
import Definitions.hex_55.hex_e9.Def_ESAxioms_Characterization_Supplement_Setting

open MeasureTheory ProbabilityTheory

open ESAxioms
open ESAxioms.Characterization
open ESAxioms.Characterization.Supplement

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hP : TailRiskSharing.VaRConv.IsAtomless P) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {n : ℕ} (hn : 0 < n) (Xs : Fin n → Ω → ℝ) (hXs : ∀ i, Measurable (Xs i)) :
    let S : Ω → ℝ := fun ω => ∑ i, Xs i ω
    List.TFAE [
      IsPConcentrated P p Xs,
      IsPConcentrated P p (Fin.snoc (α := fun _ => Ω → ℝ) Xs S),
      ∀ i, IsPConcentrated P p ![Xs i, S - Xs i],
      ∀ f : Fin n → ℝ → ℝ, (∀ i, Monotone (f i)) →
        IsPConcentrated P p (fun i ω => f i (Xs i ω)),
      ∃ C : ProbabilityTheory.Copula n, IsCopulaOf P Xs C ∧
        C.cdf (fun _ => Set.projIcc (0 : ℝ) 1 zero_le_one p) = p] := by
          intro S
          have sierp : ∀ s t : Set Ω, MeasurableSet s → MeasurableSet t → s ⊆ t → ∀ c, P.real s ≤ c →
              c ≤ P.real t → ∃ B, MeasurableSet B ∧ s ⊆ B ∧ B ⊆ t ∧ P.real B = c := by
            have small : ∀ E : Set Ω, MeasurableSet E → 0 < P.real E → ∀ k : ℕ, ∃ F ⊆ E,
                MeasurableSet F ∧ 0 < P.real F ∧ P.real F * 2 ^ k ≤ P.real E := by
              intro E hE hEp k
              induction k with
              | zero => exact ⟨E, subset_rfl, hE, hEp, by simp⟩
              | succ k ih =>
                obtain ⟨F, hFE, hF, hFp, hFk⟩ := ih
                have hF0 : 0 < P F := by
                  rw [measureReal_def] at hFp
                  exact pos_of_ne_zero (fun h => by simp [h] at hFp)
                obtain ⟨G, hGF, hG, hG0, hGlt⟩ := hP F hF hF0
                have hGr : 0 < P.real G := ENNReal.toReal_pos (ne_of_gt hG0) (measure_ne_top P G)
                have hGl : P.real G < P.real F :=
                  (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2 hGlt
                by_cases h2 : P.real G * 2 ≤ P.real F
                · refine ⟨G, hGF.trans hFE, hG, hGr, ?_⟩
                  rw [pow_succ]
                  nlinarith [pow_pos (two_pos : (0:ℝ) < 2) k]
                · have hd : P.real (F \ G) = P.real F - P.real G := measureReal_diff hGF hG
                  refine ⟨F \ G, Set.diff_subset.trans hFE, hF.diff hG, by rw [hd]; linarith, ?_⟩
                  rw [hd, pow_succ]
                  nlinarith [pow_pos (two_pos : (0:ℝ) < 2) k]
            intro s t hs ht hst c hsc hct
            let 𝒮 : Set (Set Ω) := {B | MeasurableSet B ∧ s ⊆ B ∧ B ⊆ t ∧ P.real B ≤ c}
            have step : ∀ B, ∃ B', B ∈ 𝒮 → B' ∈ 𝒮 ∧ B ⊆ B' ∧ ∀ F, MeasurableSet F → F ⊆ t \ B →
                P.real B + P.real F ≤ c → P.real F ≤ 2 * (P.real B' - P.real B) := by
              intro B
              by_cases hB : B ∈ 𝒮
              swap
              · exact ⟨B, fun h => absurd h hB⟩
              obtain ⟨hBm, hsB, hBt, hBc⟩ := hB
              let T : Set ℝ := {r | ∃ F, MeasurableSet F ∧ F ⊆ t \ B ∧ P.real B + P.real F ≤ c ∧ r = P.real F}
              have hT0 : (0:ℝ) ∈ T := ⟨∅, MeasurableSet.empty, Set.empty_subset _, by simpa using hBc, by simp⟩
              have hTb : BddAbove T := ⟨1, by rintro r ⟨F, -, -, -, rfl⟩; exact measureReal_le_one⟩
              have : ∃ F, MeasurableSet F ∧ F ⊆ t \ B ∧ P.real B + P.real F ≤ c ∧ sSup T ≤ 2 * P.real F := by
                by_cases hσ : sSup T ≤ 0
                · exact ⟨∅, MeasurableSet.empty, Set.empty_subset _, by simpa using hBc, by simpa using hσ⟩
                · push_neg at hσ
                  obtain ⟨r, ⟨F, hF, hFt, hFc, rfl⟩, hr⟩ := exists_lt_of_lt_csSup ⟨0, hT0⟩ (half_lt_self hσ)
                  exact ⟨F, hF, hFt, hFc, by linarith⟩
              obtain ⟨F0, hF0, hF0t, hF0c, hF0σ⟩ := this
              have hdisj : Disjoint B F0 := by
                rw [Set.disjoint_left]; intro x hx hx'; exact (hF0t hx').2 hx
              have hU : P.real (B ∪ F0) = P.real B + P.real F0 := measureReal_union hdisj hF0
              refine ⟨B ∪ F0, fun _ => ⟨⟨hBm.union hF0, hsB.trans Set.subset_union_left,
                Set.union_subset hBt (hF0t.trans Set.diff_subset), by rw [hU]; exact hF0c⟩,
                Set.subset_union_left, ?_⟩⟩
              intro F hF hFt hFc
              have : P.real F ≤ sSup T := le_csSup hTb ⟨F, hF, hFt, hFc, rfl⟩
              rw [hU]; linarith
            choose g hg using step
            let seq : ℕ → Set Ω := fun k => g^[k] s
            have hs𝒮 : s ∈ 𝒮 := ⟨hs, subset_rfl, hst, hsc⟩
            have hseq : ∀ k, seq k ∈ 𝒮 := by
              intro k
              induction k with
              | zero => exact hs𝒮
              | succ k ih =>
                show g^[k+1] s ∈ 𝒮
                rw [Function.iterate_succ_apply']
                exact (hg _ ih).1
            have hsucc : ∀ k, seq (k+1) = g (seq k) := fun k => Function.iterate_succ_apply' g k s
            have hmono : Monotone seq := by
              apply monotone_nat_of_le_succ
              intro k
              rw [hsucc]
              exact (hg _ (hseq k)).2.1
            let L := ⋃ k, seq k
            have hLm : MeasurableSet L := MeasurableSet.iUnion (fun k => (hseq k).1)
            have hsL : s ⊆ L := fun x hx => Set.mem_iUnion.2 ⟨0, hx⟩
            have hLt : L ⊆ t := Set.iUnion_subset (fun k => (hseq k).2.2.1)
            have hLle : P.real L ≤ c := by
              have ht' := tendsto_measure_iUnion_atTop (μ := P) hmono
              have : P L ≤ ENNReal.ofReal c := by
                refine le_of_tendsto' ht' (fun k => ?_)
                show P (seq k) ≤ _
                rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by linarith [measureReal_nonneg (μ := P) (s := s)])]
                exact (hseq k).2.2.2
              exact ENNReal.toReal_le_of_le_ofReal (by linarith [measureReal_nonneg (μ := P) (s := s)]) this
            refine ⟨L, hLm, hsL, hLt, le_antisymm hLle ?_⟩
            by_contra hlt
            push_neg at hlt
            have hdiff : P.real (t \ L) = P.real t - P.real L := measureReal_diff hLt hLm
            have hpos : 0 < P.real (t \ L) := by rw [hdiff]; linarith
            obtain ⟨k0, hk0⟩ := pow_unbounded_of_one_lt (P.real (t \ L) / (c - P.real L)) (one_lt_two : (1:ℝ) < 2)
            obtain ⟨F, hFt, hF, hFp, hFk⟩ := small _ (ht.diff hLm) hpos k0
            have hFc : P.real F < c - P.real L := by
              have hcL : 0 < c - P.real L := by linarith
              rw [div_lt_iff₀ hcL] at hk0
              have h2 : 0 < (2:ℝ) ^ k0 := pow_pos two_pos _
              nlinarith
            have hinc : ∀ k, P.real F ≤ 2 * (P.real (seq (k+1)) - P.real (seq k)) := by
              intro k
              rw [hsucc]
              refine (hg _ (hseq k)).2.2 F hF ?_ ?_
              · intro x hx
                exact ⟨(hFt hx).1, fun h => (hFt hx).2 (Set.mem_iUnion.2 ⟨k, h⟩)⟩
              · have : P.real (seq k) ≤ P.real L :=
                  measureReal_mono (Set.subset_iUnion seq k)
                linarith
            have hgrow : ∀ k, P.real s + k * P.real F ≤ 2 * P.real (seq k) := by
              intro k
              induction k with
              | zero => simp [seq]; linarith [measureReal_nonneg (μ := P) (s := s)]
              | succ k ih => push_cast; linarith [hinc k]
            obtain ⟨m, hm⟩ := exists_nat_gt (2 / P.real F)
            have := hgrow m
            have h1 : P.real (seq m) ≤ 1 := measureReal_le_one
            rw [div_lt_iff₀ hFp] at hm
            linarith [measureReal_nonneg (μ := P) (s := s)]
          -- sum of tail inequalities
          have hsumTail : ∀ (A : Set Ω) (s : Finset (Fin n)), (∀ i, IsPTailEvent P p (Xs i) A) →
              IsPTailEvent P p (fun ω => ∑ i ∈ s, Xs i ω) A := by
            intro A s h
            obtain ⟨⟨hA, h0, h1, -⟩, hpA⟩ := h ⟨0, hn⟩
            refine ⟨⟨hA, h0, h1, ?_⟩, hpA⟩
            have hall : ∀ᵐ z ∂(P.prod P), ∀ i, z.1 ∈ A → z.2 ∉ A → Xs i z.2 ≤ Xs i z.1 :=
              Filter.eventually_all.2 (fun i => (h i).1.2.2.2)
            filter_upwards [hall] with z hz h1 h2
            exact Finset.sum_le_sum (fun i _ => hz i h1 h2)
          have hS : ∀ A : Set Ω, (∀ i, IsPTailEvent P p (Xs i) A) → IsPTailEvent P p S A := by
            intro A h
            simpa [S] using hsumTail A Finset.univ h
          have hSi : ∀ A : Set Ω, (∀ i, IsPTailEvent P p (Xs i) A) → ∀ i,
              IsPTailEvent P p (S - Xs i) A := by
            intro A h i
            have := hsumTail A (Finset.univ.erase i) h
            have heq : (fun ω => ∑ j ∈ Finset.univ.erase i, Xs j ω) = S - Xs i := by
              funext ω
              simp only [Pi.sub_apply, S]
              rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
            rwa [heq] at this
          tfae_have 1 → 2 := by
            rintro ⟨A, hA⟩
            refine ⟨A, fun j => ?_⟩
            refine Fin.lastCases ?_ (fun i => ?_) j
            · simpa [Fin.snoc_last] using hS A hA
            · simpa [Fin.snoc_castSucc] using hA i
          tfae_have 2 → 1 := by
            rintro ⟨A, hA⟩
            refine ⟨A, fun i => ?_⟩
            simpa [Fin.snoc_castSucc] using hA (Fin.castSucc i)
          tfae_have 1 → 3 := by
            rintro ⟨A, hA⟩ i
            refine ⟨A, ?_⟩
            rw [Fin.forall_fin_two]
            exact ⟨by simpa using hA i, by simpa using hSi A hA i⟩
          tfae_have 1 → 4 := by
            rintro ⟨A, hA⟩ f hf
            refine ⟨A, fun i => ⟨⟨(hA i).1.1, (hA i).1.2.1, (hA i).1.2.2.1, ?_⟩, (hA i).2⟩⟩
            filter_upwards [(hA i).1.2.2.2] with z hz h1 h2
            exact hf i (hz h1 h2)
          tfae_have 4 → 1 := by
            intro h
            exact h (fun _ => id) (fun _ => monotone_id)
          tfae_have 3 → 1 := by
            have two : ∀ (X Y : Ω → ℝ) (A : Set Ω), IsPTailEvent P p X A → IsPTailEvent P p Y A →
                IsPTailEvent P p (fun ω => X ω + Y ω) A := by
              intro X Y A hX hY
              refine ⟨⟨hX.1.1, hX.1.2.1, hX.1.2.2.1, ?_⟩, hX.2⟩
              filter_upwards [hX.1.2.2.2, hY.1.2.2.2] with z h1 h2 a b
              exact add_le_add (h1 a b) (h2 a b)
            have L : ∀ (X Y : Ω → ℝ) (A B : Set Ω), IsPTailEvent P p X B → IsPTailEvent P p Y B →
                IsPTailEvent P p (fun ω => X ω + Y ω) A → IsPTailEvent P p X A := by
              intro X Y A B hX hY hA
              obtain ⟨⟨hBm, -, -, hX'⟩, hBp⟩ := hX
              obtain ⟨⟨-, -, -, hY'⟩, -⟩ := hY
              obtain ⟨⟨hAm, hA0, hA1, hS'⟩, hAp⟩ := hA
              refine ⟨⟨hAm, hA0, hA1, ?_⟩, hAp⟩
              let G : Ω → Ω → Prop := fun x y => (x ∈ A → y ∉ A → X y + Y y ≤ X x + Y x) ∧
                (x ∈ B → y ∉ B → X y ≤ X x ∧ Y y ≤ Y x)
              have hG1 : ∀ᵐ z ∂(P.prod P), G z.1 z.2 := by
                filter_upwards [hX', hY', hS'] with z h1 h2 h3
                exact ⟨h3, fun a b => ⟨h1 a b, h2 a b⟩⟩
              have hG2 : ∀ᵐ z ∂(P.prod P), G z.2 z.1 := by
                have := (Measure.measurePreserving_swap (μ := P) (ν := P)).quasiMeasurePreserving.ae hG1
                simpa using this
              have hG3 : ∀ᵐ x ∂P, ∀ᵐ w ∂P, G x w ∧ G w x := by
                have h1 := Measure.ae_ae_of_ae_prod hG1
                have h2 := Measure.ae_ae_of_ae_prod hG2
                filter_upwards [h1, h2] with x hx1 hx2
                filter_upwards [hx1, hx2] with w hw1 hw2
                exact ⟨hw1, hw2⟩
              have hG4 : ∀ᵐ z ∂(P.prod P), (∀ᵐ w ∂P, G z.1 w ∧ G w z.1) ∧
                  (∀ᵐ w ∂P, G z.2 w ∧ G w z.2) := by
                filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := P)).ae hG3,
                  (Measure.quasiMeasurePreserving_snd (μ := P) (ν := P)).ae hG3] with z h1 h2
                exact ⟨h1, h2⟩
              have hDE : P.real (A \ B) = P.real (B \ A) := by
                have e1 := measureReal_inter_add_sdiff (μ := P) (s := A) hBm
                have e2 := measureReal_inter_add_sdiff (μ := P) (s := B) hAm
                rw [Set.inter_comm] at e2
                linarith
              have hDE' : P (A \ B) = 0 ↔ P (B \ A) = 0 := by
                rw [← measureReal_eq_zero_iff, ← measureReal_eq_zero_iff, hDE]
              have hnull : ∀ᵐ z ∂(P.prod P), (P (A \ B) = 0 → z.1 ∉ A \ B) ∧
                  (P (B \ A) = 0 → z.2 ∉ B \ A) := by
                have h1 : ∀ᵐ x ∂P, P (A \ B) = 0 → x ∉ A \ B := by
                  by_cases h : P (A \ B) = 0
                  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx using fun _ => hx
                  · exact Filter.Eventually.of_forall (fun x hx => absurd hx h)
                have h2 : ∀ᵐ x ∂P, P (B \ A) = 0 → x ∉ B \ A := by
                  by_cases h : P (B \ A) = 0
                  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx using fun _ => hx
                  · exact Filter.Eventually.of_forall (fun x hx => absurd hx h)
                filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := P)).ae h1,
                  (Measure.quasiMeasurePreserving_snd (μ := P) (ν := P)).ae h2] with z a b using ⟨a, b⟩
              filter_upwards [hG1, hG2, hG4, hnull] with z g1 g2 g4 hn' hzA hzA'
              obtain ⟨x, y⟩ := z
              simp only at g1 g2 g4 hn' hzA hzA' ⊢
              by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B
              · have hE : P (B \ A) ≠ 0 := fun h => hn'.2 h ⟨hyB, hzA'⟩
                have hD : P (A \ B) ≠ 0 := fun h => hE (hDE'.1 h)
                obtain ⟨w, ⟨hwA, hwB⟩, hw1, hw2⟩ :=
                  Measure.exists_mem_of_measure_ne_zero_of_ae hD (ae_restrict_of_ae (g4.1.and g4.2))
                have a1 := hw1.1.2 hxB hwB
                have a2 := hw2.1.2 hyB hwB
                have a3 := hw2.2.1 hwA hzA'
                linarith [a1.1, a2.1, a2.2]
              · exact (g1.2 hxB hyB).1
              · have a1 := g1.1 hzA hzA'
                have a2 := g2.2 hyB hxB
                linarith [a2.1, a2.2]
              · have hD : P (A \ B) ≠ 0 := fun h => hn'.1 h ⟨hzA, hxB⟩
                have hE : P (B \ A) ≠ 0 := fun h => hD (hDE'.2 h)
                obtain ⟨w, ⟨hwB, hwA⟩, hw1, hw2⟩ :=
                  Measure.exists_mem_of_measure_ne_zero_of_ae hE (ae_restrict_of_ae (g4.1.and g4.2))
                have a1 := hw1.1.1 hzA hwA
                have a2 := hw1.2.2 hwB hxB
                have a3 := hw2.2.2 hwB hyB
                linarith [a2.1, a2.2, a3.1]
            intro h
            obtain ⟨A, hA⟩ := h ⟨0, hn⟩
            have hAS : IsPTailEvent P p S A := by
              have := two _ _ A (hA 0) (hA 1)
              simpa using this
            refine ⟨A, fun i => ?_⟩
            obtain ⟨B, hB⟩ := h i
            refine L (Xs i) (S - Xs i) A B (by simpa using hB 0) (by simpa using hB 1) ?_
            simpa using hAS
          tfae_have 1 → 5 := by
            classical
            rintro ⟨A, hA⟩
            have hAm : MeasurableSet A := (hA ⟨0, hn⟩).1.1
            have hAp : P.real A = 1 - p := (hA ⟨0, hn⟩).2
            let Q : Measure (Ω × unitInterval) := P.prod volume
            have hQ1 : IsProbabilityMeasure Q := by infer_instance
            let U : Fin n → Ω × unitInterval → ℝ := fun i z =>
              if z.1 ∈ A then
                P.real {ω | Xs i ω < Xs i z.1} + (P.real ({ω | Xs i ω ≤ Xs i z.1} \ A) - P.real ({ω | Xs i ω < Xs i z.1} \ A))
                  + (z.2 : ℝ) * (P.real ({ω | Xs i ω ≤ Xs i z.1} ∩ A) - P.real ({ω | Xs i ω < Xs i z.1} ∩ A))
              else
                P.real {ω | Xs i ω < Xs i z.1} + (z.2 : ℝ) * (P.real ({ω | Xs i ω ≤ Xs i z.1} \ A) - P.real ({ω | Xs i ω < Xs i z.1} \ A))
            have hU01 : ∀ i z, U i z ∈ Set.Icc (0:ℝ) 1 := by
              intro i z
              have hL : MeasurableSet {ω | Xs i ω < Xs i z.1} := hXs i measurableSet_Iio
              have hM : MeasurableSet {ω | Xs i ω ≤ Xs i z.1} := hXs i measurableSet_Iic
              have hLM : {ω | Xs i ω < Xs i z.1} ⊆ {ω | Xs i ω ≤ Xs i z.1} := fun ω (h : Xs i ω < Xs i z.1) => le_of_lt h
              have e1 := measureReal_inter_add_sdiff (μ := P) (s := {ω | Xs i ω < Xs i z.1}) hAm
              have e2 := measureReal_inter_add_sdiff (μ := P) (s := {ω | Xs i ω ≤ Xs i z.1}) hAm
              have m1 : P.real ({ω | Xs i ω < Xs i z.1} ∩ A) ≤ P.real ({ω | Xs i ω ≤ Xs i z.1} ∩ A) :=
                measureReal_mono (Set.inter_subset_inter_left _ hLM)
              have m2 : P.real ({ω | Xs i ω < Xs i z.1} \ A) ≤ P.real ({ω | Xs i ω ≤ Xs i z.1} \ A) :=
                measureReal_mono (Set.diff_subset_diff_left hLM)
              have b1 : P.real {ω | Xs i ω ≤ Xs i z.1} ≤ 1 := measureReal_le_one
              have n1 : 0 ≤ P.real ({ω | Xs i ω < Xs i z.1} ∩ A) := measureReal_nonneg
              have n2 : 0 ≤ P.real ({ω | Xs i ω < Xs i z.1} \ A) := measureReal_nonneg
              have v0 : 0 ≤ (z.2 : ℝ) := z.2.2.1
              have v1 : (z.2 : ℝ) ≤ 1 := z.2.2.2
              simp only [U]
              split_ifs
              · constructor <;> nlinarith
              · constructor <;> nlinarith
            have hUm : ∀ i, Measurable (U i) := by
              intro i
              have hm1 : ∀ S : ℝ → Set Ω, Monotone S →
                  Measurable (fun z : Ω × unitInterval => P.real (S (Xs i z.1))) := fun S hS =>
                (Monotone.measurable (fun a b h => measureReal_mono (hS h) : Monotone (fun x => P.real (S x)))).comp
                  ((hXs i).comp measurable_fst)
              have a1 := hm1 (fun x => {ω | Xs i ω < x}) (fun a b h ω hω => lt_of_lt_of_le hω h)
              have a2 := hm1 (fun x => {ω | Xs i ω ≤ x} \ A) (fun a b h ω hω => ⟨le_trans hω.1 h, hω.2⟩)
              have a3 := hm1 (fun x => {ω | Xs i ω < x} \ A) (fun a b h ω hω => ⟨lt_of_lt_of_le hω.1 h, hω.2⟩)
              have a4 := hm1 (fun x => {ω | Xs i ω ≤ x} ∩ A) (fun a b h ω hω => ⟨le_trans hω.1 h, hω.2⟩)
              have a5 := hm1 (fun x => {ω | Xs i ω < x} ∩ A) (fun a b h ω hω => ⟨lt_of_lt_of_le hω.1 h, hω.2⟩)
              have hv : Measurable (fun z : Ω × unitInterval => (z.2 : ℝ)) := measurable_subtype_coe.comp measurable_snd
              exact Measurable.ite (measurable_fst hAm) ((a1.add (a2.sub a3)).add (hv.mul (a4.sub a5)))
                (a1.add (hv.mul (a2.sub a3)))
            have DTm : ∀ Y : Ω → ℝ, Measurable Y → Measurable (fun z : Ω × unitInterval =>
                P.real {ω | Y ω < Y z.1} + (z.2 : ℝ) * P.real {ω | Y ω = Y z.1}) := by
              intro Y hY
              have hm1 : ∀ S : ℝ → Set Ω, Monotone S →
                  Measurable (fun z : Ω × unitInterval => P.real (S (Y z.1))) := fun S hS =>
                (Monotone.measurable (fun a b h => measureReal_mono (hS h) : Monotone (fun x => P.real (S x)))).comp
                  (hY.comp measurable_fst)
              have a1 := hm1 (fun x => {ω | Y ω < x}) (fun a b h ω hω => lt_of_lt_of_le hω h)
              have a2 := hm1 (fun x => {ω | Y ω ≤ x}) (fun a b h ω hω => le_trans hω h)
              have heq : ∀ x, P.real {ω | Y ω = x} = P.real {ω | Y ω ≤ x} - P.real {ω | Y ω < x} := by
                intro x
                rw [← measureReal_diff (μ := P) (show {ω | Y ω < x} ⊆ {ω | Y ω ≤ x} from fun ω (h : Y ω < x) => show Y ω ≤ x from le_of_lt h)
                  (hY measurableSet_Iio)]
                congr 1; ext ω; simp only [Set.mem_diff, Set.mem_setOf_eq, not_lt]
                exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
              have hv : Measurable (fun z : Ω × unitInterval => (z.2 : ℝ)) := measurable_subtype_coe.comp measurable_snd
              simp only [heq]
              exact a1.add (hv.mul (a2.sub a1))
            have DTlb : ∀ Y : Ω → ℝ, Measurable Y → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
                t ≤ Q.real {z | P.real {ω | Y ω < Y z.1} + (z.2 : ℝ) * P.real {ω | Y ω = Y z.1} ≤ t} := by
              intro Y hY t ht0 ht1
              have hsplit : ∀ x, P.real {ω | Y ω ≤ x} = P.real {ω | Y ω < x} + P.real {ω | Y ω = x} := by
                intro x
                rw [← measureReal_union]
                · congr 1; ext ω; simp [le_iff_lt_or_eq]
                · rw [Set.disjoint_left]; intro ω h1 h2; exact absurd (show Y ω = x from h2) (ne_of_lt h1)
                · exact hY (measurableSet_singleton x)
              have hDle : ∀ z : Ω × unitInterval, P.real {ω | Y ω < Y z.1} + (z.2 : ℝ) * P.real {ω | Y ω = Y z.1}
                  ≤ P.real {ω | Y ω ≤ Y z.1} := by
                intro z
                rw [hsplit]
                have := mul_le_of_le_one_left (measureReal_nonneg (μ := P) (s := {ω | Y ω = Y z.1})) z.2.2.2
                linarith
              rcases ht0.lt_or_eq with ht0 | rfl
              swap
              · exact measureReal_nonneg
              rcases ht1.lt_or_eq with ht1 | rfl
              swap
              · have : {z : Ω × unitInterval | P.real {ω | Y ω < Y z.1} + (z.2 : ℝ) * P.real {ω | Y ω = Y z.1} ≤ 1} = Set.univ := by
                  ext z; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
                  exact (hDle z).trans measureReal_le_one
                rw [this]; simp
              have hPm : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
              have hFeq : ∀ x, P.real {ω | Y ω ≤ x} = cdf (P.map Y) x := by
                intro x
                rw [cdf_eq_real, map_measureReal_apply hY measurableSet_Iic]
                rfl
              set F := cdf (P.map Y)
              have hne : {x | t ≤ F x}.Nonempty := by
                have := (tendsto_cdf_atTop (μ := P.map Y)).eventually (lt_mem_nhds ht1)
                obtain ⟨x, hx⟩ := this.exists
                exact ⟨x, by simp only [Set.mem_setOf_eq]; linarith⟩
              have hbdd : BddBelow {x | t ≤ F x} := by
                have := (tendsto_cdf_atBot (μ := P.map Y)).eventually (gt_mem_nhds ht0)
                obtain ⟨b, hb⟩ := Filter.eventually_atBot.1 this
                refine ⟨b, fun x hx => ?_⟩
                by_contra h
                push_neg at h
                have := hb x h.le
                simp only [Set.mem_setOf_eq] at hx
                linarith
              set xs := sInf {x | t ≤ F x}
              have hc0 : t ≤ F xs := by
                have hc := ((F.right_continuous xs).mono Set.Ioi_subset_Ici_self).tendsto
                refine ge_of_tendsto hc (eventually_nhdsWithin_of_forall (fun x hx => ?_))
                obtain ⟨s, hs, hsx⟩ := exists_lt_of_csInf_lt hne hx
                exact hs.trans (F.mono hsx.le)
              have hlt : ∀ x < xs, F x < t := by
                intro x hx
                by_contra h
                push_neg at h
                exact absurd (csInf_le hbdd h) (not_le.2 hx)
              set a := P.real {ω | Y ω < xs}
              set w := P.real {ω | Y ω = xs}
              have ha : a ≤ t := by
                let sq : ℕ → Set Ω := fun k => {ω | Y ω ≤ xs - 1 / ((k:ℝ) + 1)}
                have hsq : Monotone sq := by
                  intro j k hjk ω hω
                  simp only [sq, Set.mem_setOf_eq] at hω ⊢
                  have : 1 / ((k:ℝ) + 1) ≤ 1 / ((j:ℝ) + 1) :=
                    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 1)
                  linarith
                have hU : (⋃ k, sq k) = {ω | Y ω < xs} := by
                  ext ω
                  simp only [sq, Set.mem_iUnion, Set.mem_setOf_eq]
                  constructor
                  · rintro ⟨k, hk⟩
                    have : 0 < 1 / ((k:ℝ) + 1) := by positivity
                    linarith
                  · intro h
                    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h)
                    exact ⟨k, by linarith⟩
                have ht' := tendsto_measure_iUnion_atTop (μ := P) hsq
                rw [hU] at ht'
                have : P {ω | Y ω < xs} ≤ ENNReal.ofReal t := by
                  refine le_of_tendsto' ht' (fun k => ?_)
                  show P (sq k) ≤ _
                  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) ht0.le]
                  have := hlt (xs - 1 / ((k:ℝ) + 1)) (by
                    have : 0 < 1 / ((k:ℝ) + 1) := by positivity
                    linarith)
                  rw [← hFeq] at this
                  exact this.le
                exact ENNReal.toReal_le_of_le_ofReal ht0.le this
              have haw : t ≤ a + w := by rw [← hsplit, hFeq]; exact hc0
              have hw0 : 0 ≤ w := measureReal_nonneg
              obtain ⟨c, hc0', hc1', hcw⟩ : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ a + c * w = t := by
                rcases hw0.lt_or_eq with hw | hw
                · refine ⟨(t - a) / w, div_nonneg (by linarith) hw.le, (div_le_one hw).2 (by linarith), ?_⟩
                  field_simp; ring
                · exact ⟨0, le_rfl, zero_le_one, by rw [← hw] at haw; linarith⟩
              let cc : unitInterval := ⟨c, hc0', hc1'⟩
              let R1 : Set (Ω × unitInterval) := {ω | Y ω < xs} ×ˢ Set.univ
              let R2 : Set (Ω × unitInterval) := {ω | Y ω = xs} ×ˢ Set.Iic cc
              have hR1 : Q.real R1 = a := by simp [R1, Q, measureReal_prod_prod, a]
              have hR2 : Q.real R2 = c * w := by
                simp only [R2, Q, measureReal_prod_prod]
                rw [measureReal_def (μ := (volume : Measure unitInterval)), unitInterval.volume_Iic,
                  ENNReal.toReal_ofReal hc0']
                ring
              have hdisj : Disjoint R1 R2 := by
                rw [Set.disjoint_left]
                rintro z ⟨h1, -⟩ ⟨h2, -⟩
                exact absurd (show Y z.1 = xs from h2) (ne_of_lt h1)
              have hsub : R1 ∪ R2 ⊆ {z | P.real {ω | Y ω < Y z.1} + (z.2 : ℝ) * P.real {ω | Y ω = Y z.1} ≤ t} := by
                rintro z (⟨h1, -⟩ | ⟨h2, h3⟩)
                · refine (hDle z).trans (le_trans ?_ ha)
                  exact measureReal_mono (fun ω (h : Y ω ≤ Y z.1) => lt_of_le_of_lt h h1)
                · have h2' : Y z.1 = xs := h2
                  have h3' : (z.2 : ℝ) ≤ c := h3
                  show P.real {ω | Y ω < Y z.1} + (z.2 : ℝ) * P.real {ω | Y ω = Y z.1} ≤ t
                  rw [h2']
                  have := mul_le_mul_of_nonneg_right h3' hw0
                  linarith
              have hm2 : MeasurableSet R2 := (hY (measurableSet_singleton xs)).prod measurableSet_Iic
              calc t = Q.real (R1 ∪ R2) := by rw [measureReal_union hdisj hm2, hR1, hR2]; linarith
                _ ≤ _ := measureReal_mono hsub
            have DT : ∀ Y : Ω → ℝ, Measurable Y → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
                Q.real {z | P.real {ω | Y ω < Y z.1} + (z.2 : ℝ) * P.real {ω | Y ω = Y z.1} ≤ t} = t := by
              intro Y hY t ht0 ht1
              refine le_antisymm ?_ (DTlb Y hY t ht0 ht1)
              have hphi : MeasurePreserving (fun z : Ω × unitInterval => (z.1, unitInterval.symm z.2)) Q Q :=
                (MeasurePreserving.id P).prod unitInterval.measurePreserving_symm
              have hflip : ∀ z : Ω × unitInterval,
                  P.real {ω | -Y ω < -Y z.1} + ((unitInterval.symm z.2 : unitInterval) : ℝ) * P.real {ω | -Y ω = -Y z.1}
                    = 1 - (P.real {ω | Y ω < Y z.1} + (z.2 : ℝ) * P.real {ω | Y ω = Y z.1}) := by
                intro z
                have e1 : {ω | -Y ω < -Y z.1} = {ω | Y ω ≤ Y z.1}ᶜ := by ext ω; simp
                have e2 : {ω | -Y ω = -Y z.1} = {ω | Y ω = Y z.1} := by ext ω; simp
                have e3 : P.real {ω | Y ω ≤ Y z.1} = P.real {ω | Y ω < Y z.1} + P.real {ω | Y ω = Y z.1} := by
                  rw [← measureReal_union]
                  · congr 1; ext ω; simp [le_iff_lt_or_eq]
                  · rw [Set.disjoint_left]; intro ω h1 h2; exact absurd (show Y ω = Y z.1 from h2) (ne_of_lt h1)
                  · exact hY (measurableSet_singleton _)
                rw [e1, e2, measureReal_compl (show MeasurableSet {ω | Y ω ≤ Y z.1} from hY measurableSet_Iic), e3,
                  unitInterval.coe_symm_eq]
                simp; ring
              have hlt : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
                  Q.real {z | P.real {ω | Y ω < Y z.1} + (z.2 : ℝ) * P.real {ω | Y ω = Y z.1} < s} ≤ s := by
                intro s hs0 hs1
                have hY' : Measurable (fun ω => -Y ω) := hY.neg
                have h1 := DTlb _ hY' (1 - s) (by linarith) (by linarith)
                have hms : MeasurableSet {z : Ω × unitInterval | P.real {ω | -Y ω < -Y z.1} + (z.2 : ℝ) * P.real {ω | -Y ω = -Y z.1} ≤ 1 - s} :=
                  measurableSet_le (DTm _ hY') measurable_const
                rw [← hphi.measureReal_preimage hms.nullMeasurableSet] at h1
                have hpre : (fun z : Ω × unitInterval => (z.1, unitInterval.symm z.2)) ⁻¹'
                    {z : Ω × unitInterval | P.real {ω | -Y ω < -Y z.1} + (z.2 : ℝ) * P.real {ω | -Y ω = -Y z.1} ≤ 1 - s}
                    = {z | P.real {ω | Y ω < Y z.1} + (z.2 : ℝ) * P.real {ω | Y ω = Y z.1} < s}ᶜ := by
                  ext z
                  simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_compl_iff, not_lt]
                  rw [hflip z]
                  constructor <;> intro h <;> linarith
                rw [hpre, measureReal_compl (measurableSet_lt (DTm Y hY) measurable_const)] at h1
                simp at h1
                linarith
              refine le_of_forall_pos_le_add (fun ε hε => ?_)
              by_cases h : t + ε ≤ 1
              · exact (measureReal_mono (fun z (hz : _ ≤ t) => show _ < t + ε by linarith)).trans
                  (hlt (t + ε) (by linarith) h)
              · exact measureReal_le_one.trans (by linarith)
            have hT1 : ∀ i, ∀ᵐ ω ∂P, ω ∉ A → P.real ({ω' | Xs i ω' < Xs i ω} ∩ A) = 0 := by
              intro i
              have hT := (hA i).1.2.2.2
              have hT' : ∀ᵐ z ∂(P.prod P), z.2 ∈ A → z.1 ∉ A → Xs i z.1 ≤ Xs i z.2 := by
                have := (Measure.measurePreserving_swap (μ := P) (ν := P)).quasiMeasurePreserving.ae hT
                simpa using this
              filter_upwards [Measure.ae_ae_of_ae_prod hT'] with ω hω hωA
              rw [measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
              filter_upwards [hω] with ω' h ⟨h1, h2⟩
              exact absurd (h h2 hωA) (not_le.2 h1)
            have hT2 : ∀ i, ∀ᵐ ω ∂P, ω ∈ A → P.real ({ω' | Xs i ω < Xs i ω'} \ A) = 0 := by
              intro i
              have hT := (hA i).1.2.2.2
              filter_upwards [Measure.ae_ae_of_ae_prod hT] with ω hω hωA
              rw [measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
              filter_upwards [hω] with ω' h ⟨h1, h2⟩
              exact absurd (h hωA h2) (not_le.2 h1)
            -- basic decompositions
            have hdec : ∀ i (x : ℝ),
                P.real {ω | Xs i ω < x} = P.real ({ω | Xs i ω < x} ∩ A) + P.real ({ω | Xs i ω < x} \ A) ∧
                P.real {ω | Xs i ω ≤ x} = P.real ({ω | Xs i ω ≤ x} ∩ A) + P.real ({ω | Xs i ω ≤ x} \ A) ∧
                P.real ({ω | Xs i ω ≤ x} ∩ A) = P.real ({ω | Xs i ω < x} ∩ A) + P.real ({ω | Xs i ω = x} ∩ A) ∧
                P.real ({ω | Xs i ω ≤ x} \ A) = P.real ({ω | Xs i ω < x} \ A) + P.real ({ω | Xs i ω = x} \ A) ∧
                P.real Aᶜ = P.real ({ω | Xs i ω ≤ x} \ A) + P.real ({ω | x < Xs i ω} \ A) := by
              intro i x
              have mL : MeasurableSet {ω | Xs i ω < x} := hXs i measurableSet_Iio
              have mE : MeasurableSet {ω | Xs i ω = x} := hXs i (measurableSet_singleton x)
              have mG : MeasurableSet {ω | x < Xs i ω} := hXs i measurableSet_Ioi
              refine ⟨(measureReal_inter_add_sdiff (μ := P) (s := {ω | Xs i ω < x}) hAm).symm,
                (measureReal_inter_add_sdiff (μ := P) (s := {ω | Xs i ω ≤ x}) hAm).symm, ?_, ?_, ?_⟩
              · rw [← measureReal_union _ (mE.inter hAm)]
                · congr 1; ext ω; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq]; rw [le_iff_lt_or_eq]; tauto
                · rw [Set.disjoint_left]; rintro ω ⟨h1, -⟩ ⟨h2, -⟩
                  exact absurd (show Xs i ω = x from h2) (ne_of_lt h1)
              · rw [← measureReal_union _ (mE.diff hAm)]
                · congr 1; ext ω; simp only [Set.mem_diff, Set.mem_union, Set.mem_setOf_eq]; rw [le_iff_lt_or_eq]; tauto
                · rw [Set.disjoint_left]; rintro ω ⟨h1, -⟩ ⟨h2, -⟩
                  exact absurd (show Xs i ω = x from h2) (ne_of_lt h1)
              · rw [← measureReal_union _ (mG.diff hAm)]
                · congr 1; ext ω; simp only [Set.mem_diff, Set.mem_union, Set.mem_setOf_eq, Set.mem_compl_iff]
                  constructor
                  · intro h; rcases le_or_gt (Xs i ω) x with h' | h'
                    · exact Or.inl ⟨h', h⟩
                    · exact Or.inr ⟨h', h⟩
                  · rintro (h | h) <;> exact h.2
                · rw [Set.disjoint_left]; rintro ω ⟨h1, -⟩ ⟨h2, -⟩
                  exact absurd (show Xs i ω ≤ x from h1) (not_le.2 h2)
            have hAc : P.real Aᶜ = p := by rw [measureReal_compl hAm, hAp]; simp
            have hUle : ∀ i z, U i z ≤ P.real {ω | Xs i ω ≤ Xs i z.1} := by
              intro i z
              obtain ⟨d1, d2, d3, d4, -⟩ := hdec i (Xs i z.1)
              have n1 : 0 ≤ P.real ({ω | Xs i ω = Xs i z.1} ∩ A) := measureReal_nonneg
              have n2 : 0 ≤ P.real ({ω | Xs i ω = Xs i z.1} \ A) := measureReal_nonneg
              have v1 : (z.2 : ℝ) ≤ 1 := z.2.2.2
              have v0 : 0 ≤ (z.2 : ℝ) := z.2.2.1
              have k1 := mul_le_of_le_one_left n1 v1
              have k2 := mul_le_of_le_one_left n2 v1
              simp only [U]
              split_ifs
              · nlinarith
              · have : P.real ({ω | Xs i ω < Xs i z.1} ∩ A) ≤ P.real ({ω | Xs i ω ≤ Xs i z.1} ∩ A) :=
                  measureReal_mono (Set.inter_subset_inter_left _ (fun ω (h : Xs i ω < Xs i z.1) => show Xs i ω ≤ Xs i z.1 from h.le))
                nlinarith
            have hUunif : ∀ i (t : ℝ), 0 ≤ t → t ≤ 1 → Q.real {z | U i z ≤ t} = t := by
              intro i t ht0 ht1
              let Y : Ω → ℝ := fun ω => if ω ∈ A then Real.pi + Real.arctan (Xs i ω) else Real.arctan (Xs i ω)
              have hYm : Measurable Y :=
                Measurable.ite hAm (measurable_const.add (Real.measurable_arctan.comp (hXs i)))
                  (Real.measurable_arctan.comp (hXs i))
              have hpi := Real.pi_gt_three
              have hb : ∀ y, -(Real.pi / 2) < Real.arctan y ∧ Real.arctan y < Real.pi / 2 :=
                fun y => ⟨Real.neg_pi_div_two_lt_arctan y, Real.arctan_lt_pi_div_two y⟩
              have hlt : ∀ a b : ℝ, Real.arctan a < Real.arctan b ↔ a < b := fun a b => Real.arctan_strictMono.lt_iff_lt
              have heq : ∀ a b : ℝ, Real.arctan a = Real.arctan b ↔ a = b := fun a b => Real.arctan_injective.eq_iff
              have hae : ∀ᵐ z ∂Q, U i z = P.real {ω | Y ω < Y z.1} + (z.2 : ℝ) * P.real {ω | Y ω = Y z.1} := by
                filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := volume)).ae ((hT1 i).and (hT2 i))]
                  with z hz
                obtain ⟨t1, t2⟩ := hz
                obtain ⟨d1, d2, d3, d4, d5⟩ := hdec i (Xs i z.1)
                by_cases hzA : z.1 ∈ A
                · have e1 : {ω | Y ω < Y z.1} = Aᶜ ∪ ({ω | Xs i ω < Xs i z.1} ∩ A) := by
                    ext ω
                    simp only [Y, hzA, if_true, Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff]
                    by_cases hω : ω ∈ A
                    · simp only [hω, if_true, not_true_eq_false, false_or, and_true, add_lt_add_iff_left, hlt]
                    · simp only [hω, if_false, not_false_eq_true, true_or, iff_true]
                      linarith [(hb (Xs i ω)).2, (hb (Xs i z.1)).1]
                  have e2 : {ω | Y ω = Y z.1} = {ω | Xs i ω = Xs i z.1} ∩ A := by
                    ext ω
                    simp only [Y, hzA, if_true, Set.mem_setOf_eq, Set.mem_inter_iff]
                    by_cases hω : ω ∈ A
                    · simp only [hω, if_true, and_true, add_right_inj, heq]
                    · simp only [hω, if_false, and_false, iff_false]
                      intro h
                      linarith [(hb (Xs i ω)).2, (hb (Xs i z.1)).1]
                  have hdj : Disjoint Aᶜ ({ω | Xs i ω < Xs i z.1} ∩ A) := by
                    rw [Set.disjoint_left]; intro ω h1 h2; exact h1 h2.2
                  rw [e1, e2, measureReal_union hdj ((hXs i measurableSet_Iio).inter hAm)]
                  have := t2 hzA
                  simp only [U, hzA, if_true]
                  rw [show P.real ({ω | Xs i ω ≤ Xs i z.1} ∩ A) - P.real ({ω | Xs i ω < Xs i z.1} ∩ A)
                    = P.real ({ω | Xs i ω = Xs i z.1} ∩ A) by linarith]
                  linarith
                · have e1 : {ω | Y ω < Y z.1} = {ω | Xs i ω < Xs i z.1} \ A := by
                    ext ω
                    simp only [Y, hzA, if_false, Set.mem_setOf_eq, Set.mem_diff]
                    by_cases hω : ω ∈ A
                    · simp only [hω, if_true, not_true_eq_false, and_false, iff_false, not_lt]
                      linarith [(hb (Xs i ω)).1, (hb (Xs i z.1)).2]
                    · simp only [hω, if_false, not_false_eq_true, and_true, hlt]
                  have e2 : {ω | Y ω = Y z.1} = {ω | Xs i ω = Xs i z.1} \ A := by
                    ext ω
                    simp only [Y, hzA, if_false, Set.mem_setOf_eq, Set.mem_diff]
                    by_cases hω : ω ∈ A
                    · simp only [hω, if_true, not_true_eq_false, and_false, iff_false]
                      intro h
                      linarith [(hb (Xs i ω)).1, (hb (Xs i z.1)).2]
                    · simp only [hω, if_false, not_false_eq_true, and_true, heq]
                  rw [e1, e2]
                  have := t1 hzA
                  simp only [U, hzA, if_false]
                  rw [show P.real ({ω | Xs i ω ≤ Xs i z.1} \ A) - P.real ({ω | Xs i ω < Xs i z.1} \ A)
                    = P.real ({ω | Xs i ω = Xs i z.1} \ A) by linarith]
                  linarith
              have hset : {z | U i z ≤ t} =ᵐ[Q]
                  {z | P.real {ω | Y ω < Y z.1} + (z.2 : ℝ) * P.real {ω | Y ω = Y z.1} ≤ t} := by
                filter_upwards [hae] with z hz
                change (U i z ≤ t) = _
                rw [hz]; rfl
              rw [measureReal_congr hset]
              exact DT Y hYm t ht0 ht1
            have hUX : ∀ i x, {z | U i z ≤ TailRiskSharing.VaRConv.distFn P (Xs i) x} =ᵐ[Q] {z | Xs i z.1 ≤ x} := by
              intro i x
              have hsub : {z : Ω × unitInterval | Xs i z.1 ≤ x} ⊆
                  {z | U i z ≤ TailRiskSharing.VaRConv.distFn P (Xs i) x} := by
                intro z hz
                have hz' : Xs i z.1 ≤ x := hz
                show U i z ≤ P.real {ω | Xs i ω ≤ x}
                exact (hUle i z).trans (measureReal_mono (fun ω (h : Xs i ω ≤ Xs i z.1) => show Xs i ω ≤ x from h.trans hz'))
              have h1 := hUunif i (TailRiskSharing.VaRConv.distFn P (Xs i) x) measureReal_nonneg measureReal_le_one
              have h2 : Q.real {z : Ω × unitInterval | Xs i z.1 ≤ x} = TailRiskSharing.VaRConv.distFn P (Xs i) x := by
                have : {z : Ω × unitInterval | Xs i z.1 ≤ x} = {ω | Xs i ω ≤ x} ×ˢ Set.univ := by ext z; simp
                rw [this]; simp [Q, measureReal_prod_prod, TailRiskSharing.VaRConv.distFn]
              have h3 : Q.real {z | U i z ≤ TailRiskSharing.VaRConv.distFn P (Xs i) x} ≤
                  Q.real {z : Ω × unitInterval | Xs i z.1 ≤ x} := by rw [h1, h2]
              exact (ae_eq_of_subset_of_measure_ge hsub
                ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 h3)
                (measurableSet_le ((hXs i).comp measurable_fst) measurable_const).nullMeasurableSet
                (measure_ne_top _ _)).symm
            have hUA : ∀ i, {z | U i z ≤ p} =ᵐ[Q] {z | z.1 ∉ A} := by
              intro i
              have hsub : {z : Ω × unitInterval | z.1 ∉ A} ≤ᵐ[Q] {z | U i z ≤ p} := by
                filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := volume)).ae (hT1 i)] with z hz hzA
                have hzA' : z.1 ∉ A := hzA
                have t1 := hz hzA'
                obtain ⟨d1, d2, d3, d4, d5⟩ := hdec i (Xs i z.1)
                have n2 : 0 ≤ P.real ({ω | Xs i ω = Xs i z.1} \ A) := measureReal_nonneg
                have n3 : 0 ≤ P.real ({ω | Xs i z.1 < Xs i ω} \ A) := measureReal_nonneg
                have k2 := mul_le_of_le_one_left n2 z.2.2.2
                show U i z ≤ p
                simp only [U, hzA', if_false]
                rw [show P.real ({ω | Xs i ω ≤ Xs i z.1} \ A) - P.real ({ω | Xs i ω < Xs i z.1} \ A)
                  = P.real ({ω | Xs i ω = Xs i z.1} \ A) by linarith]
                linarith
              have h1 := hUunif i p hp.1.le hp.2.le
              have h2 : Q.real {z : Ω × unitInterval | z.1 ∉ A} = p := by
                have : {z : Ω × unitInterval | z.1 ∉ A} = Aᶜ ×ˢ Set.univ := by ext z; simp
                rw [this]; simp [Q, measureReal_prod_prod, hAc]
              have h3 : Q.real {z | U i z ≤ p} ≤ Q.real {z : Ω × unitInterval | z.1 ∉ A} := by rw [h1, h2]
              exact (ae_eq_of_ae_subset_of_measure_ge hsub
                ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 h3)
                (measurable_fst hAm.compl).nullMeasurableSet (measure_ne_top _ _)).symm
            let Uv : Ω × unitInterval → Fin n → unitInterval := fun z i => ⟨U i z, hU01 i z⟩
            have hUvm : Measurable Uv := measurable_pi_lambda _ (fun i => (hUm i).subtype_mk)
            have hmarg : ∀ i, (ProbabilityMeasure.toMeasure (⟨Q, hQ1⟩ : ProbabilityMeasure (Ω × unitInterval))).map (fun z => Uv z i) = volume := by
              intro i
              change Q.map (fun z => Uv z i) = volume
              have : IsProbabilityMeasure (Q.map (fun z => Uv z i)) := Measure.isProbabilityMeasure_map (hUvm.eval).aemeasurable
              refine Measure.ext_of_Iic _ _ (fun t => ?_)
              rw [Measure.map_apply hUvm.eval measurableSet_Iic, unitInterval.volume_Iic]
              have := hUunif i t t.2.1 t.2.2
              rw [measureReal_def] at this
              rw [← this, ENNReal.ofReal_toReal (measure_ne_top _ _)]
              rfl
            let C : Copula n := Copula.ofMap ⟨Q, hQ1⟩ Uv hUvm hmarg
            have hCcdf : ∀ u : Fin n → unitInterval, C.cdf u = Q.real {z | ∀ i, U i z ≤ u i} := by
              intro u
              unfold Copula.cdf
              show (Q.map Uv).real _ = _
              rw [map_measureReal_apply hUvm measurableSet_Iic]
              rfl
            refine ⟨C, fun x => ?_, ?_⟩
            · rw [hCcdf]
              have h1 : {z | ∀ i, U i z ≤ (Set.projIcc (0:ℝ) 1 zero_le_one (TailRiskSharing.VaRConv.distFn P (Xs i) (x i)) : ℝ)}
                  =ᵐ[Q] {z : Ω × unitInterval | ∀ i, Xs i z.1 ≤ x i} := by
                have e : ∀ i, (Set.projIcc (0:ℝ) 1 zero_le_one (TailRiskSharing.VaRConv.distFn P (Xs i) (x i)) : ℝ)
                    = TailRiskSharing.VaRConv.distFn P (Xs i) (x i) := fun i => by
                  rw [Set.projIcc_of_mem]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
                simp only [e]
                have := Filter.EventuallyEq.iInter (fun i => hUX i (x i))
                simpa [Set.setOf_forall] using this
              rw [measureReal_congr h1]
              have : {z : Ω × unitInterval | ∀ i, Xs i z.1 ≤ x i} = {ω | ∀ i, Xs i ω ≤ x i} ×ˢ Set.univ := by
                ext z; simp
              rw [this]
              simp [Q, measureReal_def, Measure.prod_prod]
            · rw [hCcdf]
              have hpp : (Set.projIcc (0:ℝ) 1 zero_le_one p : ℝ) = p := by
                rw [Set.projIcc_of_mem]; exact ⟨hp.1.le, hp.2.le⟩
              simp only [hpp]
              have h1 : {z : Ω × unitInterval | ∀ i : Fin n, U i z ≤ p} =ᵐ[Q] {z | z.1 ∉ A} := by
                have := Filter.EventuallyEq.iInter (fun i => hUA i)
                have e : (⋂ i : Fin n, {z : Ω × unitInterval | z.1 ∉ A}) = {z | z.1 ∉ A} := by
                  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
                  exact Set.iInter_const _
                rw [e] at this
                simpa [Set.setOf_forall] using this
              rw [measureReal_congr h1]
              have : {z : Ω × unitInterval | z.1 ∉ A} = Aᶜ ×ˢ Set.univ := by ext z; simp
              rw [this, measureReal_def, Measure.prod_prod]
              simp only [measure_univ, mul_one]
              rw [← measureReal_def, measureReal_compl hAm, hAp]; simp
          tfae_have 5 → 1 := by
            rintro ⟨C, hC, hCp⟩
            have hPm : ∀ i, IsProbabilityMeasure (P.map (Xs i)) := fun i => Measure.isProbabilityMeasure_map (hXs i).aemeasurable
            have hFeq : ∀ i x, TailRiskSharing.VaRConv.distFn P (Xs i) x = cdf (P.map (Xs i)) x := by
              intro i x
              rw [cdf_eq_real, TailRiskSharing.VaRConv.distFn, map_measureReal_apply (hXs i) measurableSet_Iic]
              rfl
            let a : Fin n → ℝ := fun i => sInf {x | p ≤ TailRiskSharing.VaRConv.distFn P (Xs i) x}
            have ha : ∀ i, p ≤ TailRiskSharing.VaRConv.distFn P (Xs i) (a i) ∧
                ∀ x < a i, TailRiskSharing.VaRConv.distFn P (Xs i) x < p := by
              intro i
              have hai : a i = sInf {x | p ≤ cdf (P.map (Xs i)) x} := by simp only [a, hFeq]
              rw [hai]
              simp only [hFeq]
              set F := cdf (P.map (Xs i))
              have hne : {x | p ≤ F x}.Nonempty := by
                have := (tendsto_cdf_atTop (μ := P.map (Xs i))).eventually (lt_mem_nhds hp.2)
                obtain ⟨x, hx⟩ := this.exists
                exact ⟨x, by simp only [Set.mem_setOf_eq]; linarith⟩
              have hbdd : BddBelow {x | p ≤ F x} := by
                have := (tendsto_cdf_atBot (μ := P.map (Xs i))).eventually (gt_mem_nhds hp.1)
                obtain ⟨b, hb⟩ := Filter.eventually_atBot.1 this
                refine ⟨b, fun x hx => ?_⟩
                by_contra h
                push_neg at h
                have := hb x h.le
                simp only [Set.mem_setOf_eq] at hx
                linarith
              refine ⟨?_, fun x hx => ?_⟩
              · have hc := ((F.right_continuous (sInf {x | p ≤ F x})).mono Set.Ioi_subset_Ici_self).tendsto
                refine ge_of_tendsto hc (eventually_nhdsWithin_of_forall (fun x hx => ?_))
                obtain ⟨s, hs, hsx⟩ := exists_lt_of_csInf_lt hne hx
                exact hs.trans (F.mono hsx.le)
              · by_contra h
                push_neg at h
                exact absurd (csInf_le hbdd h) (not_le.2 hx)
            let D : Set Ω := ⋂ i, Xs i ⁻¹' Set.Iic (a i)
            let E : Set Ω := ⋃ i, Xs i ⁻¹' Set.Iio (a i)
            have hDm : MeasurableSet D := MeasurableSet.iInter (fun i => hXs i measurableSet_Iic)
            have hEm : MeasurableSet E := MeasurableSet.iUnion (fun i => hXs i measurableSet_Iio)
            have hD : p ≤ P.real D := by
              have h1 := hC a
              have h2 : {ω | ∀ i, Xs i ω ≤ a i} = D := by ext ω; simp only [D, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
              rw [h2] at h1
              rw [h1, ← hCp]
              unfold Copula.cdf
              exact measureReal_mono (Set.Iic_subset_Iic.2 (fun i => Set.monotone_projIcc _ (ha i).1))
            have hQ : ∀ i (t : ℝ), 0 < t → t < 1 → ∀ x,
                sInf {y | t ≤ TailRiskSharing.VaRConv.distFn P (Xs i) y} ≤ x ↔
                  t ≤ TailRiskSharing.VaRConv.distFn P (Xs i) x := by
              intro i t ht0 ht1 x
              simp only [hFeq]
              set F := cdf (P.map (Xs i))
              have hne : {x | t ≤ F x}.Nonempty := by
                have := (tendsto_cdf_atTop (μ := P.map (Xs i))).eventually (lt_mem_nhds ht1)
                obtain ⟨x, hx⟩ := this.exists
                exact ⟨x, by simp only [Set.mem_setOf_eq]; linarith⟩
              have hbdd : BddBelow {x | t ≤ F x} := by
                have := (tendsto_cdf_atBot (μ := P.map (Xs i))).eventually (gt_mem_nhds ht0)
                obtain ⟨b, hb⟩ := Filter.eventually_atBot.1 this
                refine ⟨b, fun x hx => ?_⟩
                by_contra h
                push_neg at h
                have := hb x h.le
                simp only [Set.mem_setOf_eq] at hx
                linarith
              have hc0 : t ≤ F (sInf {x | t ≤ F x}) := by
                have hc := ((F.right_continuous (sInf {x | t ≤ F x})).mono Set.Ioi_subset_Ici_self).tendsto
                refine ge_of_tendsto hc (eventually_nhdsWithin_of_forall (fun x hx => ?_))
                obtain ⟨s, hs, hsx⟩ := exists_lt_of_csInf_lt hne hx
                exact hs.trans (F.mono hsx.le)
              exact ⟨fun hx => hc0.trans (F.mono hx), fun hx => csInf_le hbdd hx⟩
            let μ := C.toMeasure
            have hmarg : ∀ i (s : Set unitInterval), MeasurableSet s →
                μ ((fun u : Fin n → unitInterval => u i) ⁻¹' s) = volume s := by
              intro i s hs
              rw [← Measure.map_apply (measurable_pi_apply i) hs]
              show (C.measure.toMeasure.map (fun x => x i)) s = _
              rw [C.marginal_eq i]
            have hgood : ∀ᵐ u ∂μ, ∀ i, 0 < (u i : ℝ) ∧ (u i : ℝ) < 1 := by
              rw [ae_all_iff]
              intro i
              have h0 : μ ((fun u : Fin n → unitInterval => u i) ⁻¹' {0, 1}) = 0 := by
                rw [hmarg i _ (Set.toFinite _).measurableSet]
                exact (Set.toFinite _).measure_zero _
              filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with u hu
              simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
              refine ⟨lt_of_le_of_ne (u i).2.1 (fun h => hu.1 (Subtype.ext h.symm)),
                lt_of_le_of_ne (u i).2.2 (fun h => hu.2 (Subtype.ext h))⟩
            let pp : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one p
            have hpp : (pp : ℝ) = p := by
              simp [pp, Set.projIcc_of_mem _ (⟨hp.1.le, hp.2.le⟩ : p ∈ Set.Icc (0:ℝ) 1)]
            have hcover : ∀ᵐ u ∂μ, ∀ i, (u i : ℝ) ≤ p → ∀ j, (u j : ℝ) ≤ p := by
              rw [ae_all_iff]
              intro i
              have hsub : Set.Iic (fun _ => pp) ⊆ {u : Fin n → unitInterval | u i ≤ pp} := fun u hu => hu i
              have hm1 : MeasurableSet {u : Fin n → unitInterval | u i ≤ pp} :=
                measurableSet_le (measurable_pi_apply i) measurable_const
              have e1 : μ.real {u : Fin n → unitInterval | u i ≤ pp} = p := by
                have := hmarg i (Set.Iic pp) measurableSet_Iic
                rw [measureReal_def]
                change (μ ((fun u : Fin n → unitInterval => u i) ⁻¹' Set.Iic pp)).toReal = p
                rw [this, unitInterval.volume_Iic, ENNReal.toReal_ofReal pp.2.1, hpp]
              have e2 : μ.real (Set.Iic (fun _ => pp)) = p := hCp
              have hz : μ ({u : Fin n → unitInterval | u i ≤ pp} \ Set.Iic (fun _ => pp)) = 0 := by
                rw [← measureReal_eq_zero_iff, measureReal_diff hsub measurableSet_Iic, e1, e2, sub_self]
              filter_upwards [measure_eq_zero_iff_ae_notMem.1 hz] with u hu hui j
              have : u ∈ Set.Iic (fun _ => pp) := by
                by_contra h
                exact hu ⟨(show u i ≤ pp from by rw [← Subtype.coe_le_coe, hpp]; exact hui), h⟩
              have := this j
              rw [← hpp]; exact this
            let q : Fin n → unitInterval → ℝ := fun i t =>
              sInf {y | (t : ℝ) ≤ TailRiskSharing.VaRConv.distFn P (Xs i) y}
            have hqm : ∀ i, Measurable (q i) := by
              intro i
              refine measurable_of_Iic (fun x => ?_)
              have : q i ⁻¹' Set.Iic x = (q i ⁻¹' Set.Iic x ∩ {0, 1}) ∪
                  ({t : unitInterval | (t : ℝ) ≤ TailRiskSharing.VaRConv.distFn P (Xs i) x} \ {0, 1}) := by
                ext t
                by_cases ht : t ∈ ({0, 1} : Set unitInterval)
                · simp [ht]
                · have ht' : 0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
                    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
                    exact ⟨lt_of_le_of_ne t.2.1 (fun h => ht.1 (Subtype.ext h.symm)),
                      lt_of_le_of_ne t.2.2 (fun h => ht.2 (Subtype.ext h))⟩
                  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_diff, ht, and_false, false_or,
                    not_false_eq_true, and_true, Set.mem_preimage, Set.mem_Iic, Set.mem_setOf_eq]
                  exact hQ i t ht'.1 ht'.2 x
              rw [this]
              exact ((Set.toFinite _).subset Set.inter_subset_right).measurableSet.union
                ((measurableSet_le measurable_subtype_coe measurable_const).diff (Set.toFinite _).measurableSet)
            let Gm : (Fin n → unitInterval) → (Fin n → ℝ) := fun u i => q i (u i)
            have hGm : Measurable Gm := measurable_pi_lambda _ (fun i => (hqm i).comp (measurable_pi_apply i))
            let Xv : Ω → Fin n → ℝ := fun ω i => Xs i ω
            have hXv : Measurable Xv := measurable_pi_lambda _ hXs
            have hlaw : P.map Xv = μ.map Gm := by
              have hgen : (inferInstance : MeasurableSpace (Fin n → ℝ)) = MeasurableSpace.generateFrom
                  (Set.pi Set.univ '' Set.pi Set.univ (fun _ => Set.range (Set.Iic : ℝ → Set ℝ))) := by
                rw [← generateFrom_pi_eq]
                · congr
                  funext i
                  exact (BorelSpace.measurable_eq).trans (borel_eq_generateFrom_Iic ℝ)
                · intro i
                  refine ⟨fun k : ℕ => Set.Iic (k : ℝ), fun k => ⟨_, rfl⟩, ?_⟩
                  ext x
                  simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
                  exact ⟨⌈x⌉₊, Nat.le_ceil x⟩
              refine ext_of_generate_finite _ hgen (IsPiSystem.pi (fun _ => isPiSystem_Iic)) ?_ ?_
              · rintro _ ⟨s, hs, rfl⟩
                choose x hx using (fun i => hs i (Set.mem_univ i))
                have hsx : Set.pi Set.univ s = Set.Iic x := by
                  rw [← Set.pi_univ_Iic]; congr; funext i; exact (hx i).symm
                rw [hsx, Measure.map_apply hXv measurableSet_Iic, Measure.map_apply hGm measurableSet_Iic]
                have h1 : Xv ⁻¹' Set.Iic x = {ω | ∀ i, Xs i ω ≤ x i} := by
                  ext ω; simp [Xv, Pi.le_def]
                have h2 : Gm ⁻¹' Set.Iic x =ᵐ[μ] Set.Iic (fun i => Set.projIcc (0 : ℝ) 1 zero_le_one
                    (TailRiskSharing.VaRConv.distFn P (Xs i) (x i))) := by
                  filter_upwards [hgood] with u hu
                  apply propext
                  simp only [Set.mem_preimage, Set.mem_Iic, Pi.le_def, Gm, q]
                  refine forall_congr' (fun i => ?_)
                  rw [hQ i _ (hu i).1 (hu i).2, ← Subtype.coe_le_coe]
                  show _ ↔ _ ≤ ((Set.projIcc (0:ℝ) 1 zero_le_one
                    (TailRiskSharing.VaRConv.distFn P (Xs i) (x i)) : unitInterval) : ℝ)
                  rw [Set.projIcc_of_mem]
                  exact ⟨measureReal_nonneg, measureReal_le_one⟩
                rw [measure_congr h2, h1]
                have := hC x
                unfold Copula.cdf at this
                rw [measureReal_def, measureReal_def] at this
                exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this
              · rw [Measure.map_apply hXv MeasurableSet.univ, Measure.map_apply hGm MeasurableSet.univ]
                simp
            let S : Set (Fin n → ℝ) := ⋃ i, (fun y => y i) ⁻¹' Set.Iio (a i)
            let T : Set (Fin n → ℝ) := ⋂ i, (fun y => y i) ⁻¹' Set.Iic (a i)
            have hSm : MeasurableSet S := MeasurableSet.iUnion (fun i => measurable_pi_apply i measurableSet_Iio)
            have hTm : MeasurableSet T := MeasurableSet.iInter (fun i => measurable_pi_apply i measurableSet_Iic)
            have hES : E = Xv ⁻¹' S := by ext ω; simp [E, S, Xv]
            have hDT : D = Xv ⁻¹' T := by ext ω; simp [D, T, Xv]
            -- key a.e. facts on the copula side
            have hlow : ∀ i (t : unitInterval), 0 < (t : ℝ) → (t : ℝ) < 1 → q i t < a i → (t : ℝ) ≤ p := by
              intro i t h0 h1 hlt
              by_contra hgt
              push_neg at hgt
              have : a i ≤ q i t := (hQ i p hp.1 hp.2 _).2 (le_trans (by linarith)
                ((hQ i t h0 h1 _).1 le_rfl))
              linarith
            have hup : ∀ i (t : unitInterval), 0 < (t : ℝ) → (t : ℝ) < 1 → (t : ℝ) ≤ p → q i t ≤ a i := by
              intro i t h0 h1 hle
              exact (hQ i t h0 h1 _).2 (hle.trans ((hQ i p hp.1 hp.2 _).1 le_rfl))
            have hE1 : P.real E ≤ p := by
              have : P E ≤ ENNReal.ofReal p := by
                rw [hES, ← Measure.map_apply hXv hSm, hlaw, Measure.map_apply hGm hSm]
                have hsub : Gm ⁻¹' S ≤ᵐ[μ] Set.Iic (fun _ => pp) := by
                  filter_upwards [hgood, hcover] with u hu hc
                  intro hmem
                  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (show Gm u ∈ S from hmem)
                  change q i (u i) < a i at hi
                  have := hc i (hlow i (u i) (hu i).1 (hu i).2 hi)
                  intro j
                  rw [← Subtype.coe_le_coe, hpp]
                  exact this j
                calc μ (Gm ⁻¹' S) ≤ μ (Set.Iic (fun _ => pp)) := measure_mono_ae hsub
                  _ = ENNReal.ofReal p := by
                    rw [← hCp]; unfold Copula.cdf; rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
              exact ENNReal.toReal_le_of_le_ofReal hp.1.le this
            have hE2 : ∀ᵐ ω ∂P, ω ∉ E \ D := by
              rw [← measure_eq_zero_iff_ae_notMem, hES, hDT, ← Set.preimage_diff,
                ← Measure.map_apply hXv (hSm.diff hTm), hlaw, Measure.map_apply hGm (hSm.diff hTm),
                measure_eq_zero_iff_ae_notMem]
              filter_upwards [hgood, hcover] with u hu hc
              rintro ⟨hmem, hnot⟩
              obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (show Gm u ∈ S from hmem)
              change q i (u i) < a i at hi
              have := hc i (hlow i (u i) (hu i).1 (hu i).2 hi)
              apply hnot
              simp only [T, Set.mem_preimage, Set.mem_iInter, Set.mem_Iic, Gm]
              intro j
              exact hup j (u j) (hu j).1 (hu j).2 (this j)
            obtain ⟨B, hBm, hEB, hBD, hBp⟩ := sierp (E ∩ D) D (hEm.inter hDm) hDm Set.inter_subset_right p
              ((measureReal_mono Set.inter_subset_left).trans hE1) hD
            have hAc : P.real Bᶜ = 1 - p := by rw [measureReal_compl hBm, hBp]; simp
            refine ⟨Bᶜ, fun i => ⟨⟨hBm.compl, by rw [hAc]; linarith [hp.2], by rw [hAc]; linarith [hp.1], ?_⟩, hAc⟩⟩
            filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := P)).ae hE2] with z hz h1 h2
            simp only [Set.mem_compl_iff, not_not] at h1 h2
            have hz2 : Xs i z.2 ≤ a i := by
              have := hBD h2
              simp only [D, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic] at this
              exact this i
            have hz1 : a i ≤ Xs i z.1 := by
              by_contra hlt
              push_neg at hlt
              have hzE : z.1 ∈ E := Set.mem_iUnion.2 ⟨i, hlt⟩
              have hzD : z.1 ∈ D := by
                by_contra hD'
                exact hz ⟨hzE, hD'⟩
              exact h1 (hEB ⟨hzE, hzD⟩)
            linarith
          tfae_finish
