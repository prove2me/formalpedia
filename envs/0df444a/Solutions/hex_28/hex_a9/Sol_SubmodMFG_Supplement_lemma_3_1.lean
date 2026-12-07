-- Prove2me | solution 1 for SubmodMFG.Supplement.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:49:06.017077+00:00
-- url     : https://prove2.me/submissions/fe9bc500-b4ce-4c56-96c6-5955146e9f7a

import Mathlib
import Definitions.hex_f3.hex_1a.Def_SubmodMFG_Supplement_SubProb

open SubmodMFG
open SubmodMFG.Supplement

/-- **Lemma 3.1** — bounded monotone sequences of sub-probability measures converge weakly to
their supremum (infimum) for `≤st`.
Dianetti, Ferrari, Fischer, Nendel, *A Unifying Framework for Submodular Mean Field Games*,
arXiv:2201.07850v1, §3, Lemma 3.1, p.9: "Every bounded and nondecreasing or nonincreasing
sequence (µⁿ)ₙ∈ℕ ⊂ M≤1 converges weakly to its supremum or infimum w.r.t. ≤st, respectively."

**Formalization Note.** "Bounded" is bounded above and below for `≤st`. Each clause asserts that
the supremum (infimum) of the range exists and that the sequence converges weakly, in the sense
of `WeakConv` (pointwise convergence of survival functions at continuity points of the limit,
the characterization of p.9), to it. -/
theorem solution :
    (∀ μ : ℕ → SubProb, BddAbove (Set.range μ) → BddBelow (Set.range μ) → Monotone μ →
      (∃ b, IsLUB (Set.range μ) b) ∧ ∀ b, IsLUB (Set.range μ) b → WeakConv μ b) ∧
    (∀ μ : ℕ → SubProb, BddAbove (Set.range μ) → BddBelow (Set.range μ) → Antitone μ →
      (∃ b, IsGLB (Set.range μ) b) ∧ ∀ b, IsGLB (Set.range μ) b → WeakConv μ b) := by
        open Filter Topology Set MeasureTheory in (
        have hfin : ∀ (μ : SubProb) (s : ℝ), μ.1 (Ioi s) ≠ ⊤ := fun μ s =>
          ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono (subset_univ _)).trans μ.2)
        have hle1 : ∀ (μ : SubProb) (s : ℝ), survival μ s ≤ 1 := fun μ s => by
          unfold survival
          have := (measure_mono (μ := μ.1) (subset_univ (Ioi s))).trans μ.2
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
        have hnn : ∀ (μ : SubProb) (s : ℝ), 0 ≤ survival μ s := fun μ s => ENNReal.toReal_nonneg
        have hleiff : ∀ μ ν : SubProb, μ ≤ ν ↔ ∀ s, survival μ s ≤ survival ν s := fun μ ν => by
          constructor
          · intro h s; exact ENNReal.toReal_mono (hfin ν s) (h s)
          · intro h s; exact (ENNReal.toReal_le_toReal (hfin μ s) (hfin ν s)).1 (h s)
        have hanti : ∀ μ : SubProb, Antitone (survival μ) := fun μ a b hab =>
          ENNReal.toReal_mono (hfin μ a) (measure_mono (Ioi_subset_Ioi hab))
        have hrc : ∀ (μ : SubProb) (x ε : ℝ), 0 < ε → ∃ t, x < t ∧ survival μ x - ε < survival μ t := by
          intro μ x ε hε
          have hU : Ioi x = ⋃ n : ℕ, Ioi (x + 1 / ((n:ℝ) + 1)) := by
            ext y; simp only [mem_Ioi, mem_iUnion]
            constructor
            · intro hy
              obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
              exact ⟨n, by linarith⟩
            · rintro ⟨n, hn⟩
              have : (0:ℝ) < 1 / ((n:ℝ)+1) := by positivity
              linarith
          have hmono : Monotone fun n : ℕ => Ioi (x + 1 / ((n:ℝ) + 1)) := by
            intro m n hmn
            apply Ioi_subset_Ioi
            have : (m:ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hmn
            have := one_div_le_one_div_of_le (by positivity) this
            linarith
          have ht := tendsto_measure_iUnion_atTop (μ := μ.1) hmono
          rw [← hU] at ht
          have ht2 := (ENNReal.tendsto_toReal (hfin μ x)).comp ht
          obtain ⟨n, hn⟩ := (ht2.eventually (lt_mem_nhds (show survival μ x - ε < survival μ x by linarith))).exists
          refine ⟨x + 1 / ((n:ℝ)+1), ?_, hn⟩
          have : (0:ℝ) < 1 / ((n:ℝ)+1) := by positivity
          linarith
        have htop : ∀ μ : SubProb, Tendsto (survival μ) atTop (𝓝 0) := by
          intro μ
          have h := tendsto_measure_iInter_atTop (μ := μ.1) (s := fun r : ℝ => Ioi r)
            (fun i => measurableSet_Ioi.nullMeasurableSet) (fun a b hab => Ioi_subset_Ioi hab) ⟨0, hfin μ 0⟩
          have he : (⋂ r : ℝ, Ioi r) = ∅ := by
            ext y; simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
            exact ⟨y + 1, by linarith⟩
          rw [he, measure_empty] at h
          have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
          rw [ENNReal.toReal_zero] at h2
          exact h2
        have hcont : ∀ G : ℝ → ℝ, Antitone G → (∀ x ε, 0 < ε → ∃ t, x < t ∧ G x - ε < G t) →
            ∀ x, ContinuousWithinAt G (Ici x) x := by
          intro G hG hrcG x
          rw [Metric.continuousWithinAt_iff]
          intro ε hε
          obtain ⟨t, hxt, ht⟩ := hrcG x ε hε
          refine ⟨t - x, by linarith, fun {y} hy hyd => ?_⟩
          rw [Real.dist_eq] at hyd ⊢
          have hy' : x ≤ y := hy
          have h1 : G y ≤ G x := hG hy'
          have h2 : G t ≤ G y := hG (by rw [abs_of_nonneg (by linarith)] at hyd; linarith)
          rw [abs_of_nonpos (by linarith)]; linarith
        have hconstr : ∀ G : ℝ → ℝ, Antitone G → (∀ x ε, 0 < ε → ∃ t, x < t ∧ G x - ε < G t) →
            Tendsto G atTop (𝓝 0) → (∀ x, 0 ≤ G x) → (∀ x, G x ≤ 1) →
            ∃ ν : SubProb, ∀ s, survival ν s = G s := by
          intro G hG hrcG hGtop hGnn hG1
          let f : StieltjesFunction ℝ := ⟨fun x => -G x, fun a b hab => neg_le_neg (hG hab),
            fun x => (hcont G hG hrcG x).neg⟩
          have hfx : ∀ x, f x = -G x := fun x => rfl
          have hftop : Tendsto f atTop (𝓝 0) := by
            have := hGtop.neg; simp only [neg_zero] at this; exact this
          have hbb : BddBelow (range f) := ⟨-1, by rintro _ ⟨x, rfl⟩; rw [hfx]; linarith [hG1 x]⟩
          have hfbot : Tendsto f atBot (𝓝 (⨅ x, f x)) := tendsto_atBot_ciInf f.mono hbb
          have huniv := f.measure_univ hfbot hftop
          have hinf : -1 ≤ ⨅ x, f x := le_ciInf fun x => by rw [hfx]; linarith [hG1 x]
          refine ⟨⟨f.measure, ?_⟩, fun s => ?_⟩
          · rw [huniv]
            calc ENNReal.ofReal (0 - ⨅ x, f x) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by linarith)
              _ = 1 := ENNReal.ofReal_one
          · show (f.measure (Ioi s)).toReal = G s
            rw [f.measure_Ioi hftop s, hfx, zero_sub, neg_neg, ENNReal.toReal_ofReal (hGnn s)]
        refine ⟨?_, ?_⟩
        · intro μ hA _ hmono
          obtain ⟨β, hβ⟩ := hA
          set G : ℝ → ℝ := fun s => ⨆ n, survival (μ n) s with hG
          have hbdd : ∀ s, BddAbove (range fun n => survival (μ n) s) :=
            fun s => ⟨1, by rintro _ ⟨n, rfl⟩; exact hle1 _ _⟩
          have hFG : ∀ n s, survival (μ n) s ≤ G s := fun n s => le_ciSup (hbdd s) n
          have hGanti : Antitone G := fun a b hab => ciSup_mono (hbdd a) (fun n => hanti _ hab)
          have hGrc : ∀ x ε, 0 < ε → ∃ t, x < t ∧ G x - ε < G t := by
            intro x ε hε
            obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup (show G x - ε/2 < G x by linarith)
            obtain ⟨t, hxt, ht⟩ := hrc (μ n) x (ε/2) (by linarith)
            exact ⟨t, hxt, by linarith [hFG n t]⟩
          have hGβ : ∀ s, G s ≤ survival β s :=
            fun s => ciSup_le fun n => (hleiff _ _).1 (hβ ⟨n, rfl⟩) s
          have hGnn : ∀ s, 0 ≤ G s := fun s => (hnn (μ 0) s).trans (hFG 0 s)
          have hGtop : Tendsto G atTop (𝓝 0) :=
            tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htop β) hGnn hGβ
          have hG1 : ∀ s, G s ≤ 1 := fun s => ciSup_le fun n => hle1 _ _
          obtain ⟨ν, hν⟩ := hconstr G hGanti hGrc hGtop hGnn hG1
          have hνub : ν ∈ upperBounds (range μ) := by
            rintro _ ⟨n, rfl⟩; exact (hleiff _ _).2 fun s => (hν s).symm ▸ hFG n s
          refine ⟨⟨ν, hνub, fun b hb => (hleiff _ _).2 fun s => ?_⟩, ?_⟩
          · rw [hν s]; exact ciSup_le fun n => (hleiff _ _).1 (hb ⟨n, rfl⟩) s
          intro b hb s _
          have hbs : survival b s = G s := le_antisymm
            (by rw [← hν s]; exact (hleiff _ _).1 (hb.2 hνub) s)
            (ciSup_le fun n => (hleiff _ _).1 (hb.1 ⟨n, rfl⟩) s)
          rw [hbs]
          exact tendsto_atTop_ciSup (fun m n hmn => (hleiff _ _).1 (hmono hmn) s) (hbdd s)
        · intro μ _ _ hmono
          set H : ℝ → ℝ := fun s => ⨅ n, survival (μ n) s with hH
          have hbddH : ∀ s, BddBelow (range fun n => survival (μ n) s) :=
            fun s => ⟨0, by rintro _ ⟨n, rfl⟩; exact hnn _ _⟩
          have hHF : ∀ n s, H s ≤ survival (μ n) s := fun n s => ciInf_le (hbddH s) n
          have hHanti : Antitone H := fun a b hab => ciInf_mono (hbddH b) (fun n => hanti _ hab)
          have hHnn : ∀ s, 0 ≤ H s := fun s => le_ciInf fun n => hnn _ _
          set K : ℝ → ℝ := fun s => ⨆ t : Ioi s, H t.1 with hK
          have hbddK : ∀ s, BddAbove (range fun t : Ioi s => H t.1) := by
            intro s
            refine ⟨1, ?_⟩
            rintro _ ⟨t, rfl⟩
            exact (hHF 0 (t : ℝ)).trans (hle1 _ _)
          have hHK : ∀ s t, s < t → H t ≤ K s := fun s t h => le_ciSup (hbddK s) (⟨t, h⟩ : Ioi s)
          have hKH : ∀ s, K s ≤ H s := fun s => ciSup_le fun t => hHanti (le_of_lt t.2)
          have hKanti : Antitone K := fun a b hab =>
            ciSup_le fun t => hHK a t (lt_of_le_of_lt hab t.2)
          have hKrc : ∀ x ε, 0 < ε → ∃ t, x < t ∧ K x - ε < K t := by
            intro x ε hε
            obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup (show K x - ε < K x by linarith)
            have ht2 : x < (t:ℝ) := t.2
            refine ⟨(x + t) / 2, by linarith, ?_⟩
            exact lt_of_lt_of_le ht (hHK _ _ (by linarith))
          have hKnn : ∀ s, 0 ≤ K s := fun s => (hHnn (s+1)).trans (hHK s (s+1) (by linarith))
          have hK1 : ∀ s, K s ≤ 1 := fun s => ((hKH s).trans (hHF 0 s)).trans (hle1 _ _)
          have hKtop : Tendsto K atTop (𝓝 0) :=
            tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htop (μ 0)) hKnn
              (fun s => (hKH s).trans (hHF 0 s))
          obtain ⟨ν, hν⟩ := hconstr K hKanti hKrc hKtop hKnn hK1
          have hνlb : ν ∈ lowerBounds (range μ) := by
            rintro _ ⟨n, rfl⟩; exact (hleiff _ _).2 fun s => (hν s).symm ▸ ((hKH s).trans (hHF n s))
          have hbK : ∀ b, b ∈ lowerBounds (range μ) → ∀ s, survival b s ≤ K s := by
            intro b hb s
            apply le_of_forall_pos_lt_add
            intro ε hε
            obtain ⟨t, hst, ht⟩ := hrc b s ε hε
            have : survival b t ≤ H t := le_ciInf fun n => (hleiff _ _).1 (hb ⟨n, rfl⟩) t
            linarith [hHK s t hst]
          refine ⟨⟨ν, hνlb, fun b hb => (hleiff _ _).2 fun s => ?_⟩, ?_⟩
          · rw [hν s]; exact hbK b hb s
          intro b hb s hc
          have hbs : survival b = K := funext fun s => le_antisymm (hbK b hb.1 s)
            (by rw [← hν s]; exact (hleiff _ _).1 (hb.2 hνlb) s)
          rw [hbs] at hc ⊢
          have hHs : H s = K s := by
            refine le_antisymm ?_ (hKH s)
            refine ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio s))) ?_
            exact eventually_nhdsWithin_of_forall (s := Iio s) fun t ht => hHK t s ht
          rw [← hHs]
          exact tendsto_atTop_ciInf (fun m n hmn => (hleiff _ _).1 (hmono hmn) s) (hbddH s)
        )
