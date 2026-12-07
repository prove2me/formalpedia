-- Prove2me | solution 1 for MPBSelect.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:16:16.453651+00:00
-- url     : https://prove2.me/submissions/caf8d8ec-1f0f-4ff7-9a85-39ba67c1ae13

import Mathlib
import Definitions.hex_ec.hex_44.Def_MPBSelect_Supplement_Sequential

open Filter MeasureTheory

open MPBSelect
open MPBSelect.Supplement

/-- **Theorem 4 (almost-sure consistency of Algorithm 1).**
Kim, Kim, Song, *Selection of the Most Probable Best*, arXiv:2207.07533v2, Theorem 4,
p.22, for the complete run relation of Algorithm 1 on pp.22--23.

The tie-broken MPB returned by Algorithm 1 equals the true unique MPB eventually, almost surely. -/
theorem solution {k B : ℕ} (P : MPBSelect.Problem k B) (D : SequentialData P)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ ‹MeasurableSpace Ω›)
    (Y : Fin k → Fin B → ℕ → Ω → ℝ)
    (N : ℕ → Ω → Fin k → Fin B → ℕ)
    (istar : ℕ → Ω → Fin k) (selected decision : ℕ → Ω → Fin k × Fin B)
    (hRun : IsAlgorithm1Run P D μ F Y N istar selected decision) :
    ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, istar t ω = P.istar := by
      have hSLLN : ∀ᵐ ω ∂μ, ∀ i b, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • (∑ r ∈ Finset.range n, Y i b r ω)) atTop
          (nhds (P.y i b)) := by
        obtain ⟨hG, hI⟩ := hRun.experiment.gaussian
        rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro b
        have hmeas := fun r => (hG i b r).1
        have hmap := fun r => (hG i b r).2
        have hint : Integrable (Y i b 0) μ := by
          have : Integrable id (Measure.map (Y i b 0) μ) := by
            rw [hmap 0]; exact (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
          exact (integrable_map_measure aestronglyMeasurable_id (hmeas 0).aemeasurable).mp this
        have hmean : ∫ ω, Y i b 0 ω ∂μ = P.y i b := by
          have := integral_map (μ := μ) (hmeas 0).aemeasurable (f := id) aestronglyMeasurable_id
          simp only [id] at this
          rw [← this, hmap 0]; exact ProbabilityTheory.integral_id_gaussianReal
        have hind : Pairwise (fun r s => ProbabilityTheory.IndepFun (Y i b r) (Y i b s) μ) := by
          intro r s hrs
          have := hI.indepFun (i := ((i, b), r)) (j := ((i, b), s)) (by simpa using hrs)
          exact this
        have hid : ∀ r, ProbabilityTheory.IdentDistrib (Y i b r) (Y i b 0) μ μ := fun r =>
          ⟨(hmeas r).aemeasurable, (hmeas 0).aemeasurable, by rw [hmap r, hmap 0]⟩
        have := ProbabilityTheory.strong_law_ae (fun r => Y i b r) hint hind hid
        rw [hmean] at this
        exact this

      have hNoTie : ∀ᵐ ω ∂μ, ∀ i b (n : ℕ) j,
          (D.priorPrec i b * D.priorMean i b +
            (∑ r ∈ Finset.range (n+1), Y i b r ω) / P.lam i b ^ 2) /
            (D.priorPrec i b + ((n + 1 : ℕ) : ℝ) / P.lam i b ^ 2) ≠ P.y j b := by
        obtain ⟨hG, hI⟩ := hRun.experiment.gaussian
        have hatom : ∀ i b (n : ℕ) (a : ℝ),
            μ {ω | ∑ r ∈ Finset.range (n+1), Y i b r ω = a} = 0 := by
          intro i b n a
          have hmeas := fun r => (hG i b r).1
          have hI' : ProbabilityTheory.iIndepFun (fun r => Y i b r) μ := by
            have := hI.precomp (g := fun r : ℕ => ((i, b), r)) (by intro r s h; simpa using h)
            exact this
          have hv : (⟨P.lam i b ^ 2, sq_nonneg _⟩ : NNReal) ≠ 0 := by
            intro h
            have h2 : ((⟨P.lam i b ^ 2, sq_nonneg _⟩ : NNReal) : ℝ) = 0 := by rw [h]; rfl
            have := P.lam_pos i b
            exact absurd h2 (by positivity)
          let v : NNReal := ⟨P.lam i b ^ 2, sq_nonneg _⟩
          have hlaw : ∀ n : ℕ, ∃ m : ℝ, ∃ w : NNReal, w ≠ 0 ∧
              Measure.map (∑ r ∈ Finset.range (n+1), Y i b r) μ = ProbabilityTheory.gaussianReal m w := by
            intro n
            induction n with
            | zero => exact ⟨_, _, hv, by simpa using (hG i b 0).2⟩
            | succ n ih =>
              obtain ⟨m, w, hw, hmw⟩ := ih
              refine ⟨m + P.y i b, w + v, ?_, ?_⟩
              · intro h
                exact hw (nonpos_iff_eq_zero.mp (h ▸ le_self_add))
              · rw [Finset.sum_range_succ]
                apply ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun
                · exact hI'.indepFun_finsetSum_of_notMem hmeas (by simp)
                · exact hmw
                · exact (hG i b (n+1)).2
          obtain ⟨m, w, hw, hmw⟩ := hlaw n
          have hSm : Measurable (∑ r ∈ Finset.range (n+1), Y i b r) :=
            by
              have h := Finset.measurable_sum (Finset.range (n+1)) (fun r _ => hmeas r)
              convert h using 1; ext ω; simp [Finset.sum_apply]
          have : {ω | ∑ r ∈ Finset.range (n+1), Y i b r ω = a} =
              (∑ r ∈ Finset.range (n+1), Y i b r) ⁻¹' {a} := by
            ext ω; simp [Finset.sum_apply]
          rw [this, ← Measure.map_apply hSm (measurableSet_singleton a), hmw]
          exact ProbabilityTheory.gaussianReal_absolutelyContinuous m hw (Real.volume_singleton)
        rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro b; rw [ae_all_iff]; intro n
        rw [ae_all_iff]; intro j
        rw [ae_iff]
        apply measure_mono_null _ (hatom i b n
          ((P.y j b * (D.priorPrec i b + ((n + 1 : ℕ) : ℝ) / P.lam i b ^ 2) -
            D.priorPrec i b * D.priorMean i b) * P.lam i b ^ 2))
        intro ω hω
        simp only [Set.mem_setOf_eq, not_not] at hω ⊢
        have hl := P.lam_pos i b
        have hp := D.priorPrec_nonneg i b
        have hden : 0 < D.priorPrec i b + ((n + 1 : ℕ) : ℝ) / P.lam i b ^ 2 := by positivity
        rw [div_eq_iff hden.ne'] at hω
        rw [← hω]
        field_simp
        ring

      have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) P.two_le_k
      filter_upwards [hSLLN, hNoTie] with ω hLLN hNT
      obtain ⟨m, hm⟩ : ∃ m : ℕ → Fin k → Fin B → ℝ,
          m = fun t i b => posteriorMean P D Y N t ω i b := ⟨_, rfl⟩
      obtain ⟨M, hM⟩ : ∃ M : ℕ → Fin B → Fin k, M = fun t => plugInMapping P (m t) := ⟨_, rfl⟩
      have houter : ∀ t, IsTieBrokenMPB P (m t) (N t ω) (M t) (istar t ω) := by
        intro t; subst hM; subst hm; exact hRun.outer t ω
      have hsel : ∀ t, IsMinPair P (m t) (N t ω) (M t) (istar t ω) (selected t ω) := by
        intro t; subst hM; subst hm; exact hRun.select t ω
      have hdec : ∀ t, decision t ω = nextPair P (N t ω) (M t) (istar t ω) (selected t ω) := by
        intro t; subst hM; subst hm; exact hRun.decide t ω
      have hupd : ∀ t i b, N (t+1) ω i b = N t ω i b + if decision t ω = (i, b) then 1 else 0 :=
        fun t i b => hRun.update t ω i b
      have hmin : ∀ t b j, m t (M t b) b ≤ m t j b := by
        intro t b j; subst hM
        exact (Classical.choose_spec (Finset.exists_min_image Finset.univ (fun i => m t i b)
          ⟨⟨0, hk⟩, Finset.mem_univ _⟩)).2 j (Finset.mem_univ j)
      have hmval : ∀ t i b, m t i b = (D.priorPrec i b * D.priorMean i b +
          (∑ r ∈ Finset.range (N t ω i b), Y i b r ω) / P.lam i b ^ 2) /
          (D.priorPrec i b + ((N t ω i b : ℕ) : ℝ) / P.lam i b ^ 2) := by
        intro t i b; subst hm; rfl
      have hn0 : ∀ t i b, D.n0 ≤ N t ω i b := by
        intro t; induction t with
        | zero => intro i b; rw [hRun.init]
        | succ t ih => intro i b; rw [hupd]; exact le_add_right (ih i b)
      have hNpos : ∀ t i b, (0 : ℝ) < (N t ω i b : ℝ) := by
        intro t i b; exact_mod_cast lt_of_lt_of_le D.n0_pos (hn0 t i b)
      have hmono : ∀ i b, Monotone (fun t => N t ω i b) := fun i b =>
        monotone_nat_of_le_succ (fun t => by rw [hupd]; exact Nat.le_add_right _ _)
      have hlam2 : ∀ i b, 0 < P.lam i b ^ 2 := fun i b => by have := P.lam_pos i b; positivity
      obtain ⟨S, hS⟩ : ∃ S : Fin k → Fin B → Prop, S = fun i b => ∀ C : ℕ, ∃ t, C ≤ N t ω i b :=
        ⟨_, rfl⟩
      have hStend : ∀ i b, S i b → Tendsto (fun t => N t ω i b) atTop atTop := by
        intro i b h; subst hS
        exact tendsto_atTop_atTop_of_monotone (hmono i b) h
      have hTconst : ∀ i b, ¬ S i b → ∃ c, ∀ᶠ t in atTop, N t ω i b = c := by
        intro i b h; subst hS; push_neg at h
        obtain ⟨C, hC⟩ := h
        have hbdd : BddAbove (Set.range (fun t => N t ω i b)) :=
          ⟨C, by rintro _ ⟨t, rfl⟩; exact (hC t).le⟩
        obtain ⟨t1, ht1⟩ := Nat.sSup_mem (Set.range_nonempty _) hbdd
        refine ⟨N t1 ω i b, eventually_atTop.2 ⟨t1, fun t ht => le_antisymm ?_ (hmono i b ht)⟩⟩
        have ht1' : N t1 ω i b = sSup (Set.range (fun t => N t ω i b)) := ht1
        rw [ht1']; exact le_csSup hbdd ⟨t, rfl⟩
      choose! cT hcT using hTconst
      have hTns : ∀ i b, ¬ S i b → ∀ᶠ t in atTop, decision t ω ≠ (i, b) := by
        intro i b h
        filter_upwards [hcT i b h, (tendsto_add_atTop_nat 1).eventually (hcT i b h)] with t h1 h2 hd
        have := hupd t i b
        rw [if_pos hd, h1, h2] at this; omega
      have hSfreq : ∀ i b, S i b → ∃ᶠ t in atTop, decision t ω = (i, b) := by
        intro i b h
        by_contra hc
        rw [not_frequently] at hc
        obtain ⟨t1, ht1⟩ := eventually_atTop.1 hc
        have hle : ∀ t, N t ω i b ≤ N t1 ω i b := by
          intro t
          rcases le_total t t1 with h' | h'
          · exact hmono i b h'
          · induction t, h' using Nat.le_induction with
            | base => exact le_rfl
            | succ n hn ih => rw [hupd, if_neg (ht1 n hn)]; simpa using ih
        subst hS
        obtain ⟨t, ht⟩ := h (N t1 ω i b + 1)
        have := hle t; omega
      have hVlim : ∀ i b, Tendsto (fun n : ℕ => (D.priorPrec i b * D.priorMean i b +
          (∑ r ∈ Finset.range n, Y i b r ω) / P.lam i b ^ 2) /
          (D.priorPrec i b + (n : ℝ) / P.lam i b ^ 2)) atTop (nhds (P.y i b)) := by
        intro i b
        have hl := hlam2 i b
        have h1 := hLLN i b
        have h2 : Tendsto (fun n : ℕ => (D.priorPrec i b * D.priorMean i b * (n:ℝ)⁻¹ +
            ((n : ℝ)⁻¹ • (∑ r ∈ Finset.range n, Y i b r ω)) / P.lam i b ^ 2) /
            (D.priorPrec i b * (n:ℝ)⁻¹ + 1 / P.lam i b ^ 2)) atTop
            (nhds ((D.priorPrec i b * D.priorMean i b * 0 + P.y i b / P.lam i b ^ 2) /
              (D.priorPrec i b * 0 + 1 / P.lam i b ^ 2))) := by
          apply Tendsto.div _ _ (by rw [mul_zero, zero_add]; exact one_div_ne_zero hl.ne')
          · exact ((tendsto_const_nhds.mul tendsto_inv_atTop_nhds_zero_nat).add (h1.div_const _))
          · exact (tendsto_const_nhds.mul tendsto_inv_atTop_nhds_zero_nat).add tendsto_const_nhds
        have h3 : (D.priorPrec i b * D.priorMean i b * 0 + P.y i b / P.lam i b ^ 2) /
            (D.priorPrec i b * 0 + 1 / P.lam i b ^ 2) = P.y i b := by
          have hl0 : P.lam i b ≠ 0 := (P.lam_pos i b).ne'
          rw [mul_zero, mul_zero, zero_add, zero_add]; field_simp
        rw [h3] at h2
        apply h2.congr'
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn' : (0:ℝ) < n := by exact_mod_cast hn
        simp only [smul_eq_mul]
        field_simp
      obtain ⟨L, hLdef⟩ : ∃ L : Fin k → Fin B → ℝ, ∀ i b, (S i b → L i b = P.y i b) ∧ (¬ S i b →
          L i b = (D.priorPrec i b * D.priorMean i b + (∑ r ∈ Finset.range (cT i b), Y i b r ω) /
            P.lam i b ^ 2) / (D.priorPrec i b + ((cT i b : ℕ) : ℝ) / P.lam i b ^ 2)) := by
        classical
        exact ⟨fun i b => if S i b then P.y i b else
          (D.priorPrec i b * D.priorMean i b + (∑ r ∈ Finset.range (cT i b), Y i b r ω) /
            P.lam i b ^ 2) / (D.priorPrec i b + ((cT i b : ℕ) : ℝ) / P.lam i b ^ 2),
          fun i b => ⟨fun h => if_pos h, fun h => if_neg h⟩⟩
      have hLS : ∀ i b, S i b → L i b = P.y i b := fun i b h => (hLdef i b).1 h
      have hLTev : ∀ i b, ¬ S i b → ∀ᶠ t in atTop, m t i b = L i b := by
        intro i b h
        filter_upwards [hcT i b h] with t ht
        rw [hmval, ht, (hLdef i b).2 h]
      have hmL : ∀ i b, Tendsto (fun t => m t i b) atTop (nhds (L i b)) := by
        intro i b
        by_cases h : S i b
        · rw [hLS i b h]
          have : (fun t => m t i b) = (fun n : ℕ => (D.priorPrec i b * D.priorMean i b +
              (∑ r ∈ Finset.range n, Y i b r ω) / P.lam i b ^ 2) /
              (D.priorPrec i b + (n : ℝ) / P.lam i b ^ 2)) ∘ (fun t => N t ω i b) := by
            funext t; simp only [Function.comp, hmval]
          rw [this]
          exact (hVlim i b).comp (hStend i b h)
        · exact tendsto_const_nhds.congr' (by filter_upwards [hLTev i b h] with t ht; exact ht.symm)
      have hLT : ∀ i b, ¬ S i b → ∀ j, L i b ≠ P.y j b := by
        intro i b h j
        have hc : 1 ≤ cT i b := by
          obtain ⟨t, ht⟩ := (hcT i b h).exists
          rw [← ht]; exact le_trans D.n0_pos (hn0 t i b)
        obtain ⟨n, hn⟩ : ∃ n, cT i b = n + 1 := ⟨cT i b - 1, by omega⟩
        rw [(hLdef i b).2 h, hn]; exact hNT i b n j
      have hQS : ∀ i b, S i b → Tendsto (fun t => (N t ω i b : ℝ) ^ 2 / P.lam i b ^ 2) atTop atTop := by
        intro i b h
        exact ((tendsto_pow_atTop two_ne_zero).comp
          (tendsto_natCast_atTop_atTop.comp (hStend i b h))).atTop_div_const (hlam2 i b)
      have hQall : ∀ᶠ t in atTop, ∀ i j b, S i b → ¬ S j b →
          (N t ω j b : ℝ) ^ 2 / P.lam j b ^ 2 < (N t ω i b : ℝ) ^ 2 / P.lam i b ^ 2 := by
        refine eventually_all.2 (fun i => eventually_all.2 (fun j => eventually_all.2 (fun b => ?_)))
        by_cases hi : S i b
        · by_cases hj : S j b
          · exact Eventually.of_forall (fun _ _ h => absurd hj h)
          · filter_upwards [hcT j b hj, (hQS i b hi).eventually_gt_atTop
              ((cT j b : ℝ) ^ 2 / P.lam j b ^ 2)] with t h1 h2 _ _
            rw [h1]; exact h2
        · exact Eventually.of_forall (fun _ h => absurd h hi)
      have hTnsAll : ∀ᶠ t in atTop, ∀ i b, ¬ S i b → decision t ω ≠ (i, b) := by
        refine eventually_all.2 (fun i => eventually_all.2 (fun b => ?_))
        by_cases h : S i b
        · exact Eventually.of_forall (fun _ h' => absurd h h')
        · filter_upwards [hTns i b h] with t ht _ using ht
      have hXi : ∀ t, (selected t ω).1 ≠ istar t ω ∧ (selected t ω).1 ≠ M t (selected t ω).2 := by
        intro t
        have := (hsel t).1
        simpa [empiricalXi] using this
      have hX : ∀ᶠ t in atTop, S (M t (selected t ω).2) (selected t ω).2 := by
        filter_upwards [hTnsAll, hQall] with t h1 h2
        by_contra hc
        have hd := hdec t
        obtain ⟨hi1, hi2⟩ := hXi t
        generalize selected t ω = x at hd hi1 hi2 hc
        obtain ⟨i, b⟩ := x
        simp only at hd hi1 hi2 hc
        unfold nextPair at hd
        simp only at hd
        split_ifs at hd with hcond
        · exact h1 _ _ hc hd
        · have hSi : S i b := by
            by_contra hn; exact h1 _ _ hn hd
          have h3 := h2 _ _ _ hSi hc
          apply hcond
          refine lt_of_lt_of_le h3 ?_
          apply Finset.single_le_sum (f := fun j => (N t ω j b : ℝ) ^ 2 / P.lam j b ^ 2)
            (fun j _ => by positivity)
          simp [hi1, hi2]
      have hstab : ∀ b, ∃ Mb, ∀ᶠ t in atTop, M t b = Mb := by
        intro b
        by_cases hSb : ∃ i, S i b
        · classical
          obtain ⟨σ, hσmem, hσmin⟩ := Finset.exists_min_image (Finset.univ.filter (fun i => S i b))
            (fun i => P.y i b) (by obtain ⟨i, hi⟩ := hSb; exact ⟨i, by simp [hi]⟩)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσmem hσmin
          have hstrict : ∀ i, i ≠ σ → L σ b < L i b := by
            intro i hi
            by_cases hSi : S i b
            · rw [hLS _ _ hσmem, hLS _ _ hSi]
              exact lt_of_le_of_ne (hσmin i hSi) (fun h => hi ((P.y_injective b) h).symm)
            · have hex : ∃ j, S j b ∧ L j b ≤ L i b := by
                by_contra hne
                push_neg at hne
                have hev : ∀ᶠ t in atTop, ¬ S (M t b) b := by
                  have : ∀ᶠ t in atTop, ∀ j, S j b → m t i b < m t j b := by
                    refine eventually_all.2 (fun j => ?_)
                    by_cases hj : S j b
                    · filter_upwards [(hmL i b).eventually_lt (hmL j b) (hne j hj)] with t ht _ using ht
                    · exact Eventually.of_forall (fun _ h => absurd h hj)
                  filter_upwards [this] with t ht hc
                  exact absurd (hmin t b i) (not_le.2 (ht _ hc))
                obtain ⟨t, h1, h2, h3⟩ := ((hSfreq σ b hσmem).and_eventually (hev.and hX)).exists
                have hd := hdec t
                unfold nextPair at hd
                split_ifs at hd with hcond
                · rw [h1] at hd
                  simp only [Prod.mk.injEq] at hd
                  obtain ⟨hd1, hd2⟩ := hd
                  subst hd2
                  exact h2 (hd1 ▸ hσmem)
                · rw [← hd, h1] at h3; exact h2 h3
              obtain ⟨j, hj, hjle⟩ := hex
              have h1 : L σ b ≤ L j b := by rw [hLS _ _ hσmem, hLS _ _ hj]; exact hσmin j hj
              have h2 := hLT i b hSi σ
              rw [← hLS _ _ hσmem] at h2
              exact lt_of_le_of_ne (h1.trans hjle) (Ne.symm h2)
          refine ⟨σ, ?_⟩
          have : ∀ᶠ t in atTop, ∀ i, i ≠ σ → m t σ b < m t i b := by
            refine eventually_all.2 (fun i => ?_)
            by_cases hi : i = σ
            · exact Eventually.of_forall (fun _ h => absurd hi h)
            · filter_upwards [(hmL σ b).eventually_lt (hmL i b) (hstrict i hi)] with t ht _ using ht
          filter_upwards [this] with t ht
          by_contra hne
          exact absurd (hmin t b σ) (not_le.2 (ht _ hne))
        · push_neg at hSb
          refine ⟨argminFin hk (fun i => L i b), ?_⟩
          have : ∀ᶠ t in atTop, ∀ i, m t i b = L i b := by
            simp only [eventually_all]; intro i; exact hLTev i b (hSb i)
          filter_upwards [this] with t ht
          have : (fun i => m t i b) = (fun i => L i b) := funext ht
          rw [hM]; show argminFin _ (fun i => m t i b) = _; rw [this]
      choose Mfix hMfix using hstab
      have hMev : ∀ᶠ t in atTop, M t = Mfix := by
        have := eventually_all.2 hMfix
        filter_upwards [this] with t ht; funext b; exact ht b
      have hLmin : ∀ b i, L (Mfix b) b ≤ L i b := fun b i =>
        le_of_tendsto_of_tendsto (hmL _ b) (hmL i b)
          (by filter_upwards [hMfix b] with t ht; rw [← ht]; exact hmin t b i)
      have hW1 : ∀ (ib : Mapping k B) s i b, 1 ≤ empiricalW P.p ib s i b := by
        intro ib s i b; unfold empiricalW; split_ifs <;> exact le_max_right _ _
      obtain ⟨Wm, hWm0, hWm⟩ : ∃ Wm : ℝ, 0 ≤ Wm ∧ ∀ s i b, empiricalW P.p Mfix s i b ≤ Wm := by
        obtain ⟨Wm, hWm⟩ := Finite.exists_le
          (fun q : Fin k × Fin k × Fin B => empiricalW P.p Mfix q.1 q.2.1 q.2.2)
        exact ⟨max Wm 1, le_trans zero_le_one (le_max_right _ _),
          fun s i b => le_trans (hWm (s, i, b)) (le_max_left _ _)⟩
      have hGeq : ∀ t i b, empiricalG P (m t) (N t ω) (M t) i b =
          (m t i b - m t (M t b) b) ^ 2 / (2 * (P.lam i b ^ 2 / (N t ω i b : ℝ) +
            P.lam (M t b) b ^ 2 / (N t ω (M t b) b : ℝ))) := by
        intro t i b; unfold empiricalG
        rw [if_pos ⟨lt_of_lt_of_le D.n0_pos (hn0 _ _ _), lt_of_lt_of_le D.n0_pos (hn0 _ _ _)⟩]
      have hGnn : ∀ t i b j, 0 ≤ (m t i b - m t j b) ^ 2 / (2 * (P.lam i b ^ 2 / (N t ω i b : ℝ) +
            P.lam j b ^ 2 / (N t ω j b : ℝ))) := by
        intro t i b j; positivity
      have hR : ∀ i b, ∃ R, Tendsto (fun t => P.lam i b ^ 2 / (N t ω i b : ℝ)) atTop (nhds R) ∧
          0 ≤ R ∧ (S i b → R = 0) ∧ (¬ S i b → 0 < R) := by
        intro i b
        by_cases h : S i b
        · exact ⟨0, tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (hStend i b h)),
            le_rfl, fun _ => rfl, fun h' => absurd h h'⟩
        · have hc : 0 < cT i b := by
            obtain ⟨t, ht⟩ := (hcT i b h).exists
            rw [← ht]; exact lt_of_lt_of_le D.n0_pos (hn0 t i b)
          have hc' : (0:ℝ) < cT i b := by exact_mod_cast hc
          have hl := hlam2 i b
          refine ⟨P.lam i b ^ 2 / (cT i b : ℝ), tendsto_const_nhds.congr' ?_, by positivity,
            fun h' => absurd h' h, fun _ => by positivity⟩
          filter_upwards [hcT i b h] with t ht; rw [ht]
      choose R hRt hR0 hRS hRT using hR
      have hGSS : ∀ i j b, i ≠ j → S i b → S j b → Tendsto (fun t => (m t i b - m t j b) ^ 2 /
          (2 * (P.lam i b ^ 2 / (N t ω i b : ℝ) + P.lam j b ^ 2 / (N t ω j b : ℝ)))) atTop atTop := by
        intro i j b hij hi hj
        have hnum : Tendsto (fun t => (m t i b - m t j b) ^ 2) atTop
            (nhds ((P.y i b - P.y j b) ^ 2)) := by
          have := ((hmL i b).sub (hmL j b)).pow 2
          rwa [hLS i b hi, hLS j b hj] at this
        have hpos : 0 < (P.y i b - P.y j b) ^ 2 := by
          have : P.y i b ≠ P.y j b := fun h => hij (P.y_injective b h)
          have h' : P.y i b - P.y j b ≠ 0 := sub_ne_zero.2 this
          positivity
        have hden : Tendsto (fun t => 2 * (P.lam i b ^ 2 / (N t ω i b : ℝ) +
            P.lam j b ^ 2 / (N t ω j b : ℝ))) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
          apply tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall (fun t => ?_)⟩
          · have := ((hRt i b).add (hRt j b)).const_mul 2
            rwa [hRS i b hi, hRS j b hj, add_zero, mul_zero] at this
          · have := hNpos t i b; have := hNpos t j b; have := hlam2 i b; have := hlam2 j b
            rw [Set.mem_Ioi]
            positivity
        have := hnum.pos_mul_atTop hpos (tendsto_inv_nhdsGT_zero.comp hden)
        refine this.congr (fun t => ?_)
        simp [div_eq_mul_inv]
      have hGB : ∀ i j b, (¬ S i b ∨ ¬ S j b) → ∃ c, ∀ᶠ t in atTop, (m t i b - m t j b) ^ 2 /
          (2 * (P.lam i b ^ 2 / (N t ω i b : ℝ) + P.lam j b ^ 2 / (N t ω j b : ℝ))) ≤ c := by
        intro i j b h
        have hpos : 0 < 2 * (R i b + R j b) := by
          have h1 := hR0 i b; have h2 := hR0 j b
          rcases h with h | h
          · have := hRT i b h; linarith
          · have := hRT j b h; linarith
        have := (((hmL i b).sub (hmL j b)).pow 2).div (((hRt i b).add (hRt j b)).const_mul 2) hpos.ne'
        exact ⟨_, this.eventually (eventually_le_nhds (lt_add_one _))⟩
      have hfreq : ∃ᶠ t in atTop, ∀ i b, i ≠ istar t ω → i ≠ Mfix b → S i b ∧ S (Mfix b) b := by
        by_contra hcon
        rw [not_frequently] at hcon
        have hGB' : ∀ i b, ∃ c, (¬ S i b ∨ ¬ S (Mfix b) b) → ∀ᶠ t in atTop,
            (m t i b - m t (Mfix b) b) ^ 2 / (2 * (P.lam i b ^ 2 / (N t ω i b : ℝ) +
              P.lam (Mfix b) b ^ 2 / (N t ω (Mfix b) b : ℝ))) ≤ c := by
          intro i b
          by_cases h : ¬ S i b ∨ ¬ S (Mfix b) b
          · obtain ⟨c, hc⟩ := hGB i (Mfix b) b h; exact ⟨c, fun _ => hc⟩
          · exact ⟨0, fun h' => absurd h' h⟩
        choose c hc using hGB'
        have hbnd : ∀ᶠ t in atTop, ∀ i' b', (¬ S i' b' ∨ ¬ S (Mfix b') b') →
            (m t i' b' - m t (Mfix b') b') ^ 2 / (2 * (P.lam i' b' ^ 2 / (N t ω i' b' : ℝ) +
              P.lam (Mfix b') b' ^ 2 / (N t ω (Mfix b') b' : ℝ))) ≤ c i' b' := by
          refine eventually_all.2 (fun i' => eventually_all.2 (fun b' => ?_))
          by_cases h : ¬ S i' b' ∨ ¬ S (Mfix b') b'
          · filter_upwards [hc i' b' h] with t ht _ using ht
          · exact Eventually.of_forall (fun _ h' => absurd h' h)
        have hbig : ∀ᶠ t in atTop, ∀ i b i' b', i ≠ Mfix b → S i b → S (Mfix b) b →
            Wm * c i' b' < (m t i b - m t (Mfix b) b) ^ 2 / (2 * (P.lam i b ^ 2 / (N t ω i b : ℝ) +
              P.lam (Mfix b) b ^ 2 / (N t ω (Mfix b) b : ℝ))) := by
          refine eventually_all.2 (fun i => eventually_all.2 (fun b => eventually_all.2
            (fun i' => eventually_all.2 (fun b' => ?_))))
          by_cases h : i ≠ Mfix b ∧ S i b ∧ S (Mfix b) b
          · filter_upwards [(hGSS i (Mfix b) b h.1 h.2.1 h.2.2).eventually_gt_atTop (Wm * c i' b')]
              with t ht _ _ _ using ht
          · exact Eventually.of_forall (fun _ h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h)
        have hA : ∀ᶠ t in atTop, decision t ω = (Mfix (selected t ω).2, (selected t ω).2) := by
          filter_upwards [hcon, hMev, hbig, hbnd, hX, hTnsAll] with t hc1 hM1 hb1 hb2 hX1 hT1
          push_neg at hc1
          obtain ⟨i', b', hi'1, hi'2, hi'3⟩ := hc1
          have hbp : ¬ S i' b' ∨ ¬ S (Mfix b') b' := by tauto
          have hmin2 := (hsel t).2 (i', b') (by simp [empiricalXi, hM1, hi'1, hi'2])
          rw [hGeq, hGeq, hM1] at hmin2
          rw [hM1] at hX1
          obtain ⟨hs1, hs2⟩ := hXi t
          rw [hM1] at hs2
          have hnotSS : ¬ S (selected t ω).1 (selected t ω).2 := by
            intro hSS
            have h1 := hb1 _ _ i' b' hs2 hSS hX1
            have h2 := hb2 i' b' hbp
            have e1 := le_mul_of_one_le_left (hGnn t (selected t ω).1 (selected t ω).2
              (Mfix (selected t ω).2)) (hW1 Mfix (istar t ω) (selected t ω).1 (selected t ω).2)
            have e2 := mul_le_mul_of_nonneg_right (hWm (istar t ω) i' b') (hGnn t i' b' (Mfix b'))
            have e3 := mul_le_mul_of_nonneg_left h2 hWm0
            simp only at hmin2
            linarith
          have hd := hdec t
          rw [hM1] at hd
          unfold nextPair at hd
          split_ifs at hd with hcond
          · exact hd
          · exact absurd (hd.trans (Prod.mk.eta).symm) (hT1 _ _ hnotSS)
        have hAll : ∀ i b, i ≠ Mfix b → ¬ S i b := by
          intro i b hib hSi
          obtain ⟨t, h1, h2⟩ := ((hSfreq i b hSi).and_eventually hA).exists
          rw [h1] at h2
          simp only [Prod.mk.injEq] at h2
          obtain ⟨h3, h4⟩ := h2
          rw [← h4] at h3; exact hib h3
        obtain ⟨t0, ht0⟩ := hTnsAll.exists
        have hS0' : S (decision t0 ω).1 (decision t0 ω).2 := by
          by_contra h; exact ht0 _ _ h (Prod.mk.eta).symm
        obtain ⟨i0, b0, hS0⟩ : ∃ i0 b0, S i0 b0 := ⟨_, _, hS0'⟩
        have hi0 : i0 = Mfix b0 := by
          by_contra h; exact hAll i0 b0 h hS0
        subst hi0
        have hK : ∀ᶠ t in atTop, ∀ l, l ≠ Mfix b0 → N t ω l b0 = cT l b0 := by
          refine eventually_all.2 (fun l => ?_)
          by_cases hl : l = Mfix b0
          · exact Eventually.of_forall (fun _ h => absurd hl h)
          · filter_upwards [hcT l b0 (hAll l b0 hl)] with t ht _ using ht
        obtain ⟨t, h1, h2, h3, h4⟩ := ((hSfreq _ _ hS0).and_eventually (hK.and (hMev.and
          ((hQS _ _ hS0).eventually_gt_atTop (∑ l ∈ Finset.univ.filter (fun l => l ≠ Mfix b0),
            (cT l b0 : ℝ) ^ 2 / P.lam l b0 ^ 2))))).exists
        have hd := hdec t
        rw [h3] at hd
        obtain ⟨hs1, hs2⟩ := hXi t
        rw [h3] at hs2
        unfold nextPair at hd
        split_ifs at hd with hcond
        · rw [h1] at hd; simp only [Prod.mk.injEq] at hd; obtain ⟨hd1, hd2⟩ := hd
          rw [← hd2] at hcond
          have hle : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j ≠ Mfix b0 ∧ j ≠ istar t ω),
              (N t ω j b0 : ℝ) ^ 2 / P.lam j b0 ^ 2 ≤
              ∑ l ∈ Finset.univ.filter (fun l => l ≠ Mfix b0), (cT l b0 : ℝ) ^ 2 / P.lam l b0 ^ 2 := by
            calc _ ≤ ∑ l ∈ Finset.univ.filter (fun l => l ≠ Mfix b0),
                  (N t ω l b0 : ℝ) ^ 2 / P.lam l b0 ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (by intro l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto)
                    (fun _ _ _ => by positivity)
              _ = _ := Finset.sum_congr rfl (fun l hl => by
                  rw [h2 l (by simpa using hl)])
          linarith
        · rw [h1] at hd
          rw [← hd] at hs2; exact hs2 rfl
      obtain ⟨s, hs⟩ : ∃ s, ∃ᶠ t in atTop, istar t ω = s ∧
          ∀ i b, i ≠ istar t ω → i ≠ Mfix b → S i b ∧ S (Mfix b) b := by
        by_contra hcon
        have : ∀ s, ∀ᶠ t in atTop, ¬ (istar t ω = s ∧
            ∀ i b, i ≠ istar t ω → i ≠ Mfix b → S i b ∧ S (Mfix b) b) :=
          fun s => not_frequently.1 (fun h => hcon ⟨s, h⟩)
        have := eventually_all.2 this
        exact hfreq (this.mono fun t ht h => ht (istar t ω) ⟨rfl, h⟩)
      have hS3 : ∀ i b, i ≠ s → i ≠ Mfix b → S i b ∧ S (Mfix b) b := by
        obtain ⟨t, h1, h2⟩ := hs.exists
        intro i b hi hib; exact h2 i b (h1 ▸ hi) hib
      have hsmpb : s ∈ mpbSet P.p Mfix := by
        obtain ⟨t, ⟨h1, _⟩, h3⟩ := (hs.and_eventually hMev).exists
        have := (houter t).1
        rw [h1, h3] at this; exact this
      have hBad : ∀ b, Mfix b ≠ P.ib b → P.ib b = s ∧ (¬ S s b ∨ ¬ S (Mfix b) b) := by
        intro b hb
        have key : ¬ (S (P.ib b) b ∧ S (Mfix b) b) := by
          rintro ⟨h1, h2⟩
          have := hLmin b (P.ib b)
          rw [hLS _ _ h1, hLS _ _ h2] at this
          exact absurd this (not_le.2 (P.ib_spec b (Mfix b) hb))
        by_cases hs' : P.ib b = s
        · refine ⟨hs', ?_⟩; rw [← hs']; tauto
        · exact absurd (hS3 (P.ib b) b hs' (Ne.symm hb)) key
      have hsP : s = P.istar := by
        by_contra hne
        have h1 : MPBSelect.prefProb P.p Mfix s ≤ MPBSelect.prefProb P.p P.ib s := by
          unfold MPBSelect.prefProb
          apply Finset.sum_le_sum; intro b _
          by_cases h : Mfix b = s
          · have : P.ib b = s := by
              by_contra h'
              exact h' (hBad b (by rw [h]; exact Ne.symm h')).1
            simp [h, this]
          · simp only [h, if_false]; split_ifs <;> linarith [P.p_pos b]
        have h2 : MPBSelect.prefProb P.p P.ib P.istar ≤ MPBSelect.prefProb P.p Mfix P.istar := by
          unfold MPBSelect.prefProb
          apply Finset.sum_le_sum; intro b _
          by_cases h : P.ib b = P.istar
          · have : Mfix b = P.istar := by
              by_contra h'
              have := (hBad b (by rw [h]; exact h')).1
              rw [h] at this; exact hne this.symm
            simp [h, this]
          · simp only [h, if_false]; split_ifs <;> linarith [P.p_pos b]
        have h3 := P.istar_spec s hne
        have h4 : MPBSelect.prefProb P.p Mfix P.istar ≤ MPBSelect.prefProb P.p Mfix s := by
          have := hsmpb; simp only [mpbSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact this P.istar
        linarith
      subst hsP
      have hmpb : ∀ j ∈ mpbSet P.p Mfix, j = P.istar := by
        intro j hj
        by_contra hjne
        by_cases hall : ∀ b, Mfix b = P.ib b
        · have : Mfix = P.ib := funext hall
          rw [this] at hj
          simp only [mpbSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact absurd (hj P.istar) (not_le.2 (P.istar_spec j hjne))
        · push_neg at hall
          obtain ⟨b0, hb0⟩ := hall
          obtain ⟨hb1, hb2⟩ := hBad b0 hb0
          have hMb0 : Mfix b0 ≠ P.istar := by rw [← hb1]; exact hb0
          obtain ⟨c, hc⟩ := hGB P.istar (Mfix b0) b0 hb2
          have hjbig : ∀ᶠ t in atTop, ∀ b, Mfix b ≠ j → c + 1 <
              (m t j b - m t (Mfix b) b) ^ 2 / (2 * (P.lam j b ^ 2 / (N t ω j b : ℝ) +
                P.lam (Mfix b) b ^ 2 / (N t ω (Mfix b) b : ℝ))) := by
            refine eventually_all.2 (fun b => ?_)
            by_cases hb : Mfix b = j
            · exact Eventually.of_forall (fun _ h => absurd hb h)
            · obtain ⟨h1, h2⟩ := hS3 j b hjne (Ne.symm hb)
              filter_upwards [(hGSS j (Mfix b) b (Ne.symm hb) h1 h2).eventually_gt_atTop (c+1)]
                with t ht _ using ht
          obtain ⟨t, h1, h2, h3, h4⟩ := (hs.and_eventually (hMev.and (hc.and hjbig))).exists
          have htie := (houter t).2 j (by rw [h2]; exact hj)
          rw [h1.1] at htie
          have hA : tieScore P (m t) (N t ω) (M t) P.istar ≤ ((c : ℝ) : EReal) := by
            unfold tieScore
            apply sInf_le_of_le (b := ((empiricalG P (m t) (N t ω) (M t) P.istar b0 : ℝ) : EReal))
            · exact ⟨b0, by rw [h2]; exact hMb0, rfl⟩
            · rw [hGeq, h2]; exact_mod_cast h3
          have hB : (((c + 1 : ℝ)) : EReal) ≤ tieScore P (m t) (N t ω) (M t) j := by
            unfold tieScore
            apply le_sInf
            rintro z ⟨b, hb, rfl⟩
            rw [h2] at hb
            rw [hGeq, h2]
            exact_mod_cast (h4 b hb).le
          have := EReal.coe_le_coe_iff.1 (hB.trans (htie.trans hA))
          linarith
      filter_upwards [hMev] with t ht
      have := (houter t).1
      rw [ht] at this
      exact hmpb _ this
