-- Prove2me | solution 1 for SocialManip.Beliefs.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T08:02:18.92162+00:00
-- url     : https://prove2.me/submissions/fb341955-b509-4851-9845-530380aa5980

import Mathlib
import Definitions.hex_0f.hex_e7.Def_SocialManip_Beliefs_Setting
import Definitions.hex_fb.hex_95.Def_SocialManip_Beliefs_Supplement_Network
import Definitions.hex_92.hex_b8.Def_SocialManip_Beliefs_Supplement_Game

open SocialManip
open SocialManip.Beliefs
open SocialManip.Beliefs.Supplement

open SocialManip.Beliefs
set_option maxHeartbeats 0

/-- Refutation of a universal Bayesian threshold, using the DeGroot-start density convention
of the paper's examples. The game parameters and δ = 0 are fixed before the proposed threshold. -/
theorem solution :
    ∀ mstar : ℕ, ∃ (n : ℕ) (M : Model n) (adj : Fin n → Fin n → Prop),
      M.Standing ∧ M.GameDomain ∧ M.q = 1 / 2 ∧ M.lam = 1 ∧ M.lamStar = 1 ∧
        M.ε = 1 / 4 ∧ M.b = 0 ∧ M.Assumption1 adj ∧
        IsDense M.B M.α 0 ∧ 0 < M.B.card ∧ mstar ≤ M.B.card ∧ ¬ Impervious M := by
          open MeasureTheory ProbabilityTheory in (
          -- B: measurability
          have hBc : ∀ (n : ℕ) (M : Model n) (yhat : State) (x : Fin n → Bool) (i : Fin n) (t : ℝ)
              (s : State), Measurable (fun ω : Sample n => countAt M yhat x ω i t s) := by
            intro n M yhat x i t s
            have key : ∀ (P : Sample n → ℕ → Prop), (∀ k, MeasurableSet {ω | P ω k}) →
                Measurable (fun ω => {k | P ω k}.ncard) := by
              intro P hP
              have hPm : ∀ k, Measurable (fun ω => P ω k) := fun k => measurableSet_setOfPred.1 (hP k)
              apply measurable_to_countable'
              intro c
              have hset : (fun ω => {k | P ω k}.ncard) ⁻¹' {c} =
                  (⋃ F : Finset ℕ, {ω | F.card = c ∧ ∀ k, (P ω k ↔ k ∈ F)}) ∪
                    {ω | c = 0 ∧ ∀ N, ∃ k, N ≤ k ∧ P ω k} := by
                ext ω
                simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
                  Set.mem_ofPred_eq]
                constructor
                · intro h
                  by_cases hf : {k | P ω k}.Finite
                  · left
                    refine ⟨hf.toFinset, ?_, fun k => by simp⟩
                    rw [← h, Set.ncard_eq_toFinset_card _ hf]
                  · right
                    have hinf : {k | P ω k}.Infinite := hf
                    refine ⟨by rw [← h, hinf.ncard], fun N => ?_⟩
                    obtain ⟨k, hk, hk'⟩ := hinf.exists_gt N
                    exact ⟨k, hk'.le, hk⟩
                · rintro (⟨F, hc, hF⟩ | ⟨rfl, h⟩)
                  · have : {k | P ω k} = (F : Set ℕ) := by ext k; simp [hF k]
                    rw [this, Set.ncard_coe_finset, hc]
                  · have hinf : {k | P ω k}.Infinite := by
                      intro hfin
                      obtain ⟨N, hN⟩ := hfin.bddAbove
                      obtain ⟨k, hk, hk'⟩ := h (N + 1)
                      have := hN hk'
                      omega
                    exact hinf.ncard
              rw [hset]
              refine MeasurableSet.union (MeasurableSet.iUnion fun F => ?_) ?_
              · refine measurableSet_setOfPred.2 (Measurable.and measurable_const ?_)
                exact Measurable.forall fun k => (hPm k).iff measurable_const
              · refine measurableSet_setOfPred.2 (Measurable.and measurable_const ?_)
                exact Measurable.forall fun N => Measurable.exists fun k =>
                  Measurable.and measurable_const (hPm k)
            have harr : ∀ (r : ℝ) (k : ℕ), Measurable (fun e : ℕ → ℝ => arrivalTime e r k) := by
              intro r k
              unfold arrivalTime
              exact (Finset.measurable_sum _ fun l _ => measurable_pi_apply l).div_const _
            have h1 : Measurable (fun ω : Sample n =>
                {k : ℕ | arrivalTime ω.2.1 M.lam k ≤ t ∧ ω.1 (i, k) = s}.ncard) := by
              apply key
              intro k
              refine MeasurableSet.inter ?_ ?_
              · exact measurableSet_le ((harr _ k).comp (measurable_fst.comp measurable_snd))
                  measurable_const
              · exact measurableSet_eq_fun ((measurable_pi_apply (i, k)).comp measurable_fst)
                  measurable_const
            have h2 : Measurable (fun ω : Sample n =>
                {k : ℕ | arrivalTime ω.2.2 M.lamStar k ≤ t}.ncard) := by
              apply key
              intro k
              exact measurableSet_le ((harr _ k).comp (measurable_snd.comp measurable_snd))
                  measurable_const
            unfold countAt
            split_ifs
            · exact h1.add h2
            · exact h1.add measurable_const
          have hB : ∀ (n : ℕ) (M : Model n) (y yhat : State) (x : Fin n → Bool) (T : ℝ) (i : Fin n),
              Measurable (fun ω : Sample n => beliefR M y yhat x ω T i) := by
            intro n M y yhat x T i
            have hpers : ∀ (j : Fin n) (t : ℝ), Measurable (fun ω : Sample n => personalR M yhat x ω j t) := by
              intro j t
              have hpair : Measurable (fun ω : Sample n =>
                  (countAt M yhat x ω j t State.S, countAt M yhat x ω j t State.R)) :=
                (hBc n M yhat x j t State.S).prodMk (hBc n M yhat x j t State.R)
              have hf : Measurable (fun ab : ℕ × ℕ => 1 - BUS (M.p j) M.q ab.1 ab.2) :=
                measurable_of_countable _
              exact hf.comp hpair
            have hgrid : ∀ (k : ℕ) (j : Fin n), Measurable (fun ω : Sample n => gridBeliefR M y yhat x ω k j) := by
              intro k
              induction k with
              | zero => intro j; simp only [gridBeliefR]; exact measurable_const
              | succ k ih =>
                intro j
                simp only [gridBeliefR]
                split_ifs
                · exact measurable_const
                · exact (measurable_const.mul (hpers j _)).add
                    (Finset.measurable_sum _ fun l _ => measurable_const.mul (ih l))
            unfold beliefR
            split_ifs
            · exact measurable_const
            · exact measurable_const
            · exact (measurable_const.mul (hpers i T)).add
                (Finset.measurable_sum _ fun l _ => measurable_const.mul (hgrid _ l))
          -- C0: finitely many arrivals a.s.
          have hC0 : ∀ T : ℝ, (Measure.infinitePi fun _ : ℕ => expMeasure 1)
              {e : ℕ → ℝ | {k : ℕ | arrivalTime e 1 k ≤ T}.Infinite} = 0 := by
            intro T
            set μ := (Measure.infinitePi fun _ : ℕ => expMeasure 1) with hμ
            have hIic : ∀ x : ℝ, expMeasure 1 (Set.Iic x) =
                ENNReal.ofReal (if 0 ≤ x then 1 - Real.exp (-(1 * x)) else 0) := by
              intro x
              rw [← cdf_expMeasure_eq one_pos x, ofReal_cdf]
            have hN : μ {e : ℕ → ℝ | ∃ l, e l < 0} = 0 := by
              have : {e : ℕ → ℝ | ∃ l, e l < 0} =
                  ⋃ l, Set.pi (({l} : Finset ℕ) : Set ℕ) (fun _ => Set.Iio (0 : ℝ)) := by
                ext e; simp
              rw [this, measure_iUnion_null_iff]
              intro l
              rw [hμ, Measure.infinitePi_pi _ (fun _ _ => measurableSet_Iio)]
              simp only [Finset.prod_singleton]
              refine le_antisymm ?_ zero_le
              calc expMeasure 1 (Set.Iio 0) ≤ expMeasure 1 (Set.Iic 0) :=
                    measure_mono Set.Iio_subset_Iic_self
                _ = 0 := by rw [hIic]; simp
            have hP : ∀ K : ℕ, μ (Set.pi ((Finset.range K : Finset ℕ) : Set ℕ)
                (fun _ => Set.Iic T)) = (expMeasure 1 (Set.Iic T)) ^ K := by
              intro K
              rw [hμ, Measure.infinitePi_pi _ (fun _ _ => measurableSet_Iic)]
              simp
            have hlt : expMeasure 1 (Set.Iic T) < 1 := by
              rw [hIic]
              split_ifs with h
              · rw [ENNReal.ofReal_lt_one]; have := Real.exp_pos (-(1 * T)); linarith
              · simp
            have hsub : ∀ K : ℕ, {e : ℕ → ℝ | {k : ℕ | arrivalTime e 1 k ≤ T}.Infinite} ⊆
                {e : ℕ → ℝ | ∃ l, e l < 0} ∪ Set.pi ((Finset.range K : Finset ℕ) : Set ℕ)
                  (fun _ => Set.Iic T) := by
              intro K e he
              by_cases hneg : ∃ l, e l < 0
              · exact Or.inl hneg
              · right
                push Not at hneg
                intro l _
                obtain ⟨k, hk, hlk⟩ := he.exists_gt l
                simp only [Set.mem_ofPred_eq, arrivalTime, div_one] at hk
                simp only [Set.mem_Iic]
                refine le_trans ?_ hk
                exact Finset.single_le_sum (fun i _ => hneg i) (Finset.mem_range.2 (by omega))
            have hbound : ∀ K : ℕ, μ {e : ℕ → ℝ | {k : ℕ | arrivalTime e 1 k ≤ T}.Infinite} ≤
                (expMeasure 1 (Set.Iic T)) ^ K := by
              intro K
              calc _ ≤ μ ({e : ℕ → ℝ | ∃ l, e l < 0} ∪ Set.pi ((Finset.range K : Finset ℕ) : Set ℕ)
                  (fun _ => Set.Iic T)) := measure_mono (hsub K)
                _ ≤ _ := measure_union_le _ _
                _ = _ := by rw [hN, hP, zero_add]
            have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt
            exact le_antisymm (ge_of_tendsto' ht hbound) zero_le
          -- C1: targeted lower bound
          have hC1 : ∀ (n : ℕ) (M : Model n) (d : Fin n), M.lam = 1 → M.lamStar = 1 →
              M.p d = 19 / 20 →
              ∃ T0 : ℝ, ∀ T ≥ T0, ∀ x : Fin n → Bool, x d = true →
                (9 / 20 : ENNReal) ≤ sampleMeasure M State.S {ω | countAt M State.R x ω d T State.S + 1 ≤
                  countAt M State.R x ω d T State.R} := by
            intro n M d hl hls hp
            refine ⟨256000, fun T hT x hx => ?_⟩
            set μξ := Measure.infinitePi (fun k : Fin n × ℕ => bernoulliMeasure State.S State.R
              (clampProb (organicProbS (M.p k.1) State.S))) with hμξ
            set ν := Measure.infinitePi (fun _ : ℕ => expMeasure 1) with hν
            have hsm : sampleMeasure M State.S = μξ.prod (ν.prod ν) := rfl
            let A : (ℕ → ℝ) → Set ℕ := fun e => {k | arrivalTime e 1 k ≤ T}
            let F : Set ((ℕ → ℝ) × (ℕ → ℝ)) := {c | (A c.1).ncard ≤ (A c.2).ncard}
            let E : Set (Sample n) := Set.univ ×ˢ F
            let Bad1 : Set (Sample n) := Set.univ ×ˢ ({e | (A e).Infinite} ×ˢ Set.univ)
            let Bad2 : Set (Sample n) := ⋃ l ∈ Finset.range 80,
              Set.univ ×ˢ ({e : ℕ → ℝ | T / 80 < e l} ×ˢ Set.univ)
            let s3 : Finset (Fin n × ℕ) := (Finset.range 80).image (fun k => (d, k))
            let Bad3 : Set (Sample n) :=
              (Set.pi (s3 : Set (Fin n × ℕ)) (fun _ => {State.S})) ×ˢ Set.univ
            set Tg := {ω : Sample n | countAt M State.R x ω d T State.S + 1 ≤
              countAt M State.R x ω d T State.R} with hTg
            have hT0 : 0 ≤ T := by linarith
            have hcover : E ⊆ Tg ∪ Bad1 ∪ Bad2 ∪ Bad3 := by
              intro ω hω
              by_contra hcon
              simp only [Set.mem_union, not_or] at hcon
              obtain ⟨⟨⟨hTgn, hB1⟩, hB2⟩, hB3⟩ := hcon
              have hF : (A ω.2.1).ncard ≤ (A ω.2.2).ncard := hω.2
              have hfin : (A ω.2.1).Finite := by
                by_contra h
                exact hB1 ⟨trivial, h, trivial⟩
              have hsmall : ∀ l < 80, ω.2.1 l ≤ T / 80 := by
                intro l hl'
                by_contra h
                push Not at h
                apply hB2
                exact Set.mem_iUnion₂.mpr ⟨l, Finset.mem_range.mpr hl', trivial, h, trivial⟩
              have hR : ∃ k < 80, ω.1 (d, k) = State.R := by
                by_contra h
                push Not at h
                apply hB3
                refine ⟨?_, trivial⟩
                intro i hi
                simp only [s3, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range] at hi
                obtain ⟨k, hk, rfl⟩ := hi
                have := h k hk
                cases hc : ω.1 (d, k) <;> simp_all
              obtain ⟨k0, hk0, hk0R⟩ := hR
              have harr : arrivalTime ω.2.1 1 k0 ≤ T := by
                unfold arrivalTime
                rw [div_one]
                calc (∑ l ∈ Finset.range (k0 + 1), ω.2.1 l) ≤ ∑ l ∈ Finset.range (k0 + 1), T / 80 :=
                      Finset.sum_le_sum (fun l hl' => hsmall l (by
                        have := Finset.mem_range.mp hl'; omega))
                  _ = (k0 + 1 : ℕ) * (T / 80) := by simp
                  _ ≤ T := by
                    have : ((k0 + 1 : ℕ) : ℝ) ≤ 80 := by exact_mod_cast (by omega : k0 + 1 ≤ 80)
                    nlinarith
              let SS : Set ℕ := {k | arrivalTime ω.2.1 1 k ≤ T ∧ ω.1 (d, k) = State.S}
              let SR : Set ℕ := {k | arrivalTime ω.2.1 1 k ≤ T ∧ ω.1 (d, k) = State.R}
              have hunion : A ω.2.1 = SS ∪ SR := by
                ext k
                simp only [A, SS, SR, Set.mem_setOf_eq, Set.mem_union]
                cases ω.1 (d, k) <;> simp
              have hdisj : Disjoint SS SR := by
                rw [Set.disjoint_left]
                intro k h1 h2
                exact absurd (h1.2.symm.trans h2.2) (by simp)
              have hSSf : SS.Finite := hfin.subset (by rw [hunion]; exact Set.subset_union_left)
              have hSRf : SR.Finite := hfin.subset (by rw [hunion]; exact Set.subset_union_right)
              have hsum : (A ω.2.1).ncard = SS.ncard + SR.ncard := by
                rw [hunion]; exact Set.ncard_union_eq hdisj hSSf hSRf
              have hpos : 0 < SR.ncard := (Set.ncard_pos hSRf).mpr ⟨k0, harr, hk0R⟩
              apply hTgn
              simp only [hTg, Set.mem_setOf_eq, countAt, hl, hls, hx]
              simp only [true_and, reduceCtorEq, if_false, if_true, add_zero]
              change SS.ncard + 1 ≤ SR.ncard + (A ω.2.2).ncard
              omega
            have hE : (1/2 : ENNReal) ≤ sampleMeasure M State.S E := by
              rw [hsm, Measure.prod_prod, measure_univ, one_mul]
              have hswap : (ν.prod ν) (Prod.swap ⁻¹' F) = (ν.prod ν) F := by
                have := (MeasurableEquiv.prodComm (α := ℕ → ℝ) (β := ℕ → ℝ)).map_apply
                  (μ := ν.prod ν) F
                rw [show (Prod.swap ⁻¹' F) = (MeasurableEquiv.prodComm ⁻¹' F) from rfl, ← this]
                show Measure.map Prod.swap (ν.prod ν) F = _
                rw [Measure.prod_swap]
              have hcov : (Set.univ : Set ((ℕ → ℝ) × (ℕ → ℝ))) ⊆ F ∪ Prod.swap ⁻¹' F := by
                intro c _
                rcases le_total (A c.1).ncard (A c.2).ncard with h | h
                · exact Or.inl h
                · exact Or.inr h
              have h1 : (1 : ENNReal) ≤ (ν.prod ν) F * 2 := by
                calc (1 : ENNReal) = (ν.prod ν) Set.univ := measure_univ.symm
                  _ ≤ (ν.prod ν) (F ∪ Prod.swap ⁻¹' F) := measure_mono hcov
                  _ ≤ (ν.prod ν) F + (ν.prod ν) (Prod.swap ⁻¹' F) := measure_union_le _ _
                  _ = (ν.prod ν) F * 2 := by rw [hswap, mul_two]
              exact ENNReal.div_le_of_le_mul h1
            have h1 : sampleMeasure M State.S Bad1 = 0 := by
              rw [hsm, Measure.prod_prod, Measure.prod_prod]
              have := hC0 T
              simp only [A]
              rw [this]; simp
            have hexp : ∀ l : ℕ, ν {e : ℕ → ℝ | T / 80 < e l} ≤ ENNReal.ofReal (1 / 3200) := by
              intro l
              have hset : {e : ℕ → ℝ | T / 80 < e l} =
                  Set.pi ((({l} : Finset ℕ)) : Set ℕ) (fun _ => Set.Ioi (T / 80)) := by
                ext e; simp
              rw [hset, hν, Measure.infinitePi_pi _ (fun _ _ => measurableSet_Ioi), Finset.prod_singleton]
              have hc : expMeasure 1 (Set.Ioi (T / 80)) = ENNReal.ofReal (Real.exp (-(T / 80))) := by
                rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf,
                  cdf_expMeasure_eq one_pos, if_pos (by positivity), one_mul,
                  ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by
                    rw [sub_nonneg]; exact Real.exp_le_one_iff.mpr (by linarith))]
                congr 1; ring
              rw [hc]
              apply ENNReal.ofReal_le_ofReal
              have h1 : T / 80 + 1 ≤ Real.exp (T / 80) := Real.add_one_le_exp _
              rw [Real.exp_neg]
              rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
              linarith
            have h2 : sampleMeasure M State.S Bad2 ≤ ENNReal.ofReal (1/40) := by
              calc sampleMeasure M State.S Bad2
                  ≤ ∑ l ∈ Finset.range 80, sampleMeasure M State.S
                      (Set.univ ×ˢ ({e : ℕ → ℝ | T / 80 < e l} ×ˢ Set.univ)) :=
                    measure_biUnion_finset_le _ _
                _ ≤ ∑ l ∈ Finset.range 80, ENNReal.ofReal (1 / 3200) := by
                    apply Finset.sum_le_sum
                    intro l _
                    rw [hsm, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
                      one_mul, mul_one]
                    exact hexp l
                _ = ENNReal.ofReal (1/40) := by
                    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                    rw [show ((80 : ℕ) : ENNReal) = ENNReal.ofReal 80 by simp,
                      ← ENNReal.ofReal_mul (by norm_num)]
                    norm_num
            have h3 : sampleMeasure M State.S Bad3 ≤ ENNReal.ofReal (1/40) := by
              rw [hsm, Measure.prod_prod, measure_univ, mul_one, hμξ,
                Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.singleton _)]
              have hfac : ∀ i ∈ s3, bernoulliMeasure State.S State.R
                  (clampProb (organicProbS (M.p i.1) State.S)) {State.S} = ENNReal.ofReal (19/20) := by
                intro i hi
                simp only [s3, Finset.mem_image, Finset.mem_range] at hi
                obtain ⟨k, hk, rfl⟩ := hi
                rw [bernoulliMeasure_apply_of_mem_of_notMem _ (MeasurableSet.singleton _) rfl (by simp)]
                have h19 : organicProbS (M.p (d, k).1) State.S = 19/20 := by simp [organicProbS, hp]
                have hv : (clampProb (organicProbS (M.p (d, k).1) State.S) : ℝ) = 19/20 := by
                  rw [h19, clampProb, Set.projIcc_of_mem _ ⟨by norm_num, by norm_num⟩]
                rw [← ENNReal.ofReal_coe_nnreal]
                congr 1
              rw [Finset.prod_congr rfl hfac, Finset.prod_const,
                Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range,
                ← ENNReal.ofReal_pow (by norm_num)]
              apply ENNReal.ofReal_le_ofReal
              norm_num
            have hle : sampleMeasure M State.S E ≤ sampleMeasure M State.S Tg + 0 +
                ENNReal.ofReal (1/40) + ENNReal.ofReal (1/40) := by
              calc _ ≤ sampleMeasure M State.S (Tg ∪ Bad1 ∪ Bad2 ∪ Bad3) := measure_mono hcover
                _ ≤ _ := by
                  refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
                    (add_le_add ((measure_union_le _ _).trans (add_le_add le_rfl h1.le)) h2)) h3)
            have hfin : sampleMeasure M State.S Tg ≠ ⊤ := measure_ne_top _ _
            rw [← ENNReal.ofReal_toReal hfin] at hle ⊢
            set t := (sampleMeasure M State.S Tg).toReal
            have ht : 0 ≤ t := ENNReal.toReal_nonneg
            rw [add_zero, ← ENNReal.ofReal_add ht (by norm_num),
              ← ENNReal.ofReal_add (by positivity) (by norm_num)] at hle
            have hh : ENNReal.ofReal (1/2) ≤ ENNReal.ofReal (t + 1/40 + 1/40) := by
              refine le_trans (le_of_eq ?_) (hE.trans hle)
              rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
            rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hh
            rw [show (9 / 20 : ENNReal) = ENNReal.ofReal (9/20) by
              rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
            apply ENNReal.ofReal_le_ofReal
            linarith
          -- C2: untargeted upper bound
          have hC2 : ∀ (n : ℕ) (M : Model n) (d : Fin n), M.lam = 1 → M.lamStar = 1 →
              M.p d = 19 / 20 → ∀ T : ℝ, 0 < T → ∀ yhat0 : State,
                sampleMeasure M State.S {ω | countAt M yhat0 (fun _ => false) ω d T State.S + 1 ≤
                  countAt M yhat0 (fun _ => false) ω d T State.R} ≤ 1 / 10 := by
            intro n M d hl hls hp T hT yhat0
            have hmarks : ∀ F : Finset ℕ, (Measure.infinitePi fun k : Fin n × ℕ =>
                ProbabilityTheory.bernoulliMeasure State.S State.R
                  (clampProb (organicProbS (M.p k.1) State.S)))
                {ξ | F.card + 1 ≤ 2 * (F.filter (fun k => ξ (d, k) = State.R)).card} ≤ 1 / 10 := by
              intro F
              set μξ := (Measure.infinitePi fun k : Fin n × ℕ =>
                  ProbabilityTheory.bernoulliMeasure State.S State.R
                    (clampProb (organicProbS (M.p k.1) State.S))) with hμξ
              have hone : ∀ k : ℕ, μξ {ξ | ξ (d, k) = State.R} = 1 / 20 := by
                intro k
                have hset : {ξ : Fin n × ℕ → State | ξ (d, k) = State.R} =
                    Set.pi (({(d, k)} : Finset (Fin n × ℕ)) : Set (Fin n × ℕ)) (fun _ => {State.R}) := by
                  ext ξ; simp
                rw [hset, hμξ, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
                rw [Finset.prod_singleton]
                rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) (by simp)]
                simp only [organicProbS, if_pos, hp, clampProb]
                have h1 : (Set.projIcc (0:ℝ) 1 zero_le_one (19 / 20) : ℝ) = 19 / 20 := by
                  rw [Set.projIcc_of_mem _ (by constructor <;> norm_num)]
                have h2 : ((unitInterval.toNNReal (unitInterval.symm (Set.projIcc (0:ℝ) 1 zero_le_one (19 / 20))) : NNReal) : ENNReal)
                    = ENNReal.ofReal (1 / 20) := by
                  rw [← ENNReal.ofReal_coe_nnreal]
                  congr 1
                  simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, h1]
                  norm_num
                rw [h2, ENNReal.ofReal_div_of_pos (by norm_num)]
                simp
              have hms : ∀ k : ℕ, MeasurableSet {ξ : Fin n × ℕ → State | ξ (d, k) = State.R} :=
                fun k => measurable_pi_apply (d, k) (measurableSet_singleton _)
              set g : (Fin n × ℕ → State) → ENNReal := fun ξ =>
                ∑ k ∈ F, Set.indicator {ξ : Fin n × ℕ → State | ξ (d, k) = State.R} 1 ξ with hg
              have hgc : ∀ ξ, g ξ = ((F.filter (fun k => ξ (d, k) = State.R)).card : ENNReal) := by
                intro ξ
                simp only [hg, Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
                rw [Finset.sum_boole]
              have hgm : Measurable g := Finset.measurable_sum _ (fun k _ => measurable_one.indicator (hms k))
              have hint : ∫⁻ ξ, g ξ ∂μξ = F.card * (1 / 20) := by
                simp only [hg]
                rw [lintegral_finset_sum _ (fun k _ => measurable_one.indicator (hms k))]
                simp_rw [lintegral_indicator_one (hms _), hone]
                simp
              have hmark := mul_meas_ge_le_lintegral₀ (μ := μξ) (hgm.const_mul 2).aemeasurable
                ((F.card : ENNReal) + 1)
              rw [lintegral_const_mul _ hgm, hint] at hmark
              have hsub : {ξ : Fin n × ℕ → State | F.card + 1 ≤ 2 * (F.filter (fun k => ξ (d, k) = State.R)).card}
                  ⊆ {ξ | (F.card : ENNReal) + 1 ≤ 2 * g ξ} := by
                intro ξ hξ
                simp only [Set.mem_setOf_eq] at hξ ⊢
                rw [hgc]
                exact_mod_cast hξ
              have h3 : ((F.card : ENNReal) + 1) * μξ {ξ : Fin n × ℕ → State | F.card + 1 ≤ 2 * (F.filter (fun k => ξ (d, k) = State.R)).card} ≤ 2 * (↑F.card * (1 / 20)) :=
                le_trans (by gcongr) hmark
              have hne : ((F.card : ENNReal) + 1) ≠ 0 := by simp
              have hnt : ((F.card : ENNReal) + 1) ≠ ⊤ := by simp
              rw [← ENNReal.mul_le_mul_iff_right hne hnt]
              refine h3.trans ?_
              have : (2 : ENNReal) * (F.card * (1 / 20)) = F.card * (1 / 10) := by
                rw [← mul_assoc, mul_comm (2 : ENNReal), mul_assoc]
                congr 1
                rw [one_div, one_div]
                rw [show (20:ENNReal) = 2 * 10 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
                  ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
              rw [this]
              gcongr
              simp
            have hE : MeasurableSet {ω : Sample n | countAt M yhat0 (fun _ => false) ω d T State.S + 1 ≤
                    countAt M yhat0 (fun _ => false) ω d T State.R} :=
              measurableSet_le ((hBc n M yhat0 _ d T State.S).add measurable_const) (hBc n M yhat0 _ d T State.R)
            unfold sampleMeasure
            rw [Measure.prod_apply_symm hE]
            set μe := (Measure.infinitePi fun _ : ℕ => expMeasure 1) with hμe
            have hnull : (μe.prod μe) {c : (ℕ → ℝ) × (ℕ → ℝ) | {k : ℕ | arrivalTime c.1 1 k ≤ T}.Infinite} = 0 := by
              have : {c : (ℕ → ℝ) × (ℕ → ℝ) | {k : ℕ | arrivalTime c.1 1 k ≤ T}.Infinite} =
                  {e : ℕ → ℝ | {k : ℕ | arrivalTime e 1 k ≤ T}.Infinite} ×ˢ Set.univ := by
                ext c; simp
              rw [this, Measure.prod_prod, hC0 T, zero_mul]
            have hae : ∀ᵐ c ∂(μe.prod μe), {k : ℕ | arrivalTime c.1 1 k ≤ T}.Finite := by
              rw [ae_iff]
              simpa [Set.not_infinite] using hnull
            calc ∫⁻ c, _ ∂(μe.prod μe) ≤ ∫⁻ _c, (1 / 10 : ENNReal) ∂(μe.prod μe) := by
                  refine lintegral_mono_ae ?_
                  filter_upwards [hae] with c hc
                  set F := hc.toFinset with hF
                  have hcount : ∀ (ξ : Fin n × ℕ → State) (s : State),
                      {k : ℕ | arrivalTime c.1 M.lam k ≤ T ∧ ξ (d, k) = s}.ncard =
                        (F.filter (fun k => ξ (d, k) = s)).card := by
                    intro ξ s
                    rw [← Set.ncard_coe_finset]
                    congr 1
                    ext k
                    simp [hF, hl]
                  refine le_trans (measure_mono ?_) (hmarks F)
                  intro ξ hξ
                  simp only [Set.mem_preimage, Set.mem_setOf_eq, countAt] at hξ ⊢
                  simp only [Bool.false_eq_true, false_and, if_false, add_zero, hcount] at hξ
                  have hsplit := Finset.card_filter_add_card_filter_not (s := F)
                    (fun k => ξ (d, k) = State.S)
                  have hneg : F.filter (fun k => ¬ ξ (d, k) = State.S) = F.filter (fun k => ξ (d, k) = State.R) := by
                    apply Finset.filter_congr
                    intro k _
                    cases ξ (d, k) <;> simp
                  rw [hneg] at hsplit
                  omega
              _ = 1 / 10 := by simp
          -- D: belief bounds
          have hD : ∀ (n : ℕ) (M : Model n) (d : Fin n), M.Standing → M.q = 1 / 2 → d ∉ M.B →
              M.p d = 19 / 20 → M.θ d = 2 / 3 →
              (∑ j ∈ Finset.univ.filter (· ∉ M.B), M.α d j) ≤ 1 / 10 →
              ∀ x : Fin n → Bool, x d = true → (∀ i, i ≠ d → x i = false) →
              ∀ (yhat0 : State) (ω : Sample n) (T : ℝ), 0 < T →
                (countAt M State.R x ω d T State.S + 1 ≤ countAt M State.R x ω d T State.R →
                    1 / 2 < beliefR M State.S State.R x ω T d) ∧
                (countAt M yhat0 (fun _ => false) ω d T State.R ≤
                    countAt M yhat0 (fun _ => false) ω d T State.S →
                    beliefR M State.S yhat0 (fun _ => false) ω T d < 1 / 2) ∧
                (∀ i, beliefR M State.S yhat0 (fun _ => false) ω T i ≤ beliefR M State.S State.R x ω T i) := by
            intro n M d hSt hq hd hpd hθd hw x hxd hxo yhat0 ω T hT
            obtain ⟨hp, hθ, hα, hsum⟩ := hSt
            -- BUS facts
            have hBUS01 : ∀ (p : ℝ), 1 / 2 ≤ p → p < 1 → ∀ zS zR : ℕ,
                0 ≤ BUS p (1 / 2) zS zR ∧ BUS p (1 / 2) zS zR ≤ 1 := by
              intro p hp1 hp2 zS zR
              have h1 : 0 ≤ p ^ zS * (1 - p) ^ zR * (1 / 2) := by
                have : 0 ≤ 1 - p := by linarith
                positivity
              have h2 : 0 ≤ p ^ zR * (1 - p) ^ zS * (1 - 1 / 2) := by
                have : 0 ≤ 1 - p := by linarith
                have : (0 : ℝ) ≤ p := by linarith
                positivity
              unfold BUS
              exact ⟨div_nonneg h1 (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
            have hBUSlo : ∀ (p : ℝ), 1 / 2 ≤ p → p < 1 → ∀ zS zR : ℕ, zS + 1 ≤ zR →
                BUS p (1 / 2) zS zR ≤ 1 - p := by
              intro p hp1 hp2 zS zR hz
              obtain ⟨e, rfl⟩ : ∃ e, zR = zS + 1 + e := ⟨zR - (zS + 1), by omega⟩
              have h0 : 0 ≤ 1 - p := by linarith
              have h0' : (0 : ℝ) ≤ p := by linarith
              have key : p * (p ^ zS * (1 - p) ^ (zS + 1 + e)) ≤
                  (1 - p) * (p ^ (zS + 1 + e) * (1 - p) ^ zS) := by
                have e1 : p * (p ^ zS * (1 - p) ^ (zS + 1 + e)) =
                    (p ^ (zS + 1) * (1 - p) ^ (zS + 1)) * (1 - p) ^ e := by ring
                have e2 : (1 - p) * (p ^ (zS + 1 + e) * (1 - p) ^ zS) =
                    (p ^ (zS + 1) * (1 - p) ^ (zS + 1)) * p ^ e := by ring
                rw [e1, e2]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (by linarith) e) (by positivity)
              have hpos : 0 < p ^ zS * (1 - p) ^ (zS + 1 + e) * (1 / 2) +
                  p ^ (zS + 1 + e) * (1 - p) ^ zS * (1 - 1 / 2) := by
                have : 0 < 1 - p := by linarith
                have : (0 : ℝ) < p := by linarith
                positivity
              unfold BUS
              rw [div_le_iff₀ hpos]
              nlinarith [key]
            have hBUShi : ∀ (p : ℝ), 1 / 2 ≤ p → p < 1 → ∀ zS zR : ℕ, zR ≤ zS →
                1 / 2 ≤ BUS p (1 / 2) zS zR := by
              intro p hp1 hp2 zS zR hz
              obtain ⟨e, rfl⟩ : ∃ e, zS = zR + e := ⟨zS - zR, by omega⟩
              have h0 : 0 ≤ 1 - p := by linarith
              have h0' : (0 : ℝ) ≤ p := by linarith
              have key : p ^ zR * (1 - p) ^ (zR + e) ≤ p ^ (zR + e) * (1 - p) ^ zR := by
                have e1 : p ^ zR * (1 - p) ^ (zR + e) = (p ^ zR * (1 - p) ^ zR) * (1 - p) ^ e := by ring
                have e2 : p ^ (zR + e) * (1 - p) ^ zR = (p ^ zR * (1 - p) ^ zR) * p ^ e := by ring
                rw [e1, e2]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (by linarith) e) (by positivity)
              have hpos : 0 < p ^ (zR + e) * (1 - p) ^ zR * (1 / 2) +
                  p ^ zR * (1 - p) ^ (zR + e) * (1 - 1 / 2) := by
                have : 0 < 1 - p := by linarith
                have : (0 : ℝ) < p := by linarith
                positivity
              unfold BUS
              rw [le_div_iff₀ hpos]
              nlinarith [key]
            have hBUSmono : ∀ (p : ℝ), 1 / 2 ≤ p → p < 1 → ∀ zS zR zR' : ℕ, zR ≤ zR' →
                BUS p (1 / 2) zS zR' ≤ BUS p (1 / 2) zS zR := by
              intro p hp1 hp2 zS zR zR' hz
              obtain ⟨j, rfl⟩ : ∃ j, zR' = zR + j := ⟨zR' - zR, by omega⟩
              have h0 : 0 < 1 - p := by linarith
              have h0' : (0 : ℝ) < p := by linarith
              have hpos1 : 0 < p ^ zS * (1 - p) ^ (zR + j) * (1 / 2) +
                  p ^ (zR + j) * (1 - p) ^ zS * (1 - 1 / 2) := by positivity
              have hpos2 : 0 < p ^ zS * (1 - p) ^ zR * (1 / 2) +
                  p ^ zR * (1 - p) ^ zS * (1 - 1 / 2) := by positivity
              have hpj : (1 - p) ^ j ≤ p ^ j := pow_le_pow_left₀ h0.le (by linarith) j
              unfold BUS
              rw [div_le_div_iff₀ hpos1 hpos2]
              have e1 : p ^ zS * (1 - p) ^ (zR + j) * (1 / 2) *
                  (p ^ zS * (1 - p) ^ zR * (1 / 2) + p ^ zR * (1 - p) ^ zS * (1 - 1 / 2)) =
                  (p ^ zS * (1 - p) ^ zR * (1 / 2)) * (p ^ zS * (1 - p) ^ zR * (1 / 2)) * (1 - p) ^ j +
                  (p ^ zS * (1 - p) ^ zR * (1 / 2)) * (p ^ zR * (1 - p) ^ zS * (1 / 2)) * (1 - p) ^ j := by
                ring
              have e2 : p ^ zS * (1 - p) ^ zR * (1 / 2) *
                  (p ^ zS * (1 - p) ^ (zR + j) * (1 / 2) + p ^ (zR + j) * (1 - p) ^ zS * (1 - 1 / 2)) =
                  (p ^ zS * (1 - p) ^ zR * (1 / 2)) * (p ^ zS * (1 - p) ^ zR * (1 / 2)) * (1 - p) ^ j +
                  (p ^ zS * (1 - p) ^ zR * (1 / 2)) * (p ^ zR * (1 - p) ^ zS * (1 / 2)) * p ^ j := by
                ring
              rw [e1, e2]
              have : 0 ≤ (p ^ zS * (1 - p) ^ zR * (1 / 2)) * (p ^ zR * (1 - p) ^ zS * (1 / 2)) := by
                positivity
              nlinarith [mul_le_mul_of_nonneg_left hpj this]
            -- personalR facts
            have hpR01 : ∀ yh (xx : Fin n → Bool) i t, 0 ≤ personalR M yh xx ω i t ∧
                personalR M yh xx ω i t ≤ 1 := by
              intro yh xx i t
              unfold personalR
              rw [hq]
              have := hBUS01 (M.p i) (hp i).1 (hp i).2
                (countAt M yh xx ω i t State.S) (countAt M yh xx ω i t State.R)
              constructor <;> linarith [this.1, this.2]
            have hcnt0 : ∀ i t s, countAt M yhat0 (fun _ => false) ω i t s =
                {k : ℕ | arrivalTime ω.2.1 M.lam k ≤ t ∧ ω.1 (i, k) = s}.ncard := by
              intro i t s
              simp [countAt]
            have hcntS : ∀ i t, countAt M State.R x ω i t State.S =
                {k : ℕ | arrivalTime ω.2.1 M.lam k ≤ t ∧ ω.1 (i, k) = State.S}.ncard := by
              intro i t
              simp [countAt]
            have hcntR : ∀ i t, {k : ℕ | arrivalTime ω.2.1 M.lam k ≤ t ∧ ω.1 (i, k) = State.R}.ncard ≤
                countAt M State.R x ω i t State.R := by
              intro i t
              unfold countAt
              exact Nat.le_add_right _ _
            have hpRmono : ∀ i t, personalR M yhat0 (fun _ => false) ω i t ≤
                personalR M State.R x ω i t := by
              intro i t
              unfold personalR
              rw [hq, hcnt0 i t State.S, hcnt0 i t State.R, hcntS i t]
              have := hBUSmono (M.p i) (hp i).1 (hp i).2
                ({k : ℕ | arrivalTime ω.2.1 M.lam k ≤ t ∧ ω.1 (i, k) = State.S}.ncard) _ _ (hcntR i t)
              linarith
            -- grid facts (state S)
            have htr : truth State.S State.R = 0 := by simp [truth]
            have hgrid : ∀ yh (xx : Fin n → Bool) (k : ℕ) (i : Fin n),
                0 ≤ gridBeliefR M State.S yh xx ω k i ∧ gridBeliefR M State.S yh xx ω k i ≤ 1 ∧
                (i ∈ M.B → gridBeliefR M State.S yh xx ω k i = 0) := by
              intro yh xx k
              induction k with
              | zero =>
                intro i
                simp only [gridBeliefR]
                by_cases hi : i ∈ M.B
                · simp [hi, htr]
                · simp only [hi, if_false, priorOf, hq]
                  norm_num
              | succ k ih =>
                intro i
                simp only [gridBeliefR]
                by_cases hi : i ∈ M.B
                · simp [hi, htr]
                · simp only [hi, if_false, false_implies, and_true]
                  have hpr := hpR01 yh xx i ((k + 1 : ℕ) : ℝ)
                  have hs1 : 0 ≤ ∑ j, M.α i j * gridBeliefR M State.S yh xx ω k j :=
                    Finset.sum_nonneg (fun j _ => mul_nonneg (hα i hi j) (ih j).1)
                  have hs2 : ∑ j, M.α i j * gridBeliefR M State.S yh xx ω k j ≤ ∑ j, M.α i j :=
                    Finset.sum_le_sum (fun j _ => by
                      have := ih j
                      nlinarith [hα i hi j])
                  have h1 := hθ i hi
                  have h2 := hsum i hi
                  constructor
                  · nlinarith
                  · nlinarith
            have hgmono : ∀ (k : ℕ) (i : Fin n), gridBeliefR M State.S yhat0 (fun _ => false) ω k i ≤
                gridBeliefR M State.S State.R x ω k i := by
              intro k
              induction k with
              | zero => intro i; simp [gridBeliefR]
              | succ k ih =>
                intro i
                simp only [gridBeliefR]
                by_cases hi : i ∈ M.B
                · simp [hi]
                · simp only [hi, if_false]
                  have h1 := mul_le_mul_of_nonneg_left (hpRmono i ((k + 1 : ℕ) : ℝ)) (hθ i hi)
                  have h2 : ∑ j, M.α i j * gridBeliefR M State.S yhat0 (fun _ => false) ω k j ≤
                      ∑ j, M.α i j * gridBeliefR M State.S State.R x ω k j :=
                    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ih j) (hα i hi j))
                  linarith
            have hTn : ¬ T ≤ 0 := not_le.mpr hT
            refine ⟨?_, ?_, ?_⟩
            · intro hc
              unfold beliefR
              simp only [hd, if_false, hTn]
              have hpRd : 19 / 20 ≤ personalR M State.R x ω d T := by
                unfold personalR
                rw [hq]
                have := hBUSlo (M.p d) (hp d).1 (hp d).2 _ _ hc
                rw [hpd] at this ⊢
                linarith
              have hs1 : 0 ≤ ∑ j, M.α d j * gridBeliefR M State.S State.R x ω (⌈T⌉₊ - 1) j :=
                Finset.sum_nonneg (fun j _ => mul_nonneg (hα d hd j) (hgrid _ _ _ j).1)
              rw [hθd]
              nlinarith
            · intro hc
              unfold beliefR
              simp only [hd, if_false, hTn]
              have hpRd : personalR M yhat0 (fun _ => false) ω d T ≤ 1 / 2 := by
                unfold personalR
                rw [hq]
                have := hBUShi (M.p d) (hp d).1 (hp d).2 _ _ hc
                linarith
              have hs2 : ∑ j, M.α d j * gridBeliefR M State.S yhat0 (fun _ => false) ω (⌈T⌉₊ - 1) j ≤
                  ∑ j ∈ Finset.univ.filter (· ∉ M.B), M.α d j := by
                rw [Finset.sum_filter]
                refine Finset.sum_le_sum (fun j _ => ?_)
                have hg := hgrid yhat0 (fun _ => false) (⌈T⌉₊ - 1) j
                by_cases hj : j ∈ M.B
                · simp [hj, hg.2.2 hj]
                · simp only [hj, not_false_eq_true, if_true]
                  nlinarith [hα d hd j]
              rw [hθd]
              nlinarith
            · intro i
              unfold beliefR
              by_cases hi : i ∈ M.B
              · simp [hi]
              · simp only [hi, if_false, hTn]
                have h1 := mul_le_mul_of_nonneg_left (hpRmono i T) (hθ i hi)
                have h2 : ∑ j, M.α i j * gridBeliefR M State.S yhat0 (fun _ => false) ω (⌈T⌉₊ - 1) j ≤
                    ∑ j, M.α i j * gridBeliefR M State.S State.R x ω (⌈T⌉₊ - 1) j :=
                  Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hgmono _ j) (hα i hi j))
                linarith
          -- main generic
          have hmain : ∀ (n : ℕ) (M : Model n) (d : Fin n), M.Standing → M.q = 1 / 2 → M.lam = 1 →
              M.lamStar = 1 → M.ε = 1 / 4 → M.b = 0 → d ∉ M.B →
              M.p d = 19 / 20 → M.θ d = 2 / 3 →
              (∑ j ∈ Finset.univ.filter (· ∉ M.B), M.α d j) ≤ 1 / 10 → ¬ Impervious M := by
            intro n M d hSt hq hl hls he hb hd hpd hθd hw
            obtain ⟨T0, hT0⟩ := hC1 n M d hl hls hpd
            have hn : (0 : ℝ) < n := by
              have := d.isLt
              exact_mod_cast (show 0 < n by omega)
            let σD : DeGrootStrategy n := fun _ π => if 1 / 2 < π then 1 else 0
            let xt : Fin n → Bool := fun i => decide (i = d)
            have hxtd : xt d = true := by simp [xt]
            have hxto : ∀ i, i ≠ d → xt i = false := by intro i hi; simp [xt, hi]
            have hσm : Measurable (fun π : ℝ => if 1 / 2 < π then (1 : ℝ) else 0) :=
              Measurable.ite measurableSet_Ioi measurable_const measurable_const
            have hσ01 : ∀ π : ℝ, 0 ≤ (if 1 / 2 < π then (1 : ℝ) else 0) ∧
                (if 1 / 2 < π then (1 : ℝ) else 0) ≤ 1 := by
              intro π; split_ifs <;> norm_num
            have hσmono : ∀ a b : ℝ, a ≤ b → (if 1 / 2 < a then (1 : ℝ) else 0) ≤
                (if 1 / 2 < b then (1 : ℝ) else 0) := by
              intro a b hab
              split_ifs with h1 h2 <;> first | (push_neg at h2; linarith) | norm_num
            have hBR : IsDeGrootBestResponse M σD := by
              intro i _ π
              refine ⟨hσ01 π, fun h => ?_, fun h => ?_⟩
              · simp only [σD, hb] at h ⊢; rw [if_pos (by linarith)]
              · simp only [σD, hb] at h ⊢; rw [if_neg (by linarith)]
            have hint : ∀ (y yhat : State) (x : Fin n → Bool) (T : ℝ) (i : Fin n),
                Integrable (fun ω => σD i (beliefR M y yhat x ω T i)) (sampleMeasure M y) := by
              intro y yhat x T i
              refine (integrable_const (1 : ℝ)).mono' (hσm.comp (hB n M y yhat x T i)).aestronglyMeasurable
                (Filter.Eventually.of_forall fun ω => ?_)
              have := hσ01 (beliefR M y yhat x ω T i)
              simp only [σD, Function.comp, Real.norm_eq_abs]
              rw [abs_of_nonneg this.1]; exact this.2
            intro hImp
            have hκ : (0 : ℝ) < 1 / (40 * n) := by positivity
            obtain ⟨Tstar, hTs⟩ := hImp _ hκ
            set T : ℝ := max (Tstar + 1) (max T0 1) with hTdef
            have hT : Tstar < T := by
              have := le_max_left (Tstar + 1) (max T0 1); linarith
            have hT1 : 1 ≤ T := le_trans (le_max_right _ _) (le_max_right _ _)
            have hTT0 : T0 ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
            have hTpos : 0 < T := by linarith
            have hex : ∀ y, ∃ a : State × (Fin n → Bool), ∀ a' : State × (Fin n → Bool),
                principalPayoff M T σD y a'.1 a'.2 ≤ principalPayoff M T σD y a.1 a.2 := by
              intro y
              obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ
                (fun a : State × (Fin n → Bool) => principalPayoff M T σD y a.1 a.2) Finset.univ_nonempty
              exact ⟨a, fun a' => ha a' (Finset.mem_univ _)⟩
            choose astar hastar using hex
            let σP : PrincipalStrategy n := fun y => PMF.pure (astar y)
            have hEq : IsEquilibrium M T σP σD := by
              refine ⟨hBR, fun y a ha a' => ?_⟩
              have : a = astar y := by
                by_contra hne
                exact ha (by simp [σP, PMF.pure_apply, hne])
              subst this
              exact hastar y a'
            have hle := hTs T hT σP σD hEq
            -- notation
            set μ := sampleMeasure M State.S with hμ
            set a := astar State.S with ha
            let f : State → (Fin n → Bool) → Fin n → (Sample n) → ℝ :=
              fun yh x i ω => σD i (beliefR M State.S yh x ω T i)
            -- integral identities
            have hpay : ∀ yh x, principalPayoff M T σD State.S yh x =
                (M.B.card : ℝ) * 0 + ∑ i ∈ Finset.univ.filter (· ∉ M.B), ∫ ω, f yh x i ω ∂μ -
                  M.ε * ((Finset.univ.filter fun i => x i = true).card : ℝ) := by
              intro yh x
              simp [principalPayoff, f, μ]
            have hDd := fun (yh : State) ω => hD n M d hSt hq hd hpd hθd hw xt hxtd hxto yh ω T hTpos
            -- monotone terms
            have hmono : ∀ i, ∫ ω, f a.1 (fun _ => false) i ω ∂μ ≤ ∫ ω, f State.R xt i ω ∂μ := by
              intro i
              refine integral_mono (hint _ _ _ _ _) (hint _ _ _ _ _) (fun ω => ?_)
              exact hσmono _ _ ((hDd a.1 ω).2.2 i)
            -- d terms
            have hfd_t : (9 / 20 : ℝ) ≤ ∫ ω, f State.R xt d ω ∂μ := by
              have hms : MeasurableSet {ω : Sample n | countAt M State.R xt ω d T State.S + 1 ≤
                  countAt M State.R xt ω d T State.R} :=
                measurableSet_le ((hBc n M _ _ _ _ _).add measurable_const) (hBc n M _ _ _ _ _)
              have h1 : ∫ ω, ({ω : Sample n | countAt M State.R xt ω d T State.S + 1 ≤
                  countAt M State.R xt ω d T State.R}.indicator 1 ω : ℝ) ∂μ ≤ ∫ ω, f State.R xt d ω ∂μ := by
                refine integral_mono ((integrable_const (1:ℝ)).indicator hms) (hint _ _ _ _ _) (fun ω => ?_)
                by_cases hω : countAt M State.R xt ω d T State.S + 1 ≤ countAt M State.R xt ω d T State.R
                · rw [Set.indicator_of_mem (by exact hω)]
                  have := (hDd a.1 ω).1 hω
                  simp only [f, σD, if_pos this, Pi.one_apply, le_refl]
                · rw [Set.indicator_of_notMem (by exact hω)]
                  exact (hσ01 _).1
              rw [integral_indicator_one hms] at h1
              refine le_trans ?_ h1
              have h2 := hT0 T hTT0 xt hxtd
              rw [Measure.real]
              have h3 : (9 / 20 : ENNReal).toReal = 9 / 20 := by norm_num
              rw [← h3]
              exact ENNReal.toReal_mono (measure_ne_top _ _) h2
            have hfd_0 : ∫ ω, f a.1 (fun _ => false) d ω ∂μ ≤ 1 / 10 := by
              have hms : MeasurableSet {ω : Sample n | countAt M a.1 (fun _ => false) ω d T State.S + 1 ≤
                  countAt M a.1 (fun _ => false) ω d T State.R} :=
                measurableSet_le ((hBc n M _ _ _ _ _).add measurable_const) (hBc n M _ _ _ _ _)
              have h1 : ∫ ω, f a.1 (fun _ => false) d ω ∂μ ≤ ∫ ω, ({ω : Sample n | countAt M a.1 (fun _ => false) ω d T State.S + 1 ≤
                  countAt M a.1 (fun _ => false) ω d T State.R}.indicator 1 ω : ℝ) ∂μ := by
                refine integral_mono (hint _ _ _ _ _) ((integrable_const (1:ℝ)).indicator hms) (fun ω => ?_)
                by_cases hω : countAt M a.1 (fun _ => false) ω d T State.S + 1 ≤
                    countAt M a.1 (fun _ => false) ω d T State.R
                · rw [Set.indicator_of_mem (by exact hω)]
                  exact (hσ01 _).2
                · rw [Set.indicator_of_notMem (by exact hω)]
                  have := (hDd a.1 ω).2.1 (by omega)
                  simp only [f, σD, if_neg (not_lt.mpr this.le), le_refl]
              rw [integral_indicator_one hms] at h1
              refine le_trans h1 ?_
              have h2 := hC2 n M d hl hls hpd T hTpos a.1
              rw [Measure.real]
              have h3 : (1 / 10 : ENNReal).toReal = 1 / 10 := by norm_num
              rw [← h3]
              exact ENNReal.toReal_mono (by norm_num) h2
            -- gain
            have hcard_t : ((Finset.univ.filter fun i => xt i = true).card : ℝ) = 1 := by
              have : (Finset.univ.filter fun i => xt i = true) = {d} := by
                ext i; simp [xt]
              rw [this]; simp
            have hcard_0 : ((Finset.univ.filter fun i : Fin n => (fun _ => false) i = true).card : ℝ) = 0 := by
              simp
            have hdmem : d ∈ Finset.univ.filter (· ∉ M.B) := by simp [hd]
            have hgain : ∑ i ∈ Finset.univ.filter (· ∉ M.B), ∫ ω, f a.1 (fun _ => false) i ω ∂μ + 7 / 20 ≤
                ∑ i ∈ Finset.univ.filter (· ∉ M.B), ∫ ω, f State.R xt i ω ∂μ := by
              rw [← Finset.add_sum_erase _ _ hdmem, ← Finset.add_sum_erase _ _ hdmem]
              have := Finset.sum_le_sum (s := (Finset.univ.filter (· ∉ M.B)).erase d) (fun i _ => hmono i)
              linarith
            have hopt := hastar State.S (State.R, xt)
            rw [← ha, hpay, hpay, hcard_t, he] at hopt
            -- manipulation probabilities
            let r : Fin n → Sample n → ℝ := fun i ω => manipProb M T σD State.S a.1 a.2 ω i
            have hmax01 : ∀ (i : Fin n) (u v : ℝ), 0 ≤ max 0 (σD i u - σD i v) ∧ max 0 (σD i u - σD i v) ≤ 1 := by
              intro i u v
              simp only [σD]
              split_ifs <;> norm_num
            have hSR : ¬ (State.S = State.R) := by decide
            have hr01 : ∀ i ω, 0 ≤ r i ω ∧ r i ω ≤ 1 := by
              intro i ω
              by_cases hi : i ∈ M.B
              · simp [r, manipProb, hi]
              · simp only [r, manipProb, if_neg hi, if_neg hSR]
                exact hmax01 i _ _
            have hrm : ∀ i, Integrable (r i) μ := by
              intro i
              refine (integrable_const (1 : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
              · have : Measurable (r i) := by
                  by_cases hi : i ∈ M.B
                  · simp only [r, manipProb, if_pos hi]; exact measurable_const
                  · simp only [r, manipProb, if_neg hi, if_neg hSR]
                    exact measurable_const.max ((hσm.comp (hB n M _ _ _ T i)).sub (hσm.comp (hB n M _ _ _ T i)))
                exact this.aestronglyMeasurable
              · rw [Real.norm_eq_abs, abs_of_nonneg (hr01 i ω).1]; exact (hr01 i ω).2
            have hrbound : ∀ i ∈ Finset.univ.filter (· ∉ M.B),
                ∫ ω, f a.1 a.2 i ω ∂μ - ∫ ω, f a.1 (fun _ => false) i ω ∂μ ≤ ∫ ω, r i ω ∂μ := by
              intro i hi
              rw [← integral_sub (hint _ _ _ _ _) (hint _ _ _ _ _)]
              refine integral_mono ((hint _ _ _ _ _).sub (hint _ _ _ _ _)) (hrm i) (fun ω => ?_)
              have hiB : i ∉ M.B := by simpa using hi
              simp only [r, manipProb, if_neg hiB, f, if_neg hSR]
              exact le_max_right _ _
            have hsumr : 1 / 10 ≤ ∑ i, ∫ ω, r i ω ∂μ := by
              have h1 := Finset.sum_le_sum hrbound
              rw [Finset.sum_sub_distrib] at h1
              have hc0 : 0 ≤ ((Finset.univ.filter fun i => a.2 i = true).card : ℝ) := by positivity
              have h2 : ∑ i ∈ Finset.univ.filter (· ∉ M.B), ∫ ω, r i ω ∂μ ≤ ∑ i, ∫ ω, r i ω ∂μ :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun i _ _ => integral_nonneg fun ω => (hr01 i ω).1)
              simp only [f] at hopt hgain h1
              nlinarith
            -- countLaw at 0
            have hcl : ∀ (r' : Fin n → ℝ), countLaw r' 0 = ∏ i, (1 - r' i) := by
              intro r'
              simp only [countLaw, Finset.card_eq_zero]
              rw [Finset.sum_filter, Finset.sum_ite_eq']
              simp
            have hprod : ∀ (r' : Fin n → ℝ), (∀ i, 0 ≤ r' i ∧ r' i ≤ 1) →
                ∏ i, (1 - r' i) ≤ 1 - (∑ i, r' i) / n ∧ 0 ≤ ∏ i, (1 - r' i) ∧ ∏ i, (1 - r' i) ≤ 1 := by
              intro r' h01
              have hj : ∀ j, ∏ i, (1 - r' i) ≤ 1 - r' j := by
                intro j
                rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
                have : ∏ i ∈ Finset.univ.erase j, (1 - r' i) ≤ 1 :=
                  Finset.prod_le_one (fun i _ => by linarith [(h01 i).2]) (fun i _ => by linarith [(h01 i).1])
                have h0 : 0 ≤ 1 - r' j := by linarith [(h01 j).2]
                nlinarith
              have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Finset.sum_sub_distrib] at hsum
              refine ⟨?_, Finset.prod_nonneg (fun i _ => by linarith [(h01 i).2]),
                Finset.prod_le_one (fun i _ => by linarith [(h01 i).2]) (fun i _ => by linarith [(h01 i).1])⟩
              have : (∑ i, r' i) / n ≤ 1 - ∏ i, (1 - r' i) := by
                rw [div_le_iff₀ hn]; linarith
              linarith
            have hGS : manipLawGiven M T σP σD State.S 0 ≤ 1 - 1 / (10 * n) := by
              have : manipLawGiven M T σP σD State.S 0 = ∫ ω, countLaw (manipProb M T σD State.S a.1 a.2 ω) 0 ∂μ := by
                rw [manipLawGiven, Finset.sum_eq_single (astar State.S)]
                · simp [σP, μ, ← ha]
                · intro b _ hb; simp [σP, PMF.pure_apply, hb]
                · simp
              rw [this]
              have hI : ∫ ω, countLaw (manipProb M T σD State.S a.1 a.2 ω) 0 ∂μ ≤
                  ∫ ω, (1 - (∑ i, r i ω) / n) ∂μ := by
                refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_) ?_
                  (Filter.Eventually.of_forall fun ω => ?_)
                · show (0:ℝ) ≤ countLaw (manipProb M T σD State.S a.1 a.2 ω) 0
                  rw [hcl]; exact (hprod (fun i => r i ω) (fun i => hr01 i ω)).2.1
                · exact (integrable_const 1).sub ((integrable_finset_sum _ fun i _ => hrm i).div_const _)
                · simp only; rw [hcl]; exact (hprod (fun i => r i ω) (fun i => hr01 i ω)).1
              refine le_trans hI ?_
              rw [integral_sub (integrable_const 1) ((integrable_finset_sum _ fun i _ => hrm i).div_const _),
                integral_div, integral_finset_sum _ (fun i _ => hrm i)]
              simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
              have : 1 / 10 / (n : ℝ) ≤ (∑ i, ∫ ω, r i ω ∂μ) / n := div_le_div_of_nonneg_right hsumr hn.le
              have h2 : 1 / (10 * (n : ℝ)) = 1 / 10 / n := by field_simp
              linarith
            have hGR : manipLawGiven M T σP σD State.R 0 ≤ 1 := by
              have : manipLawGiven M T σP σD State.R 0 = ∫ ω, countLaw (manipProb M T σD State.R (astar State.R).1 (astar State.R).2 ω) 0 ∂(sampleMeasure M State.R) := by
                rw [manipLawGiven, Finset.sum_eq_single (astar State.R)]
                · simp [σP]
                · intro b _ hb; simp [σP, PMF.pure_apply, hb]
                · simp
              rw [this]
              have h01 : ∀ ω i, 0 ≤ manipProb M T σD State.R (astar State.R).1 (astar State.R).2 ω i ∧
                  manipProb M T σD State.R (astar State.R).1 (astar State.R).2 ω i ≤ 1 := by
                intro ω i
                by_cases hi : i ∈ M.B
                · simp [manipProb, hi]
                · simp only [manipProb, if_neg hi, if_pos rfl]
                  exact hmax01 i _ _
              have hI := integral_mono_of_nonneg (μ := sampleMeasure M State.R)
                (f := fun ω => countLaw (manipProb M T σD State.R (astar State.R).1 (astar State.R).2 ω) 0)
                (g := fun _ => (1 : ℝ))
                (Filter.Eventually.of_forall fun ω => by
                  simp only; rw [hcl]; exact (hprod _ (h01 ω)).2.1) (integrable_const 1)
                (Filter.Eventually.of_forall fun ω => by
                  simp only; rw [hcl]; exact (hprod _ (h01 ω)).2.2)
              simpa using hI
            have hML : manipLaw M T σP σD 0 = 1 / 2 * manipLawGiven M T σP σD State.S 0 +
                1 / 2 * manipLawGiven M T σP σD State.R 0 := by
              simp [manipLaw, Finset.univ, Fintype.elems, priorOf, hq]
              norm_num
            rw [hML] at hle
            have : 1 / (40 * (n : ℝ)) < 1 / (20 * n) := by
              apply one_div_lt_one_div_of_lt (by positivity); linarith
            have h3 : 1 / (20 * (n : ℝ)) = 1 / 2 * (1 / (10 * n)) := by field_simp; norm_num
            linarith
          -- A: the model
          have hA : ∀ k : ℕ, 3 ≤ k → ∃ (n : ℕ) (M : Model n) (adj : Fin n → Fin n → Prop) (d : Fin n),
              M.Standing ∧ M.GameDomain ∧ M.q = 1 / 2 ∧ M.lam = 1 ∧ M.lamStar = 1 ∧
              M.ε = 1 / 4 ∧ M.b = 0 ∧ M.Assumption1 adj ∧ IsDense M.B M.α 0 ∧ M.B.card = k - 1 ∧
              d ∉ M.B ∧ M.p d = 19 / 20 ∧ M.θ d = 2 / 3 ∧
              (∑ j ∈ Finset.univ.filter (· ∉ M.B), M.α d j) ≤ 1 / 10 := by
            intro k hk
            obtain ⟨n, hn⟩ : ∃ n, n = 6 * k := ⟨_, rfl⟩
            obtain ⟨c, hc⟩ : ∃ c, c = 5 * k + 1 := ⟨_, rfl⟩
            have hcn : n = c + (k - 1) := by omega
            have hc1 : 1 < c := by omega
            have hcpos : 0 < c := by omega
            have hN : (n : ℝ) = 6 * k := by rw [hn]; push_cast; ring
            have hk3 : (3:ℝ) ≤ k := by exact_mod_cast hk
            have hNpos : (0:ℝ) < n := by rw [hN]; linarith
            have hk1 : ((k - 1 : ℕ) : ℝ) = (k:ℝ) - 1 := by
              rw [Nat.cast_sub (by omega)]; simp
            obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (1/3 - 1/(n:ℝ)) / ((k:ℝ) - 1) := ⟨_, rfl⟩
            have hwsum : 1 / (n:ℝ) + ((k:ℝ) - 1) * w = 1/3 := by
              rw [hw, mul_div_cancel₀ _ (by linarith)]; ring
            have hwge : 1 / (n:ℝ) ≤ w := by
              rw [hw, le_div_iff₀ (by linarith), hN]
              have h6 : (0:ℝ) < 6 * k := by linarith
              rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h6]
              have : (1 / 3 - 1 / (6 * (k:ℝ))) * (6 * k) = 2 * k - 1 := by field_simp; ring
              linarith
            have hwpos : 0 < w := lt_of_lt_of_le (by positivity) hwge
            obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ → ℝ, f = fun a b => if a = 0 then
                (if b = 1 then 1/(n:ℝ) else if c ≤ b then w else 0)
                else if a < c then (if b = (a+1) % c then 1 else 0) else 0 := ⟨_, rfl⟩
            have hf01 : f 0 1 = 1 / (n:ℝ) := by simp [hf]
            have hf0B : ∀ b, c ≤ b → f 0 b = w := by
              intro b hb
              have h1 : b ≠ 1 := by omega
              simp [hf, h1, hb]
            have hf0o : ∀ b, b ≠ 1 → b < c → f 0 b = 0 := by
              intro b h1 h2
              have h3 : ¬ c ≤ b := by omega
              simp [hf, h1, h3]
            have hfa : ∀ a, 0 < a → a < c → ∀ b, f a b = if b = (a+1) % c then 1 else 0 := by
              intro a h1 h2 b
              have h3 : a ≠ 0 := by omega
              simp [hf, h2, h3]
            have hsumR : ∀ g : ℕ → ℝ, ∑ j : Fin n, g j.val = ∑ x ∈ Finset.range n, g x :=
              fun g => Fin.sum_univ_eq_sum_range g n
            have hfnn : ∀ a b, 0 ≤ f a b := by
              intro a b; rw [hf]; dsimp only; split_ifs <;> first | positivity | linarith
            have hrow0 : ∑ x ∈ Finset.range n, f 0 x = 1/3 := by
              rw [hcn, Finset.sum_range_add, Finset.sum_eq_single 1]
              · rw [hf01, ← hwsum, Finset.sum_congr rfl (fun x _ => hf0B (c + x) (by omega))]
                simp [hk1]
              · intro b _ hb; exact hf0o b hb (by simpa using ‹b ∈ Finset.range c›)
              · intro h; simp at h; omega
            have hrowa : ∀ a, 0 < a → a < c → ∑ x ∈ Finset.range n, f a x = 1 := by
              intro a h1 h2
              rw [Finset.sum_congr rfl (fun x _ => hfa a h1 h2 x), Finset.sum_ite_eq']
              have : (a + 1) % c < n := by have := Nat.mod_lt (a+1) hcpos; omega
              simp [this]
            refine ⟨n, ⟨Finset.univ.filter (fun i : Fin n => c ≤ i.val),
              fun i => if i.val = 0 then 2/3 else 0, fun i j => f i.val j.val,
              fun i => if i.val = 0 then 19/20 else 1/2, 1/2, 1, 1, 1/4, 0⟩,
              fun i j => c ≤ i.val ∨ 0 < f i.val j.val, ⟨0, by omega⟩,
              ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · -- Standing
              refine ⟨fun i => ?_, fun i _ => ?_, fun i _ j => hfnn _ _, fun i hi => ?_⟩
              · dsimp only; split_ifs <;> norm_num
              · dsimp only; split_ifs <;> norm_num
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
                dsimp only
                rw [hsumR (fun x => f i.val x)]
                by_cases h0 : i.val = 0
                · rw [h0, hrow0]; simp; norm_num
                · rw [hrowa i.val (by omega) hi]; simp [h0]
            · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
                by norm_num⟩
            · refine ⟨fun i => ?_, fun i hi j => ?_, ?_, fun i hi => ?_, ⟨⟨0, by omega⟩, by simp; norm_num⟩⟩
              · dsimp only; split_ifs <;> norm_num
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
                simp [not_le.mpr hi]
              · intro i j _
                have hb0 : c < n := by omega
                let b0 : Fin n := ⟨c, hb0⟩
                let z0 : Fin n := ⟨0, by omega⟩
                have hz : ∀ t : ℕ, ∀ i : Fin n, 0 < i.val → i.val < c → c - i.val = t →
                    Relation.ReflTransGen (fun i j : Fin n => c ≤ i.val ∨ 0 < f i.val j.val) i z0 := by
                  intro t
                  induction t with
                  | zero => intro i _ h2 h3; omega
                  | succ t ih =>
                    intro i h1 h2 h3
                    by_cases hlast : i.val + 1 = c
                    · apply Relation.ReflTransGen.single
                      right
                      rw [hfa _ h1 h2]
                      simp [z0, hlast]
                    · have hi1 : i.val + 1 < c := by omega
                      apply Relation.ReflTransGen.head (b := ⟨i.val + 1, by omega⟩)
                      · right; rw [hfa _ h1 h2]; simp [Nat.mod_eq_of_lt hi1]
                      · exact ih _ (by simp) hi1 (by simp; omega)
                have hR : ∀ i : Fin n, Relation.ReflTransGen
                    (fun i j : Fin n => c ≤ i.val ∨ 0 < f i.val j.val) i b0 := by
                  intro i
                  by_cases hB : c ≤ i.val
                  · exact Relation.ReflTransGen.single (Or.inl hB)
                  · have h0w : 0 < f 0 c := by rw [hf0B c le_rfl]; exact hwpos
                    by_cases h0 : i.val = 0
                    · exact Relation.ReflTransGen.single (Or.inr (by rw [h0]; exact h0w))
                    · exact (hz _ i (by omega) (by omega) rfl).tail (Or.inr h0w)
                exact Relation.TransGen.tail' (hR i) (Or.inl le_rfl)
              · dsimp only; split_ifs <;> norm_num
            · refine ⟨by simpa using hNpos, fun i hi j => ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
              rw [add_zero]
              have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
              have hlogw : -Real.log w ≤ Real.log n := by
                have := Real.log_le_log (by positivity) hwge
                rw [one_div, Real.log_inv] at this; linarith
              have hstep : ∀ u : ℕ, 0 < f (u % c) ((u + 1) % c) ∧
                  -Real.log (f (u % c) ((u + 1) % c)) = if u % c = 0 then Real.log n else 0 := by
                intro u
                have hu1 : (u + 1) % c = (u % c + 1) % c := by
                  rw [Nat.add_mod, Nat.mod_eq_of_lt hc1]
                by_cases h0 : u % c = 0
                · rw [hu1, h0, zero_add, Nat.mod_eq_of_lt hc1, hf01]
                  refine ⟨by positivity, ?_⟩
                  simp [Real.log_inv]
                · have hlt := Nat.mod_lt u hcpos
                  rw [hfa _ (Nat.pos_of_ne_zero h0) hlt, hu1]; simp [h0]
              have hzero : ∀ s < c, ∀ t, t < (c - s) % c + c → (s + t) % c = 0 → t = (c - s) % c := by
                intro s hs t ht h
                by_cases hs0 : s = 0
                · subst hs0
                  simp only [Nat.sub_zero, Nat.mod_self, zero_add] at ht h ⊢
                  rw [Nat.mod_eq_of_lt ht] at h; exact h
                · have hcs : (c - s) % c = c - s := Nat.mod_eq_of_lt (by omega)
                  rw [hcs] at ht ⊢
                  by_cases hlt : s + t < c
                  · rw [Nat.mod_eq_of_lt hlt] at h; omega
                  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
              have hreach : ∀ s < c, (s + (c - s) % c) % c = 0 := by
                intro s hs
                by_cases hs0 : s = 0
                · subst hs0; simp
                · rw [Nat.mod_eq_of_lt (by omega : c - s < c), show s + (c - s) = c by omega]
                  simp
              have hsumle : ∀ (ℓ t0 : ℕ) (g : Fin ℓ → ℝ),
                  (∀ t : Fin ℓ, g t ≤ if t.val = t0 then Real.log n else 0) → ∑ t, g t ≤ Real.log n := by
                intro ℓ t0 g hg
                calc ∑ t, g t ≤ ∑ t : Fin ℓ, (if t.val = t0 then Real.log n else 0) :=
                      Finset.sum_le_sum (fun t _ => hg t)
                  _ = ∑ x ∈ Finset.range ℓ, (if x = t0 then Real.log n else 0) :=
                      Fin.sum_univ_eq_sum_range (fun x => if x = t0 then Real.log n else 0) ℓ
                  _ ≤ Real.log n := by rw [Finset.sum_ite_eq']; split_ifs <;> linarith
              unfold logDist
              by_cases hj : j.val < c
              · set ℓ := (c - i.val) % c + j.val with hℓ
                let v : Fin (ℓ + 1) → Fin n := fun t =>
                  ⟨(i.val + t.val) % c, by have := Nat.mod_lt (i.val + t.val) hcpos; omega⟩
                have hv0 : v 0 = i := Fin.ext (by simp [v, Nat.mod_eq_of_lt hi])
                have hvl : v (Fin.last ℓ) = j := Fin.ext (by
                  simp only [v, Fin.val_last]
                  rw [hℓ, ← add_assoc, Nat.add_mod, hreach _ hi, zero_add, Nat.mod_mod,
                    Nat.mod_eq_of_lt hj])
                have hw : IsLogWalk (Finset.univ.filter (fun i : Fin n => c ≤ i.val))
                    (fun i j => f i.val j.val) ℓ v := by
                  intro t
                  refine ⟨by simp [v]; exact Nat.mod_lt _ hcpos, ?_⟩
                  simp only [v, Fin.val_castSucc, Fin.val_succ, ← add_assoc]
                  exact (hstep _).1
                refine (iInf_le _ ℓ).trans ((iInf_le _ v).trans ((iInf_le _ ⟨hv0, hvl, hw⟩).trans ?_))
                rw [EReal.coe_le_coe_iff]
                unfold logCost
                apply hsumle ℓ ((c - i.val) % c)
                intro t
                simp only [v, Fin.val_castSucc, Fin.val_succ, ← add_assoc]
                rw [(hstep _).2]
                by_cases h1 : (i.val + t.val) % c = 0
                · rw [if_pos h1, if_pos (hzero _ hi _ (by have := t.isLt; omega) h1)]
                · rw [if_neg h1]; split_ifs <;> linarith
              · set ℓ0 := (c - i.val) % c with hℓ0
                let v : Fin (ℓ0 + 1 + 1) → Fin n := fun t => if t.val ≤ ℓ0 then
                  ⟨(i.val + t.val) % c, by have := Nat.mod_lt (i.val + t.val) hcpos; omega⟩ else j
                have hv0 : v 0 = i := by
                  simp only [v, Fin.val_zero, zero_le, if_true]
                  exact Fin.ext (by simp [Nat.mod_eq_of_lt hi])
                have hvl : v (Fin.last _) = j := by simp [v]
                have hw : IsLogWalk (Finset.univ.filter (fun i : Fin n => c ≤ i.val))
                    (fun i j => f i.val j.val) (ℓ0 + 1) v := by
                  intro t
                  have ht := t.isLt
                  have hc' : (t.castSucc : Fin (ℓ0 + 1 + 1)).val ≤ ℓ0 := by simp; omega
                  refine ⟨by simp only [v, if_pos hc']; simp; exact Nat.mod_lt _ hcpos, ?_⟩
                  simp only [v, if_pos hc']
                  by_cases hs : (t.succ : Fin (ℓ0 + 1 + 1)).val ≤ ℓ0
                  · rw [if_pos hs]
                    simp only [Fin.val_castSucc, Fin.val_succ, ← add_assoc]
                    exact (hstep _).1
                  · rw [if_neg hs]
                    have htl : t.val = ℓ0 := by simp at hs; omega
                    simp only [Fin.val_castSucc, htl, hℓ0, hreach _ hi]
                    rw [hf0B _ (by omega)]; exact hwpos
                refine (iInf_le _ (ℓ0 + 1)).trans ((iInf_le _ v).trans
                  ((iInf_le _ ⟨hv0, hvl, hw⟩).trans ?_))
                rw [EReal.coe_le_coe_iff]
                unfold logCost
                apply hsumle (ℓ0 + 1) ℓ0
                intro t
                have ht := t.isLt
                have hc' : (t.castSucc : Fin (ℓ0 + 1 + 1)).val ≤ ℓ0 := by simp; omega
                simp only [v, if_pos hc']
                by_cases hs : (t.succ : Fin (ℓ0 + 1 + 1)).val ≤ ℓ0
                · rw [if_pos hs]
                  simp only [Fin.val_castSucc, Fin.val_succ, ← add_assoc]
                  rw [(hstep _).2]
                  have hne : t.val ≠ ℓ0 := by simp at hs; omega
                  have h1 : (i.val + t.val) % c ≠ 0 := fun h => hne (hzero _ hi _ (by omega) h)
                  rw [if_neg h1]; split_ifs <;> linarith
                · rw [if_neg hs]
                  have htl : t.val = ℓ0 := by simp at hs; omega
                  simp only [Fin.val_castSucc, htl, hℓ0, hreach _ hi, if_true]
                  rw [hf0B _ (by omega)]; exact hlogw
            · rw [Finset.card_filter]
              rw [Fin.sum_univ_eq_sum_range (fun x => if c ≤ x then 1 else 0) n, hcn,
                Finset.sum_range_add]
              rw [Finset.sum_eq_zero (fun x hx => by simp at hx; simp; omega)]
              simp
            · simp; omega
            · simp
            · simp
            · rw [Finset.sum_filter]
              dsimp only
              have := hsumR (fun x => if ¬ c ≤ x then f 0 x else 0)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
              rw [this]
              have hg : ∀ x ∈ Finset.range n, (if ¬ c ≤ x then f 0 x else 0) =
                  if x = 1 then 1 / (n:ℝ) else 0 := by
                intro x _
                by_cases h1 : x = 1
                · subst h1; simp [hf01]; omega
                · by_cases h2 : c ≤ x
                  · simp [h1, h2]
                  · simp [h1, h2, hf0o x h1 (by omega)]
              rw [Finset.sum_congr rfl hg, Finset.sum_ite_eq']
              have : 1 ∈ Finset.range n := by simp; omega
              rw [if_pos this, div_le_div_iff₀ hNpos (by norm_num), hN]
              linarith
          intro mstar
          obtain ⟨n, M, adj, d, hSt, hGD, hq, hl, hls, he, hb, hA1, hDen, hcard, hd, hpd, hθd, hw⟩ :=
            hA (mstar + 3) (by omega)
          refine ⟨n, M, adj, hSt, hGD, hq, hl, hls, he, hb, hA1, hDen, by omega, by omega,
            hmain n M d hSt hq hl hls he hb hd hpd hθd hw⟩)
