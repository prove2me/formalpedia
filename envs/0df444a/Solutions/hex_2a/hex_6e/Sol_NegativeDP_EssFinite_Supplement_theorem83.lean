-- Prove2me | solution 1 for NegativeDP.EssFinite.Supplement.theorem83
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:21:02.46868+00:00
-- url     : https://prove2.me/submissions/6d316331-8bf9-4052-8494-102537afe084

import Mathlib
import Definitions.hex_04.hex_f9.Def_DiscountedDP_Stationary_Model
import Definitions.hex_6d.hex_4d.Def_DiscountedDP_Stationary_Return
import Definitions.hex_8f.hex_c7.Def_DiscountedDP_Stationary_Operators
import Definitions.hex_65.hex_fd.Def_NegativeDP_EssFinite_Supplement_Model
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open DiscountedDP.Stationary (Hist Plan MarkovPlan Problem I T Ta U optReturn IsOptimal IsBM supNorm stationary IsGenerated IsGeneratedPlan)

open NegativeDP
open NegativeDP.EssFinite
open NegativeDP.EssFinite.Supplement

variable {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]

/-- Theorem 8.3 (p. 886), discounted case: if there exists an optimal policy `π*` (optimal
against every randomized history-dependent policy), then there exists an optimal stationary
policy `f^(∞)`. The negative case is the published `NegativeDP.Stationary.theorem83`. -/
theorem solution (P : Problem S A) (h : ∃ π : Plan (S := S) (A := A), IsOptimal P π) :
    ∃ f : {g : S → A // Measurable g}, IsOptimal P (stationary f).toPlan := by
      classical
      letI : IsMarkovKernel P.q := P.q_markov
      have hhist (ρ : Plan (S := S) (A := A)) (s : S) (n : ℕ) :
          IsProbabilityMeasure (DiscountedDP.Stationary.historyLaw P ρ s n) := by
        induction n with
        | zero => change IsProbabilityMeasure (Measure.dirac _); exact Measure.dirac.isProbabilityMeasure
        | succ n ih =>
          letI := ih
          letI := ρ.κ_markov n
          letI : IsMarkovKernel (DiscountedDP.Stationary.nextKernel P n) := by
            dsimp [DiscountedDP.Stationary.nextKernel]
            infer_instance
          unfold DiscountedDP.Stationary.historyLaw
          apply Measure.isProbabilityMeasure_map
          · fun_prop
      have hstage (ρ : Plan (S := S) (A := A)) (s : S) (n : ℕ) :
          IsProbabilityMeasure (DiscountedDP.Stationary.stageLaw P ρ s n) := by
        letI := hhist ρ s n
        letI := ρ.κ_markov n
        dsimp [DiscountedDP.Stationary.stageLaw, DiscountedDP.Stationary.nextKernel]
        infer_instance
      obtain ⟨C, hC⟩ := P.r_bounded
      have hC0 : 0 ≤ C := (abs_nonneg (P.r (Classical.choice ‹Nonempty S›,
          Classical.choice ‹Nonempty A›, Classical.choice ‹Nonempty S›))).trans (hC _)
      have hreward (ρ : Plan (S := S) (A := A)) (s : S) (n : ℕ) :
          |DiscountedDP.Stationary.stageReward P ρ s n| ≤ C := by
        letI := hstage ρ s n
        simpa [DiscountedDP.Stationary.stageReward, Real.norm_eq_abs] using
          (norm_integral_le_of_norm_le_const (μ := DiscountedDP.Stationary.stageLaw P ρ s n)
            (f := fun x => P.r (x.1.1.2, x.1.2, x.2))
            (Filter.Eventually.of_forall fun x => hC _))
      have hsum (ρ : Plan (S := S) (A := A)) (s : S) :
          Summable (fun n : ℕ => P.β ^ n * DiscountedDP.Stationary.stageReward P ρ s n) := by
        apply Summable.of_norm_bounded (g := fun n : ℕ => P.β ^ n * C)
        · exact (summable_geometric_of_lt_one P.β_nonneg P.β_lt_one).mul_right C
        · intro n
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.β_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hreward ρ s n) (pow_nonneg P.β_nonneg _)
      have hbound (ρ : Plan (S := S) (A := A)) (s : S) :
          |I P ρ s| ≤ C / (1 - P.β) := by
        have hmajor : HasSum (fun n : ℕ => P.β ^ n * C) (C / (1 - P.β)) := by
          convert (hasSum_geometric_of_lt_one P.β_nonneg P.β_lt_one).mul_right C using 1 <;> first | rfl | ring
        have ht := tsum_of_norm_bounded hmajor (f := fun n : ℕ =>
          P.β ^ n * DiscountedDP.Stationary.stageReward P ρ s n) (fun n => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.β_nonneg _)]
            exact mul_le_mul_of_nonneg_left (hreward ρ s n) (pow_nonneg P.β_nonneg _))
        exact ht
      have hsupp : ∀ {X : Type _} {Y : Type _} [MeasurableSpace X]
          [MeasurableSpace Y] [MetricSpace Y] [CompleteSpace Y]
          [SecondCountableTopology Y] [BorelSpace Y] [Nonempty Y]
          (κ : Kernel X Y) (hκ : ∀ x, κ x ≠ 0),
          ∃ f : X → Y, Measurable f ∧ ∀ x, f x ∈ (κ x).support := by
        intro X Y mX mY dY cY sY bY neY κ hκ
        let d : ℕ → Y := TopologicalSpace.denseSeq Y
        have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq Y
        let r : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
        have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
        have hcover (n : ℕ) : (⋃ j, Metric.ball (d j) (r n)) = Set.univ := by
          ext y
          simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          obtain ⟨j, hj⟩ := hd.exists_dist_lt y (hr n)
          exact ⟨j, by simpa only [Metric.mem_ball, dist_comm] using hj⟩
        have hex (x : X) (n : ℕ) (B : Set Y) (hB : κ x B ≠ 0) :
            ∃ j, κ x (B ∩ Metric.ball (d j) (r n)) ≠ 0 := by
          by_contra! h
          have hz := measure_iUnion_null h
          rw [← Set.inter_iUnion, hcover, Set.inter_univ] at hz
          exact hB hz
        have hzero (x : X) : ∃ j, κ x (Metric.ball (d j) (r 0)) ≠ 0 := by
          simpa only [Set.univ_inter] using hex x 0 Set.univ (fun hz => hκ x (Measure.measure_univ_eq_zero.mp hz))
        let first : X → ℕ := fun x => Nat.find (hzero x)
        have hfirst : Measurable first := measurable_find hzero
          (fun j => ((κ.measurable_coe Metric.isOpen_ball.measurableSet) (measurableSet_singleton 0)).compl)
        let step : ℕ → X → ℕ → ℕ := fun n x j =>
          if h : κ x (Metric.ball (d j) (r n)) ≠ 0 then
            Nat.find (hex x (n + 1) (Metric.ball (d j) (r n)) h)
          else 0
        have hstep (n j : ℕ) : Measurable (fun x => step n x j) := by
          dsimp [step]
          refine Measurable.dite (s := {x | κ x (Metric.ball (d j) (r n)) ≠ 0})
            (f := fun x => Nat.find (hex x.val (n + 1) (Metric.ball (d j) (r n)) x.property))
            (g := fun _ => 0) ?_ measurable_const ?_
          · apply measurable_find
            intro k
            exact (((κ.measurable_coe (Metric.isOpen_ball.measurableSet.inter
              Metric.isOpen_ball.measurableSet)).comp measurable_subtype_coe)
                (measurableSet_singleton 0)).compl
          · exact ((κ.measurable_coe Metric.isOpen_ball.measurableSet) (measurableSet_singleton 0)).compl
        let idx : ℕ → X → ℕ := fun n => Nat.rec first (fun n f x => step n x (f x)) n
        have hidx (n : ℕ) : Measurable (idx n) := by
          induction n with
          | zero => exact hfirst
          | succ n ih =>
            exact Measurable.comp (measurable_from_prod_countable_right (f := fun z : ℕ × X => step n z.2 z.1) (fun j => hstep n j))
              (ih.prodMk measurable_id)
        have hpos (n : ℕ) (x : X) : κ x (Metric.ball (d (idx n x)) (r n)) ≠ 0 := by
          induction n with
          | zero => exact Nat.find_spec (hzero x)
          | succ n ih =>
            have ht := Nat.find_spec (hex x (n + 1) (Metric.ball (d (idx n x)) (r n)) ih)
            have hi : idx (n + 1) x = Nat.find (hex x (n + 1)
                (Metric.ball (d (idx n x)) (r n)) ih) := by
              simp only [idx, Nat.rec_add_one, step, dif_pos ih]
            rw [hi]
            exact ne_zero_of_lt (lt_of_lt_of_le (pos_iff_ne_zero.mpr ht) (measure_mono Set.inter_subset_right))
        have hdist (x : X) (n : ℕ) :
            dist (d (idx n x)) (d (idx (n + 1) x)) ≤ 2 * (1 / 2 : ℝ) ^ n := by
          have hp := hpos n x
          have hi : idx (n + 1) x = Nat.find (hex x (n + 1)
              (Metric.ball (d (idx n x)) (r n)) hp) := by
            simp only [idx, Nat.rec_add_one, step, dif_pos hp]
          have ht := Nat.find_spec (hex x (n + 1) (Metric.ball (d (idx n x)) (r n)) hp)
          rw [← hi] at ht
          obtain ⟨y, hy, hy'⟩ := nonempty_of_measure_ne_zero ht
          have htri := dist_triangle (d (idx n x)) y (d (idx (n + 1) x))
          rw [Metric.mem_ball, dist_comm y] at hy
          rw [Metric.mem_ball] at hy'
          dsimp [r] at hy hy'
          rw [pow_succ] at hy'
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]
        have hc (x : X) : CauchySeq (fun n => d (idx n x)) :=
          cauchySeq_of_le_geometric (1 / 2) 2 (by norm_num) (hdist x)
        choose f hf using fun x => cauchySeq_tendsto_of_complete (hc x)
        refine ⟨f, ?_, ?_⟩
        · exact measurable_of_tendsto_metrizable (fun n => (measurable_of_countable d).comp (hidx n)) (tendsto_pi_nhds.mpr hf)
        · intro x
          have hs (n : ℕ) : (Metric.ball (d (idx n x)) (r n) ∩ (κ x).support).Nonempty :=
            (κ x).nonempty_inter_support_of_pos (pos_iff_ne_zero.mpr (hpos n x))
          choose z hz hz' using hs
          have hlim : Tendsto z atTop (𝓝 (f x)) := by
            apply (tendsto_iff_dist_tendsto_zero).2
            have ht : Tendsto (fun n => dist (z n) (d (idx n x))) atTop (𝓝 0) :=
              squeeze_zero (fun n => dist_nonneg) (fun n => (hz n).le)
                (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
            have ht' := ht.add ((tendsto_iff_dist_tendsto_zero).1 (hf x))
            exact squeeze_zero (fun n => dist_nonneg) (fun n => dist_triangle _ _ _) (by simpa using ht')
          exact Measure.isClosed_support.mem_of_tendsto hlim (Filter.Eventually.of_forall hz')
      have hsel : ∀ {X : Type _} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
          (κ : Kernel X A) [IsMarkovKernel κ] (R : Set (X × A)),
          MeasurableSet R → (∀ x, κ x (Prod.mk x ⁻¹' R) ≠ 0) →
          ∃ f : X → A, Measurable f ∧ ∀ x, (x, f x) ∈ R := by
        intro X mX stdX neX κ hκ R hR hpos
        letI := upgradeStandardBorel X
        letI := upgradeStandardBorel A
        let old : TopologicalSpace (X × A) := inferInstance
        have hclosedFiber (x : X) : @IsClosed (X × A) old {z | z.1 = x} :=
          isClosed_eq continuous_fst continuous_const
        obtain ⟨top, hle, hpol, hclosed, hopen⟩ := hR.isClopenable
        have hb : @borel (X × A) top = (inferInstance : MeasurableSpace (X × A)) := by
          rw [borel_eq_borel_of_le hpol (inferInstance : @PolishSpace (X × A) old) hle]
          exact BorelSpace.measurable_eq.symm
        letI : TopologicalSpace (X × A) := top
        letI : PolishSpace (X × A) := hpol
        letI : BorelSpace (X × A) := ⟨hb.symm⟩
        letI := TopologicalSpace.upgradeIsCompletelyMetrizable (X × A)
        let θ : Kernel X (X × A) := (Kernel.id ×ₖ κ).restrict hR
        have hθ (x : X) : θ x ≠ 0 := by
          intro hz
          have he := congrArg (fun μ : Measure (X × A) => μ Set.univ) hz
          have heq : θ x Set.univ = κ x (Prod.mk x ⁻¹' R) := by
            dsimp only [θ]
            rw [Kernel.restrict_apply, Measure.restrict_apply_univ,
              Kernel.id_prod_apply' _ _ hR]
          rw [heq] at he
          exact hpos x he
        obtain ⟨f, hf, hfs⟩ := hsupp θ hθ
        have hfR (x : X) : f x ∈ R := by
          apply (θ x).support_subset_of_isClosed hclosed _ (hfs x)
          dsimp [θ]
          rw [Kernel.restrict_apply]
          exact ae_restrict_mem hR
        have hfst (x : X) : (f x).1 = x := by
          have hc : IsClosed {z : X × A | z.1 = x} :=
            ⟨hle _ (hclosedFiber x).isOpen_compl⟩
          have hae : {z : X × A | z.1 = x} ∈ ae (θ x) := by
            change {z : X × A | z.1 = x} ∈ ae (((Kernel.id ×ₖ κ) x).restrict R)
            apply ae_restrict_of_ae
            have he : (Kernel.id ×ₖ κ) x {z : X × A | z.1 ≠ x} = 0 := by
              rw [Kernel.id_prod_apply' _ _ (by measurability)]
              simp
            exact he
          exact (θ x).support_subset_of_isClosed hc hae (hfs x)
        refine ⟨fun x => (f x).2, ?_, fun x => ?_⟩
        · exact measurable_snd.comp hf
        · have hpair : f x = (x, (f x).2) := by ext <;> simp [hfst]
          rw [← hpair]
          exact hfR x
      have hpur : ∀ {X : Type _} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
          (κ : Kernel X A) [IsMarkovKernel κ] (u : X × A → ℝ),
          Measurable u → (∃ M : ℝ, ∀ z, |u z| ≤ M) →
          ∃ f : X → A, Measurable f ∧ ∀ x, (∫ a, u (x, a) ∂κ x) ≤ u (x, f x) := by
        intro X mX stdX neX κ hκ u hu huB
        obtain ⟨M, hM⟩ := huB
        have hint (x : X) : Integrable (fun a => u (x, a)) (κ x) :=
          Integrable.of_bound ((hu.comp measurable_prodMk_left).aestronglyMeasurable) M
            (Filter.Eventually.of_forall (fun a => hM _))
        have hm : Measurable (fun x => ∫ a, u (x, a) ∂κ x) :=
          hu.stronglyMeasurable.integral_kernel_prod_right'.measurable
        apply hsel κ {z | (∫ a, u (z.1, a) ∂κ z.1) ≤ u z}
        · exact measurableSet_le (hm.comp measurable_fst) hu
        · intro x
          exact (measure_integral_le_pos (hint x)).ne'
      have htel (a b : ℕ → ℝ) (B : ℝ)
          (hb : ∀ n, |b n| ≤ B)
          (ha : Summable (fun n : ℕ => P.β ^ n * a n))
          (hstep : ∀ n, b n ≤ a n + P.β * b (n + 1)) :
          b 0 ≤ ∑' n : ℕ, P.β ^ n * a n := by
        have hfin (n : ℕ) : b 0 ≤ (∑ k ∈ Finset.range n, P.β ^ k * a k) + P.β ^ n * b n := by
          induction n with
          | zero => simp
          | succ n ih =>
            have hs := mul_le_mul_of_nonneg_left (hstep n) (pow_nonneg P.β_nonneg n)
            rw [Finset.sum_range_succ, pow_succ]
            nlinarith
        have hterm : Tendsto (fun n : ℕ => P.β ^ n * b n) atTop (𝓝 0) := by
          apply tendsto_zero_iff_norm_tendsto_zero.mpr
          apply squeeze_zero (g := fun n : ℕ => P.β ^ n * B) (fun n => norm_nonneg _)
          · intro n
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.β_nonneg _)]
            exact mul_le_mul_of_nonneg_left (hb n) (pow_nonneg P.β_nonneg _)
          · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one P.β_nonneg P.β_lt_one).mul_const B
        simpa using ge_of_tendsto ((ha.hasSum.tendsto_sum_nat).add hterm) (Filter.Eventually.of_forall hfin)
      have hn (n : ℕ) (ha : Hist S A n × A) :
          DiscountedDP.Stationary.nextKernel P n ha = P.q (ha.1.2, ha.2) := by
        unfold DiscountedDP.Stationary.nextKernel
        rw [Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]
      have hnextM (n : ℕ) : IsMarkovKernel (DiscountedDP.Stationary.nextKernel P n) := by
        dsimp [DiscountedDP.Stationary.nextKernel]
        infer_instance
      have hhistm (ρ : Plan (S := S) (A := A)) (n : ℕ) :
          Measurable (fun s => DiscountedDP.Stationary.historyLaw P ρ s n) := by
        induction n with
        | zero =>
          exact (Measure.measurable_dirac).comp (measurable_const.prodMk measurable_id)
        | succ n ih =>
          letI := ρ.κ_markov n
          letI := hnextM n
          letI (s : S) := hhist ρ s n
          have hm₁ : Measurable (fun s => DiscountedDP.Stationary.historyLaw P ρ s n ⊗ₘ ρ.κ n) := by
            simp_rw [Measure.compProd_eq_comp_prod]
            exact (Measure.measurable_bind' (Kernel.id ×ₖ ρ.κ n).measurable).comp ih
          have hm₂ : Measurable (fun s =>
              (DiscountedDP.Stationary.historyLaw P ρ s n ⊗ₘ ρ.κ n) ⊗ₘ
                DiscountedDP.Stationary.nextKernel P n) := by
            rw [show (fun s => (DiscountedDP.Stationary.historyLaw P ρ s n ⊗ₘ ρ.κ n) ⊗ₘ
                DiscountedDP.Stationary.nextKernel P n) = (fun s =>
                  (Kernel.id ×ₖ DiscountedDP.Stationary.nextKernel P n) ∘ₘ
                    (DiscountedDP.Stationary.historyLaw P ρ s n ⊗ₘ ρ.κ n)) by
              funext s; exact Measure.compProd_eq_comp_prod _ _]
            exact (Measure.measurable_bind'
              (Kernel.id ×ₖ DiscountedDP.Stationary.nextKernel P n).measurable).comp hm₁
          exact (Measure.measurable_map _ (by fun_prop)).comp hm₂
      let H (ρ : Plan (S := S) (A := A)) (n : ℕ) : Kernel S (Hist S A n) :=
        ⟨fun s => DiscountedDP.Stationary.historyLaw P ρ s n, hhistm ρ n⟩
      have hH (ρ : Plan (S := S) (A := A)) (n : ℕ) : IsMarkovKernel (H ρ n) :=
        ⟨fun s => hhist ρ s n⟩
      let sn (n : ℕ) : ((Hist S A n × A) × S) → Hist S A (n + 1) :=
        fun x => NegativeDP.Switching.Hist.snoc x.1.1 x.1.2 x.2
      have hsn (n : ℕ) : Measurable (sn n) := by
        dsimp [sn, NegativeDP.Switching.Hist.snoc]
        fun_prop
      have hstepInt (ρ : Plan (S := S) (A := A)) (s : S) (n : ℕ)
          (F : ((Hist S A n × A) × S) → ℝ) (hF : Measurable F)
          (M : ℝ) (hFB : ∀ z, |F z| ≤ M) :
          (∫ z, F z ∂DiscountedDP.Stationary.stageLaw P ρ s n) =
            ∫ h, ∫ a, ∫ t, F ((h, a), t) ∂P.q (h.2, a) ∂ρ.κ n h
              ∂DiscountedDP.Stationary.historyLaw P ρ s n := by
        letI := ρ.κ_markov n
        letI := hhist ρ s n
        letI := hnextM n
        have hi : Integrable F (DiscountedDP.Stationary.stageLaw P ρ s n) := by
          letI := hstage ρ s n
          exact Integrable.of_bound hF.aestronglyMeasurable M
            (by simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall hFB)
        rw [show DiscountedDP.Stationary.stageLaw P ρ s n =
          (DiscountedDP.Stationary.historyLaw P ρ s n ⊗ₘ ρ.κ n) ⊗ₘ
            DiscountedDP.Stationary.nextKernel P n from rfl]
        rw [Measure.integral_compProd hi]
        rw [Measure.integral_compProd]
        · simp_rw [hn]
        · apply Integrable.of_bound
            hF.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable M
          filter_upwards with z
          have ht := norm_integral_le_of_norm_le_const (μ := DiscountedDP.Stationary.nextKernel P n z)
            (f := fun t => F (z, t)) (C := M) (by
              simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall (fun t => hFB (z, t)))
          simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using ht
      have hhistInt (ρ : Plan (S := S) (A := A)) (s : S) (n : ℕ)
          (F : Hist S A (n + 1) → ℝ) (hF : Measurable F)
          (M : ℝ) (hFB : ∀ z, |F z| ≤ M) :
          (∫ h, F h ∂DiscountedDP.Stationary.historyLaw P ρ s (n + 1)) =
            ∫ h, ∫ a, ∫ t, F (sn n ((h, a), t)) ∂P.q (h.2, a) ∂ρ.κ n h
              ∂DiscountedDP.Stationary.historyLaw P ρ s n := by
        change (∫ h, F h ∂(DiscountedDP.Stationary.stageLaw P ρ s n).map (sn n)) = _
        rw [integral_map (hsn n).aemeasurable hF.aestronglyMeasurable]
        exact hstepInt ρ s n (F ∘ sn n) (hF.comp (hsn n)) M (fun z => hFB _)
      have hstageMeas (ρ : Plan (S := S) (A := A)) (n : ℕ) :
          Measurable (fun s => DiscountedDP.Stationary.stageReward P ρ s n) := by
        letI := ρ.κ_markov n
        letI := hH ρ n
        letI := hnextM n
        let J : Kernel S ((Hist S A n × A) × S) :=
          (Kernel.id ×ₖ DiscountedDP.Stationary.nextKernel P n) ∘ₖ
            ((Kernel.id ×ₖ ρ.κ n) ∘ₖ H ρ n)
        have heq (s : S) : J s = DiscountedDP.Stationary.stageLaw P ρ s n := by
          dsimp only [J]
          rw [Kernel.comp_apply, Kernel.comp_apply]
          simp only [← Measure.compProd_eq_comp_prod]
          rfl
        have hm : Measurable (fun s => ∫z, P.r (z.1.1.2, z.1.2, z.2) ∂J s) :=
          (P.r_measurable.comp (by fun_prop)).stronglyMeasurable.integral_kernel.measurable
        simpa only [heq, DiscountedDP.Stationary.stageReward] using hm
      have hIMeas (ρ : Plan (S := S) (A := A)) : Measurable (I P ρ) :=
        Measurable.tsum (fun n => measurable_const.mul (hstageMeas ρ n))
      have hmi : ∀ (n : ℕ)
          (κ : Kernel S (Hist S A n)) [IsMarkovKernel κ] (μ : Measure S) [IsProbabilityMeasure μ]
          (f : Hist S A n → ℝ), Measurable f → (∃ M : ℝ, ∀ y, |f y| ≤ M) →
          (∫ y, f y ∂κ ∘ₘ μ) = ∫ x, ∫ y, f y ∂κ x ∂μ := by
        intro n κ hκ μ hμ f hf hB
        obtain ⟨M, hM⟩ := hB
        rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
        · rfl
        · exact Integrable.of_bound hf.aestronglyMeasurable M
            (by simpa only [Real.norm_eq_abs] using Filter.Eventually.of_forall hM)
      obtain ⟨πs, hopt⟩ := h
      haveI : MeasurableSingletonClass (Hist S A 0) :=
        inferInstanceAs (MeasurableSingletonClass ((Fin 0 → S × A) × S))
      have hβ0 := P.β_nonneg
      have hβ1 := P.β_lt_one
      set v : S → ℝ := I P πs with hv_def
      have hvm : Measurable v := hIMeas πs
      set B : ℝ := C / (1 - P.β) with hB_def
      have hB0 : 0 ≤ B := div_nonneg hC0 (by linarith)
      have hvB : ∀ s, |v s| ≤ B := hbound πs
      have hsumB : ∀ (x : ℕ → ℝ) (M : ℝ), (∀ n, |x n| ≤ M) → Summable (fun n => P.β ^ n * x n) := by
        intro x M hx
        apply Summable.of_norm_bounded (g := fun n : ℕ => P.β ^ n * M)
        · exact (summable_geometric_of_lt_one P.β_nonneg P.β_lt_one).mul_right M
        · intro n
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.β_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hx n) (pow_nonneg P.β_nonneg _)
      have hrvB : ∀ x t, |P.r x + P.β * v t| ≤ C + B := by
        intro x t
        have h1 := hC x
        have h2 := hvB t
        have h3 : |P.β * v t| ≤ B := by
          rw [abs_mul, abs_of_nonneg hβ0]
          nlinarith [abs_nonneg (v t)]
        exact (abs_add_le _ _).trans (by linarith)
      have hTam : Measurable (fun x : S × A => Ta P x.2 v x.1) := by
        have hs : StronglyMeasurable (fun y : (S × A) × S => P.r (y.1.1, y.1.2, y.2) + P.β * v y.2) :=
          ((P.r_measurable.comp (by fun_prop)).add (measurable_const.mul (hvm.comp measurable_snd))).stronglyMeasurable
        exact (hs.integral_kernel_prod_right' (κ := P.q)).measurable
      have hTaB : ∀ a s, |Ta P a v s| ≤ C + B := by
        intro a s
        simpa [DiscountedDP.Stationary.Ta, Real.norm_eq_abs] using
          (norm_integral_le_of_norm_le_const (μ := P.q (s, a))
            (f := fun t => P.r (s, a, t) + P.β * v t)
            (Filter.Eventually.of_forall fun t => hrvB _ t))
      -- lintegral recursion
      have L1 : ∀ (σ : Plan (S := S) (A := A)) s n (G : Hist S A (n+1) → ℝ≥0∞), Measurable G →
          ∫⁻ h, G h ∂DiscountedDP.Stationary.historyLaw P σ s (n+1) =
            ∫⁻ h, ∫⁻ a, ∫⁻ t, G (sn n ((h, a), t)) ∂P.q (h.2, a) ∂σ.κ n h
              ∂DiscountedDP.Stationary.historyLaw P σ s n := by
        intro σ s n G hG
        have := σ.κ_markov n
        have := hhist σ s n
        have := hnextM n
        change ∫⁻ h, G h ∂(DiscountedDP.Stationary.stageLaw P σ s n).map (sn n) = _
        rw [lintegral_map hG (hsn n)]
        rw [show DiscountedDP.Stationary.stageLaw P σ s n =
          (DiscountedDP.Stationary.historyLaw P σ s n ⊗ₘ σ.κ n) ⊗ₘ
            DiscountedDP.Stationary.nextKernel P n from rfl]
        refine (Measure.lintegral_compProd (hG.comp (hsn n))).trans ?_
        refine (Measure.lintegral_compProd ?_).trans ?_
        · exact (hG.comp (hsn n)).lintegral_kernel_prod_right'
        · refine lintegral_congr fun h => lintegral_congr fun a => ?_
          rw [hn]
          try rfl
      have hGm : ∀ (σ : Plan (S := S) (A := A)) n (F : Hist S A (n+1) → ℝ≥0∞), Measurable F →
          Measurable (fun h : Hist S A n =>
            ∫⁻ a, ∫⁻ t, F (sn n ((h, a), t)) ∂P.q (h.2, a) ∂σ.κ n h) := by
        intro σ n F hF
        have := σ.κ_markov n
        have := hnextM n
        have e : (fun x : Hist S A n × A => ∫⁻ t, F (sn n ((x.1, x.2), t)) ∂P.q (x.1.2, x.2)) =
            fun x => ∫⁻ t, F (sn n (x, t)) ∂DiscountedDP.Stationary.nextKernel P n x := by
          funext x; rw [hn]
        have hm2 : Measurable (fun x : Hist S A n × A =>
            ∫⁻ t, F (sn n ((x.1, x.2), t)) ∂P.q (x.1.2, x.2)) := by
          rw [e]; exact (hF.comp (hsn n)).lintegral_kernel_prod_right'
        exact hm2.lintegral_kernel_prod_right'
      -- the prefix plan
      have htailm : ∀ n, Measurable (fun h : Hist S A (n+1) =>
          ((((fun i => h.1 i.succ) : Fin n → S × A), h.2) : Hist S A n)) := by
        intro n
        exact (measurable_pi_lambda _ (fun i => (measurable_pi_apply i.succ).comp measurable_fst)).prodMk
          measurable_snd
      let pre : A → Plan (S := S) (A := A) := fun a =>
        { κ := fun n => match n with
            | 0 => Kernel.const _ (Measure.dirac a)
            | m + 1 => (πs.κ m).comap _ (htailm m)
          κ_markov := fun n => by
            cases n with
            | zero => dsimp only; infer_instance
            | succ m => haveI := πs.κ_markov m; exact Kernel.IsMarkovKernel.comap (πs.κ m) (htailm m) }
      let cns : S → A → (n : ℕ) → Hist S A n → Hist S A (n+1) := fun s a n h =>
        ((Fin.cons (s, a) h.1 : Fin (n+1) → S × A), h.2)
      have hcnsm : ∀ s a n, Measurable (cns s a n) := by
        intro s a n
        refine (measurable_pi_lambda _ (fun i => ?_)).prodMk measurable_snd
        cases i using Fin.cases with
        | zero => simp only [Fin.cons_zero]; exact measurable_const
        | succ i => simp only [Fin.cons_succ]; exact (measurable_pi_apply i).comp measurable_fst
      have hcomm : ∀ s a n (h : Hist S A n) a' t,
          cns s a (n+1) (sn n ((h, a'), t)) = sn (n+1) ((cns s a n h, a'), t) := by
        intro s a n h a' t
        show ((Fin.cons (s, a) (Fin.insertNth (Fin.last n) (h.2, a') h.1) : Fin (n+2) → S × A), t) =
          ((Fin.insertNth (Fin.last (n+1)) (h.2, a') (Fin.cons (s, a) h.1) : Fin (n+2) → S × A), t)
        rw [Fin.insertNth_last', Fin.insertNth_last', Fin.cons_snoc_eq_snoc_cons]
      have hcomm0 : ∀ s a t, sn 0 ((((fun i : Fin 0 => Fin.elim0 i), s), a), t) =
          cns s a 0 ((fun i : Fin 0 => Fin.elim0 i), t) := by
        intro s a t
        show ((Fin.insertNth (Fin.last 0) (s, a) (fun i : Fin 0 => Fin.elim0 i) : Fin 1 → S × A), t) =
          ((Fin.cons (s, a) (fun i : Fin 0 => Fin.elim0 i) : Fin 1 → S × A), t)
        congr 1
        funext i
        rw [Fin.fin_one_eq_zero i, Fin.insertNth_last']
        rfl
      have S1 : ∀ a n s (F : Hist S A (n+1) → ℝ≥0∞), Measurable F →
          ∫⁻ h, F h ∂DiscountedDP.Stationary.historyLaw P (pre a) s (n+1) =
            ∫⁻ s1, ∫⁻ h, F (cns s a n h) ∂DiscountedDP.Stationary.historyLaw P πs s1 n ∂P.q (s, a) := by
        intro a n
        induction n with
        | zero =>
          intro s F hF
          refine (L1 (pre a) s 0 F hF).trans ?_
          refine (lintegral_dirac' (α := Hist S A 0) ((fun i : Fin 0 => Fin.elim0 i), s) (hGm (pre a) 0 F hF)).trans ?_
          refine Eq.trans ?_ (lintegral_congr fun s1 => (lintegral_dirac' (α := Hist S A 0)
            ((fun i : Fin 0 => Fin.elim0 i), s1) (hF.comp (hcnsm s a 0))).symm)
          change ∫⁻ a', ∫⁻ t, F (sn 0 ((((fun i : Fin 0 => Fin.elim0 i), s), a'), t)) ∂P.q (s, a')
            ∂(Measure.dirac a) = _
          rw [lintegral_dirac]
          exact lintegral_congr fun t => by rw [hcomm0]; rfl
        | succ n ih =>
          intro s F hF
          refine (L1 (pre a) s (n+1) F hF).trans ?_
          refine (ih s _ (hGm (pre a) (n+1) F hF)).trans ?_
          refine lintegral_congr fun s1 => ?_
          refine Eq.trans ?_ (L1 πs s1 n (F ∘ cns s a (n+1)) (hF.comp (hcnsm s a (n+1)))).symm
          refine lintegral_congr fun h => ?_
          change ∫⁻ a', ∫⁻ t, F (sn (n+1) ((cns s a n h, a'), t)) ∂P.q (h.2, a') ∂πs.κ n h =
            ∫⁻ a', ∫⁻ t, F (cns s a (n+1) (sn n ((h, a'), t))) ∂P.q (h.2, a') ∂πs.κ n h
          simp only [hcomm]
      have M1 : ∀ a n s, DiscountedDP.Stationary.historyLaw P (pre a) s (n+1) =
          (Kernel.map (H πs n) (cns s a n)) ∘ₘ P.q (s, a) := by
        intro a n s
        ext B hB
        rw [Measure.bind_apply hB (Kernel.measurable _).aemeasurable]
        rw [← lintegral_indicator_one hB, S1 a n s _ (measurable_one.indicator hB)]
        refine lintegral_congr fun s1 => ?_
        rw [Kernel.map_apply _ (hcnsm s a n), Measure.map_apply (hcnsm s a n) hB,
          ← lintegral_indicator_one ((hcnsm s a n) hB)]
        rfl
      let R : Plan (S := S) (A := A) → (n : ℕ) → Hist S A n → ℝ := fun σ n h =>
        ∫ a, ∫ t, P.r (h.2, a, t) ∂P.q (h.2, a) ∂σ.κ n h
      have hR : ∀ σ s n, DiscountedDP.Stationary.stageReward P σ s n =
          ∫ h, R σ n h ∂DiscountedDP.Stationary.historyLaw P σ s n := fun σ s n =>
        hstepInt σ s n (fun z => P.r (z.1.1.2, z.1.2, z.2)) (P.r_measurable.comp (by fun_prop)) C
          (fun z => hC _)
      have hRm : ∀ σ n, Measurable (R σ n) := by
        intro σ n
        have := σ.κ_markov n
        have := hnextM n
        have e : (fun x : Hist S A n × A => ∫ t, P.r (x.1.2, x.2, t) ∂P.q (x.1.2, x.2)) =
            fun x => ∫ t, P.r (x.1.2, x.2, t) ∂DiscountedDP.Stationary.nextKernel P n x := by
          funext x; rw [hn]
        have hm2 : StronglyMeasurable (fun x : Hist S A n × A =>
            ∫ t, P.r (x.1.2, x.2, t) ∂P.q (x.1.2, x.2)) := by
          rw [e]
          exact (P.r_measurable.comp (f := fun y : (Hist S A n × A) × S => (y.1.1.2, y.1.2, y.2))
            (by fun_prop)).stronglyMeasurable.integral_kernel_prod_right'
        exact (hm2.integral_kernel_prod_right' (κ := σ.κ n)).measurable
      have hRB : ∀ σ n h, |R σ n h| ≤ C := by
        intro σ n h
        have := σ.κ_markov n
        have hin : ∀ a, ‖∫ t, P.r (h.2, a, t) ∂P.q (h.2, a)‖ ≤ C := by
          intro a
          simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := P.q (h.2, a))
            (f := fun t => P.r (h.2, a, t)) (Filter.Eventually.of_forall fun t => hC _)
        simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := σ.κ n h)
            (f := fun a => ∫ t, P.r (h.2, a, t) ∂P.q (h.2, a)) (Filter.Eventually.of_forall hin)
      have S2 : ∀ a n s, DiscountedDP.Stationary.stageReward P (pre a) s (n+1) =
          ∫ s1, DiscountedDP.Stationary.stageReward P πs s1 n ∂P.q (s, a) := by
        intro a n s
        haveI := hH πs n
        haveI := Kernel.IsMarkovKernel.map (H πs n) (hcnsm s a n)
        rw [hR, M1, hmi (n+1) _ _ _ (hRm _ _) ⟨C, hRB _ _⟩]
        refine integral_congr_ae (Filter.Eventually.of_forall fun s1 => ?_)
        change ∫ y, R (pre a) (n+1) y ∂(Kernel.map (H πs n) (cns s a n)) s1 =
          DiscountedDP.Stationary.stageReward P πs s1 n
        rw [hR, Kernel.map_apply _ (hcnsm s a n),
          integral_map (hcnsm s a n).aemeasurable (hRm _ _).aestronglyMeasurable]
        rfl
      have hstageInt : ∀ (σ : Plan (S := S) (A := A)) (n : ℕ) (μ : Measure S) [IsProbabilityMeasure μ],
          Integrable (fun s1 => DiscountedDP.Stationary.stageReward P σ s1 n) μ := by
        intro σ n μ _
        exact Integrable.of_bound (hstageMeas σ n).aestronglyMeasurable C
          (Filter.Eventually.of_forall fun s1 => by simpa [Real.norm_eq_abs] using hreward σ s1 n)
      have S3 : ∀ a s, I P (pre a) s = (∫ t, P.r (s, a, t) ∂P.q (s, a)) +
          P.β * ∫ s1, I P πs s1 ∂P.q (s, a) := by
        intro a s
        have h0 : DiscountedDP.Stationary.stageReward P (pre a) s 0 = ∫ t, P.r (s, a, t) ∂P.q (s, a) := by
          rw [hR]
          change ∫ h, R (pre a) 0 h ∂(Measure.dirac ((fun i : Fin 0 => Fin.elim0 i), s) : Measure (Hist S A 0)) = _
          refine (integral_dirac (α := Hist S A 0) (R (pre a) 0) _).trans ?_
          change ∫ a', ∫ t, P.r (s, a', t) ∂P.q (s, a') ∂(Measure.dirac a) = _
          rw [integral_dirac]
        unfold DiscountedDP.Stationary.I
        rw [(hsum (pre a) s).tsum_eq_zero_add, pow_zero, one_mul, h0]
        congr 1
        simp_rw [S2, pow_succ]
        have hint : ∀ n, Integrable (fun s1 => P.β ^ n * DiscountedDP.Stationary.stageReward P πs s1 n)
            (P.q (s, a)) := fun n => (hstageInt πs n _).const_mul _
        have hsn : Summable (fun n => ∫ s1, ‖P.β ^ n * DiscountedDP.Stationary.stageReward P πs s1 n‖
            ∂P.q (s, a)) := by
          apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ0 hβ1).mul_right C)
          intro n
          have ht := norm_integral_le_of_norm_le_const (μ := P.q (s, a))
            (f := fun s1 => ‖P.β ^ n * DiscountedDP.Stationary.stageReward P πs s1 n‖) (C := P.β ^ n * C)
            (Filter.Eventually.of_forall fun s1 => by
              rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 _)]
              exact mul_le_mul_of_nonneg_left (hreward πs s1 n) (pow_nonneg hβ0 _))
          simpa using ht
        rw [← integral_tsum_of_summable_integral_norm hint hsn, ← tsum_mul_left]
        congr 1
        funext n
        rw [integral_const_mul]
        ring
      have hrint : ∀ s a, Integrable (fun t => P.r (s, a, t)) (P.q (s, a)) := fun s a =>
        Integrable.of_bound (P.r_measurable.comp (by fun_prop)).aestronglyMeasurable C
          (Filter.Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using hC _)
      have hvint : ∀ (μ : Measure S) [IsProbabilityMeasure μ], Integrable v μ := fun μ _ =>
        Integrable.of_bound hvm.aestronglyMeasurable B
          (Filter.Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using hvB t)
      have hexc : ∀ a s, Ta P a v s ≤ v s := by
        intro a s
        have h1 := hopt (pre a) s
        rw [S3] at h1
        have e : Ta P a v s = (∫ t, P.r (s, a, t) ∂P.q (s, a)) + P.β * ∫ s1, v s1 ∂P.q (s, a) := by
          unfold DiscountedDP.Stationary.Ta
          rw [integral_add (hrint s a) ((hvint _).const_mul _), integral_const_mul]
        rw [e]
        exact h1
      have E1 : ∀ (τ : Plan (S := S) (A := A)) s n,
          DiscountedDP.Stationary.stageReward P τ s n +
            P.β * ∫ h, v h.2 ∂DiscountedDP.Stationary.historyLaw P τ s (n+1) =
          ∫ h, ∫ a, Ta P a v h.2 ∂τ.κ n h ∂DiscountedDP.Stationary.historyLaw P τ s n := by
        intro τ s n
        haveI := hstage τ s n
        have e2 : ∫ h, v h.2 ∂DiscountedDP.Stationary.historyLaw P τ s (n+1) =
            ∫ z, v z.2 ∂DiscountedDP.Stationary.stageLaw P τ s n := by
          change ∫ h, v h.2 ∂(DiscountedDP.Stationary.stageLaw P τ s n).map (sn n) = _
          exact integral_map (f := fun h : Hist S A (n+1) => v h.2) (hsn n).aemeasurable
            (hvm.comp measurable_snd).aestronglyMeasurable
        rw [e2]
        unfold DiscountedDP.Stationary.stageReward
        rw [← integral_const_mul, ← integral_add]
        · exact hstepInt τ s n (fun z => P.r (z.1.1.2, z.1.2, z.2) + P.β * v z.2)
            ((P.r_measurable.comp (by fun_prop)).add (measurable_const.mul (hvm.comp measurable_snd)))
            (C + B) (fun z => hrvB _ _)
        · exact Integrable.of_bound (P.r_measurable.comp (by fun_prop)).aestronglyMeasurable C
            (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hC _)
        · exact Integrable.of_bound (measurable_const.mul (hvm.comp measurable_snd)).aestronglyMeasurable B
            (Filter.Eventually.of_forall fun z => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hβ0]
              nlinarith [abs_nonneg (v z.2), hvB z.2])
      have hbB : ∀ (τ : Plan (S := S) (A := A)) s n,
          |∫ h, v h.2 ∂DiscountedDP.Stationary.historyLaw P τ s n| ≤ B := by
        intro τ s n
        haveI := hhist τ s n
        simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
          (μ := DiscountedDP.Stationary.historyLaw P τ s n) (f := fun h => v h.2)
          (Filter.Eventually.of_forall fun h => hvB h.2)
      have hdir : ∀ (τ : Plan (S := S) (A := A)) s (g : Hist S A 0 → ℝ),
          ∫ h, g h ∂DiscountedDP.Stationary.historyLaw P τ s 0 = g ((fun i : Fin 0 => Fin.elim0 i), s) := by
        intro τ s g
        change ∫ h, g h ∂(Measure.dirac ((fun i : Fin 0 => Fin.elim0 i), s) : Measure (Hist S A 0)) = _
        exact integral_dirac (α := Hist S A 0) g _
      have hstep0 : ∀ s, v s ≤ ∫ a, Ta P a v s ∂πs.κ 0 ((fun i : Fin 0 => Fin.elim0 i), s) := by
        intro s
        let a' : ℕ → ℝ := fun n => DiscountedDP.Stationary.stageReward P πs s n
        let b' : ℕ → ℝ := fun n => ∫ h, v h.2 ∂DiscountedDP.Stationary.historyLaw P πs s n
        have hineq : ∀ n, a' n + P.β * b' (n+1) ≤ b' n := by
          intro n
          haveI := hhist πs s n
          haveI := πs.κ_markov n
          show DiscountedDP.Stationary.stageReward P πs s n +
            P.β * ∫ h, v h.2 ∂DiscountedDP.Stationary.historyLaw P πs s (n+1) ≤ b' n
          rw [E1]
          apply integral_mono
          · refine Integrable.of_bound
              ((hTam.comp (f := fun y : Hist S A n × A => (y.1.2, y.2)) (by fun_prop)).stronglyMeasurable.integral_kernel_prod_right' (κ := πs.κ n)).aestronglyMeasurable (C + B) ?_
            refine Filter.Eventually.of_forall fun h => ?_
            simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := πs.κ n h)
              (f := fun a => Ta P a v h.2) (Filter.Eventually.of_forall fun a => by
                simpa [Real.norm_eq_abs] using hTaB a h.2)
          · exact Integrable.of_bound (hvm.comp measurable_snd).aestronglyMeasurable B
              (Filter.Eventually.of_forall fun h => by simpa [Real.norm_eq_abs] using hvB h.2)
          · intro h
            calc ∫ a, Ta P a v h.2 ∂πs.κ n h ≤ ∫ a, v h.2 ∂πs.κ n h :=
                  integral_mono (Integrable.of_bound (hTam.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (C + B)
                    (Filter.Eventually.of_forall fun a => by simpa [Real.norm_eq_abs] using hTaB a h.2))
                    (integrable_const _) (fun a => hexc a h.2)
              _ = v h.2 := by simp
        have ht := htel (fun n => -a' (n+1)) (fun n => -b' (n+1)) B
          (fun n => by rw [abs_neg]; exact hbB πs s (n+1))
          (hsumB _ C (fun n => by rw [abs_neg]; exact hreward πs s (n+1)))
          (fun n => by linarith [hineq (n+1)])
        have hv : v s = a' 0 + P.β * ∑' n, P.β ^ n * a' (n+1) := by
          show I P πs s = _
          unfold DiscountedDP.Stationary.I
          rw [(hsum πs s).tsum_eq_zero_add, ← tsum_mul_left]
          simp only [pow_zero, one_mul, a', pow_succ]
          congr 1
          congr 1
          funext n
          ring
        have hc0 : a' 0 + P.β * b' 1 = ∫ a, Ta P a v s ∂πs.κ 0 ((fun i : Fin 0 => Fin.elim0 i), s) := by
          show DiscountedDP.Stationary.stageReward P πs s 0 +
            P.β * ∫ h, v h.2 ∂DiscountedDP.Stationary.historyLaw P πs s (0+1) = _
          rw [E1, hdir]
        have ht' : ∑' n, P.β ^ n * a' (n+1) ≤ b' 1 := by
          simp only [mul_neg, tsum_neg] at ht
          linarith
        rw [← hc0, hv]
        have := mul_le_mul_of_nonneg_left ht' hβ0
        linarith
      have hκ0m : Measurable (fun s : S => (((fun i : Fin 0 => Fin.elim0 i), s) : Hist S A 0)) :=
        measurable_const.prodMk measurable_id
      haveI := πs.κ_markov 0
      haveI hκc : IsMarkovKernel ((πs.κ 0).comap _ hκ0m) := Kernel.IsMarkovKernel.comap (πs.κ 0) hκ0m
      obtain ⟨f₀, hf₀m, hf₀⟩ := hpur ((πs.κ 0).comap _ hκ0m) (fun x : S × A => Ta P x.2 v x.1) hTam
        ⟨C + B, fun z => hTaB _ _⟩
      have hTf : ∀ s, v s ≤ Ta P (f₀ s) v s := fun s => (hstep0 s).trans (hf₀ s)
      refine ⟨⟨f₀, hf₀m⟩, fun π s => (hopt π s).trans ?_⟩
      have hineq : ∀ n, (∫ h, v h.2 ∂DiscountedDP.Stationary.historyLaw P (stationary ⟨f₀, hf₀m⟩).toPlan s n) ≤
          DiscountedDP.Stationary.stageReward P (stationary ⟨f₀, hf₀m⟩).toPlan s n +
            P.β * ∫ h, v h.2 ∂DiscountedDP.Stationary.historyLaw P (stationary ⟨f₀, hf₀m⟩).toPlan s (n+1) := by
        intro n
        haveI := hhist (stationary ⟨f₀, hf₀m⟩).toPlan s n
        haveI := (stationary ⟨f₀, hf₀m⟩).toPlan.κ_markov n
        rw [E1]
        apply integral_mono
        · exact Integrable.of_bound (hvm.comp measurable_snd).aestronglyMeasurable B
            (Filter.Eventually.of_forall fun h => by simpa [Real.norm_eq_abs] using hvB h.2)
        · refine Integrable.of_bound
            ((hTam.comp (f := fun y : Hist S A n × A => (y.1.2, y.2)) (by fun_prop)).stronglyMeasurable.integral_kernel_prod_right' (κ := (stationary ⟨f₀, hf₀m⟩).toPlan.κ n)).aestronglyMeasurable (C + B) ?_
          refine Filter.Eventually.of_forall fun h => ?_
          simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := (stationary ⟨f₀, hf₀m⟩).toPlan.κ n h)
            (f := fun a => Ta P a v h.2) (Filter.Eventually.of_forall fun a => by
              simpa [Real.norm_eq_abs] using hTaB a h.2)
        · intro h
          have e : (stationary ⟨f₀, hf₀m⟩).toPlan.κ n h = Measure.dirac (f₀ h.2) :=
            Kernel.deterministic_apply (hf₀m.comp measurable_snd) h
          refine (hTf h.2).trans_eq ?_
          refine Eq.trans ?_ (congrArg (fun μ => ∫ a, Ta P a v h.2 ∂μ) e).symm
          exact (integral_dirac (fun a => Ta P a v h.2) (f₀ h.2)).symm
      have ht := htel (fun n => DiscountedDP.Stationary.stageReward P (stationary ⟨f₀, hf₀m⟩).toPlan s n)
        (fun n => ∫ h, v h.2 ∂DiscountedDP.Stationary.historyLaw P (stationary ⟨f₀, hf₀m⟩).toPlan s n) B
        (hbB _ s) (hsum _ s) hineq
      rw [hdir] at ht
      exact ht
