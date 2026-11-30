-- Prove2me | solution 1 for ArapostathisAC.VanishingDiscount.Supplement.theorem_6_6
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:15:49.950399+00:00
-- url     : https://prove2.me/submissions/a7538f75-d3e3-42d2-8315-2bec6e813656

import Mathlib
import Definitions.hex_90.hex_14.Def_ArapostathisAC_CanonicalTriplet_CMP
import Definitions.hex_b6.hex_06.Def_ArapostathisAC_VanishingDiscount_Supplement_BorelCriteria
import Definitions.hex_5f.hex_f6.Def_ArapostathisAC_VanishingDiscount_Supplement_BorelOptimality

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal
open ArapostathisAC.CanonicalTriplet

open ArapostathisAC
open ArapostathisAC.VanishingDiscount
open ArapostathisAC.VanishingDiscount.Supplement

/-- Theorem 6.6 (p. 323), on Borel spaces with possibly unbounded costs and the standing
Assumptions 2.2 and 2.3 (p. 288, assumed throughout the paper). Under Assumptions 6.8 and 6.11, or under Assumptions 6.9–6.11, there exist a
constant `ρ*` and a measurable function `h`, bounded below, satisfying the ACOI (6.12) with its
minimum attained; every `f ∈ Π_SD` realizing the minimum on the right-hand side of (6.12) is
average optimal, and `ρ* = J*(x)` is the minimum average cost at every `x`. -/
theorem solution {S A : Type*} [TopologicalSpace S] [MetrizableSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] [StandardBorelSpace S]
    [TopologicalSpace A] [MetrizableSpace A] [SecondCountableTopology A] [MeasurableSpace A]
    [BorelSpace A] [StandardBorelSpace A]
    (M : BorelCMP S A) (h22 : Assumption22 M) (h23 : Assumption23 M)
    (hA : (Assumption68 M ∧ Assumption611 M) ∨
      (Assumption69 M ∧ Assumption610 M ∧ Assumption611 M)) :
    ∃ ρs : ℝ, ∃ h : S → ℝ, Measurable h ∧ BddBelow (Set.range h) ∧ ACOI M ρs h ∧
      (∀ f : StationaryPolicy M, RealizesACOIMin M h f → IsAvgOptimal M f) ∧
      ∀ x, (optAvg M x : EReal) = (ρs : EReal) := by
        classical
        ------------------------------------------------------------------
        -- (T21) discounted DCOE on Borel spaces (proof of theorem_2_1)
        have T21 : ∀ β ∈ Set.Ioo (0 : ℝ) 1,
          (∀ x, (discValue M β x : EReal) =
              discBellman M β (fun y => (discValue M β y : EReal)) x) ∧
          (∀ f : StationaryPolicy M, IsDiscOptimal M β f ↔
              ∀ x, (M.c (x, f.1 x) : EReal) +
                  (β : EReal) * extIntegral (M.P (x, f.1 x)) (fun y => (discValue M β y : EReal)) =
                discBellman M β (fun y => (discValue M β y : EReal)) x) ∧
          (∃ f : StationaryPolicy M, IsDiscOptimal M β f) ∧
          (∀ g : S → ℝ, LowerSemicontinuous g → (∃ C, ∀ x, |g x| ≤ C) →
            ∀ x, Tendsto (fun k : ℕ => (discBellman M β)^[k] (fun y => (g y : EReal)) x) atTop
              (𝓝 (discValue M β x : EReal))) ∧
          (∀ x, 0 ≤ discValue M β x) ∧ LowerSemicontinuous (discValue M β) := by
          intro β hβ
          classical
          obtain ⟨hβ0, hβ1⟩ := hβ
          -- one-step operator in `ℝ≥0∞`
          obtain ⟨Tf, hTf⟩ : ∃ Tf : (S → ℝ≥0∞) → S × A → ℝ≥0∞, ∀ v p,
              Tf v p = ENNReal.ofReal (M.c p) + ENNReal.ofReal β * ∫⁻ y, v y ∂(M.P p) :=
            ⟨fun v p => ENNReal.ofReal (M.c p) + ENNReal.ofReal β * ∫⁻ y, v y ∂(M.P p), fun _ _ => rfl⟩
          obtain ⟨B, hB⟩ : ∃ B : (S → ℝ≥0∞) → S → ℝ≥0∞, ∀ v x, B v x = ⨅ a ∈ M.U x, Tf v (x, a) :=
            ⟨fun v x => ⨅ a ∈ M.U x, Tf v (x, a), fun _ _ => rfl⟩
          obtain ⟨V, hV0, hVs⟩ : ∃ V : ℕ → S → ℝ≥0∞, V 0 = 0 ∧ ∀ k, V (k + 1) = B (V k) :=
            ⟨fun k => B^[k] 0, rfl, fun k => Function.iterate_succ_apply' _ _ _⟩
          obtain ⟨W, hW⟩ : ∃ W : S → ℝ≥0∞, ∀ x, W x = ⨆ k, V k x := ⟨fun x => ⨆ k, V k x, fun _ => rfl⟩
          -- partial discounted costs
          obtain ⟨Jk, hJk⟩ : ∃ Jk : Policy M → ℕ → S → ℝ≥0∞, ∀ π k x, Jk π k x =
              ∫⁻ ω, ∑ t ∈ Finset.range k, ENNReal.ofReal (β ^ t * M.c (ω t)) ∂(pathMeasure M π x) :=
            ⟨fun π k x => ∫⁻ ω, ∑ t ∈ Finset.range k, ENNReal.ofReal (β ^ t * M.c (ω t))
              ∂(pathMeasure M π x), fun _ _ _ => rfl⟩
          ------------------------------------------------------------------
          -- analytic substrate
          have hL1 : ∀ w : S → ℝ≥0∞, LowerSemicontinuous w → LowerSemicontinuousOn (Tf w) (graphK M) := by
            intro w hw
            have hL : LowerSemicontinuousOn (fun p => ∫⁻ z, w z ∂(M.P p)) (graphK M) := by
              intro p0 hp0 y hy
              by_contra hcon
              rw [Filter.not_eventually] at hcon
              obtain ⟨xs, hxs, hFx⟩ := exists_seq_forall_of_frequently hcon
              let μs : ℕ → ProbabilityMeasure S := fun n => ⟨M.P (xs n), inferInstance⟩
              let μ0 : ProbabilityMeasure S := ⟨M.P p0, inferInstance⟩
              have hconv : Tendsto μs atTop (𝓝 μ0) := by
                rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
                intro f
                have hc := h22 f f.continuous ⟨‖f‖, fun z => by
                  simpa [Real.norm_eq_abs] using f.norm_coe_le_norm z⟩
                exact (hc p0 hp0).tendsto.comp hxs
              have hopen : ∀ G : Set S, IsOpen G → M.P p0 G ≤ atTop.liminf (fun n => M.P (xs n) G) :=
                fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv hG
              have hw_meas : Measurable w := hw.measurable
              have key : ∀ m : ℕ, ∫⁻ z, min (m : ℝ≥0∞) (w z) ∂(M.P p0) ≤
                  atTop.liminf (fun n => ∫⁻ z, min (m : ℝ≥0∞) (w z) ∂(M.P (xs n))) := by
                intro m
                have hmt : (m : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top m
                set f : S → ℝ := fun z => ENNReal.truncateToReal m (w z) with hfdef
                have hf_lsc : LowerSemicontinuous f :=
                  (ENNReal.continuous_truncateToReal hmt).comp_lowerSemicontinuous hw
                    (ENNReal.monotone_truncateToReal hmt)
                have hf_eq : ∀ z, min (m : ℝ≥0∞) (w z) = ENNReal.ofReal (f z) := by
                  intro z
                  rw [hfdef]
                  simp only [ENNReal.truncateToReal]
                  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top hmt (min_le_left _ _))]
                simp_rw [hf_eq]
                have hf_nn : 0 ≤ f := fun z => ENNReal.truncateToReal_nonneg
                have hf_meas : Measurable f := hf_lsc.measurable
                simp_rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall hf_nn)
                  hf_meas.aemeasurable]
                calc ∫⁻ t in Set.Ioi 0, M.P p0 {a | t < f a}
                    ≤ ∫⁻ t in Set.Ioi 0, atTop.liminf (fun n => M.P (xs n) {a | t < f a}) :=
                      lintegral_mono (fun t => hopen _ (lowerSemicontinuous_iff_isOpen_preimage.mp hf_lsc t))
                  _ ≤ _ := lintegral_liminf_le (fun n => Antitone.measurable (fun s t hst =>
                      measure_mono (fun ω hω => lt_of_le_of_lt hst hω)))
              have hsup : ∀ q, ∫⁻ z, w z ∂(M.P q) = ⨆ m : ℕ, ∫⁻ z, min (m : ℝ≥0∞) (w z) ∂(M.P q) := by
                intro q
                rw [← lintegral_iSup (fun m => measurable_const.min hw_meas)
                  (fun a b hab z => min_le_min_right _ (Nat.cast_le.mpr hab))]
                congr 1
                funext z
                change w z = ⨆ m : ℕ, (m : ℝ≥0∞) ⊓ w z
                rw [← iSup_inf_eq, ENNReal.iSup_natCast, top_inf_eq]
              change y < ∫⁻ z, w z ∂(M.P p0) at hy
              rw [hsup] at hy
              obtain ⟨m, hm⟩ := lt_iSup_iff.mp hy
              have h1 := lt_of_lt_of_le hm (key m)
              have h2 : atTop.liminf (fun n => ∫⁻ z, min (m : ℝ≥0∞) (w z) ∂(M.P (xs n))) ≤ y := by
                refine Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
                exact (lintegral_mono fun z => min_le_right _ _).trans (not_lt.mp (hFx n))
              exact lt_irrefl _ (h1.trans_le h2)
            have hc : LowerSemicontinuousOn (fun p => ENNReal.ofReal (M.c p)) (graphK M) :=
              ENNReal.continuous_ofReal.comp_lowerSemicontinuousOn h23.2.1
                (fun a b hab => ENNReal.ofReal_le_ofReal hab)
            have hβL : LowerSemicontinuousOn
                (fun p => ENNReal.ofReal β * ∫⁻ z, w z ∂(M.P p)) (graphK M) :=
              (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuousOn hL
                (fun a b hab => show ENNReal.ofReal β * a ≤ ENNReal.ofReal β * b by gcongr)
            have hsum := hc.add hβL
            have hfun : Tf w = fun p => ENNReal.ofReal (M.c p) + ENNReal.ofReal β * ∫⁻ z, w z ∂(M.P p) :=
              funext fun p => hTf w p
            rw [hfun]
            exact hsum
          have hBerge : ∀ h : S × A → ℝ≥0∞, LowerSemicontinuousOn h (graphK M) →
              LowerSemicontinuous (fun x => ⨅ a ∈ M.U x, h (x, a)) := by
            have husc : UpperSemicontinuousMulti M.U := h23.1
            clear hL1 hTf hB hV0 hVs hW hJk
            intro h hh x0 y hy
            obtain ⟨y', hyy', hy'⟩ := exists_between hy
            have key : ∀ a ∈ M.U x0, ∃ N ∈ 𝓝 x0, ∃ O : Set A, IsOpen O ∧ a ∈ O ∧
                ∀ x' ∈ N, ∀ b ∈ O, b ∈ M.U x' → y' < h (x', b) := by
              intro a ha
              have hmem : (x0, a) ∈ graphK M := ha
              have hlt : y' < h (x0, a) :=
                lt_of_lt_of_le hy' (iInf₂_le (f := fun a (_ : a ∈ M.U x0) => h (x0, a)) a ha)
              have hev := hh (x0, a) hmem y' hlt
              rw [eventually_nhdsWithin_iff] at hev
              obtain ⟨u, hu, hu'⟩ := mem_nhds_prod_iff.1 hev
              obtain ⟨v, hv, hsub⟩ := hu'
              obtain ⟨O, hOv, hOo, haO⟩ := mem_nhds_iff.1 hv
              refine ⟨u, hu, O, hOo, haO, fun x' hx' b hb hbU => ?_⟩
              exact hsub (Set.mk_mem_prod hx' (hOv hb)) hbU
            choose N hN O hOo haO hO using key
            obtain ⟨t, ht⟩ := (M.U_compact x0).elim_nhds_subcover' O
              (fun a ha => (hOo a ha).mem_nhds (haO a ha))
            have hG : IsOpen (⋃ a ∈ t, O (a : A) a.2) :=
              isOpen_biUnion (fun a _ => hOo _ _)
            have h1 := husc x0 _ hG ht
            have h2 : ∀ᶠ x' in 𝓝 x0, ∀ a ∈ t, x' ∈ N (a : A) a.2 :=
              (Filter.eventually_all_finset t).2 (fun a _ => hN _ _)
            filter_upwards [h1, h2] with x' hx'1 hx'2
            refine lt_of_lt_of_le hyy' (le_iInf₂ fun b hb => ?_)
            obtain ⟨a, hat, hba⟩ := Set.mem_iUnion₂.1 (hx'1 hb)
            exact (hO _ _ x' (hx'2 a hat) b hba hb).le
          have hsel : ∀ h : S × A → ℝ≥0∞, LowerSemicontinuousOn h (graphK M) →
              ∃ f : StationaryPolicy M, ∀ x, h (x, f.1 x) = ⨅ a ∈ M.U x, h (x, a) := by
            intro h hh
            -- a countable separating family of continuous real functions on `A`
            obtain ⟨φ, hφc, hφsep⟩ : ∃ φ : ℕ → A → ℝ, (∀ n, Continuous (φ n)) ∧
                ∀ a b, (∀ n, φ n a = φ n b) → a = b := by
              by_cases hA : Nonempty A
              · let _ : MetricSpace A := TopologicalSpace.metrizableSpaceMetric A
                refine ⟨fun n a => dist a (denseSeq A n), fun n => continuous_id.dist continuous_const,
                  fun a b hab => ?_⟩
                have he : (fun y => dist a y) = fun y => dist b y :=
                  Continuous.ext_on (denseRange_denseSeq A) (continuous_const.dist continuous_id)
                    (continuous_const.dist continuous_id)
                    (by rintro _ ⟨n, rfl⟩; simpa [dist_comm] using hab n)
                have := congrFun he a
                simp only [dist_self] at this
                exact (dist_eq_zero.1 this.symm).symm
              · exact ⟨fun _ _ => 0, fun _ => continuous_const, fun a _ _ => (hA ⟨a⟩).elim⟩
            -- sections of `h` are lower semicontinuous on subsets of `U x`
            have hsec : ∀ x (s : Set A), s ⊆ M.U x → LowerSemicontinuousOn (fun a => h (x, a)) s := by
              intro x s hs a ha y hy
              have h1 := hh (x, a) (hs ha) y hy
              have ht : Tendsto (fun a' : A => (x, a')) (𝓝[s] a) (𝓝[graphK M] (x, a)) := by
                rw [tendsto_nhdsWithin_iff]
                refine ⟨((continuous_const.prodMk continuous_id).tendsto a).mono_left nhdsWithin_le_nhds,
                  ?_⟩
                filter_upwards [self_mem_nhdsWithin] with a' ha' using hs ha'
              exact ht.eventually h1
            -- the "restrict to `C`" modification preserves lower semicontinuity on the graph
            have hres : ∀ (g : S × A → ℝ≥0∞) (C : Set A), IsClosed C → LowerSemicontinuousOn g (graphK M) →
                LowerSemicontinuousOn (fun p => if p.2 ∈ C then g p else ⊤) (graphK M) := by
              intro g C hC hg p hp y hy
              by_cases hpC : p.2 ∈ C
              · simp only [hpC, if_true] at hy
                filter_upwards [hg p hp y hy] with q hq
                split_ifs
                · exact hq
                · exact lt_of_lt_of_le hq le_top
              · simp only [hpC, if_false] at hy
                have hO : {q : S × A | q.2 ∉ C} ∈ 𝓝[graphK M] p :=
                  mem_nhdsWithin_of_mem_nhds ((hC.isOpen_compl.preimage continuous_snd).mem_nhds hpC)
                filter_upwards [hO] with q hq
                have hq' : q.2 ∉ C := hq
                simp only [hq', if_false]
                exact hy
            -- the argmin step
            have hstep : ∀ (K : S → Set A) (ψ : A → ℝ), Continuous ψ →
                (∀ x, IsCompact (K x)) → (∀ x, (K x).Nonempty) →
                (∀ C : Set A, IsClosed C → MeasurableSet {x | (K x ∩ C).Nonempty}) →
                (∀ x, IsCompact {a ∈ K x | ∀ b ∈ K x, ψ a ≤ ψ b}) ∧
                (∀ x, ({a ∈ K x | ∀ b ∈ K x, ψ a ≤ ψ b}).Nonempty) ∧
                (∀ C : Set A, IsClosed C →
                  MeasurableSet {x | ({a ∈ K x | ∀ b ∈ K x, ψ a ≤ ψ b} ∩ C).Nonempty}) := by
              intro K ψ hψ hKc hKn hKm
              have hmin : ∀ x, ∃ a ∈ K x, IsMinOn ψ (K x) a := fun x =>
                (hKc x).exists_isMinOn (hKn x) hψ.continuousOn
              choose μ hμK hμmin using hmin
              have hiff0 : ∀ x a, (a ∈ K x ∧ ∀ b ∈ K x, ψ a ≤ ψ b) ↔ (a ∈ K x ∧ ψ a ≤ ψ (μ x)) :=
                fun x a => ⟨fun h => ⟨h.1, h.2 _ (hμK x)⟩,
                  fun h => ⟨h.1, fun b hb => h.2.trans (isMinOn_iff.1 (hμmin x) b hb)⟩⟩
              have hset : ∀ x, {a ∈ K x | ∀ b ∈ K x, ψ a ≤ ψ b} = K x ∩ ψ ⁻¹' Set.Iic (ψ (μ x)) := by
                intro x; ext a; exact hiff0 x a
              have hmle : ∀ x (q : ℝ), ψ (μ x) ≤ q ↔ (K x ∩ ψ ⁻¹' Set.Iic q).Nonempty := by
                intro x q
                constructor
                · intro hq; exact ⟨μ x, hμK x, hq⟩
                · rintro ⟨a, ha, haq⟩; exact (isMinOn_iff.1 (hμmin x) a ha).trans haq
              have hmeas : Measurable fun x => ψ (μ x) := by
                apply measurable_of_Iic
                intro q
                have : (fun x => ψ (μ x)) ⁻¹' Set.Iic q = {x | (K x ∩ ψ ⁻¹' Set.Iic q).Nonempty} := by
                  ext x; exact hmle x q
                rw [this]; exact hKm _ (isClosed_Iic.preimage hψ)
              refine ⟨fun x => ?_, fun x => ⟨μ x, hμK x, isMinOn_iff.1 (hμmin x)⟩, fun C hC => ?_⟩
              · rw [hset x]; exact (hKc x).inter_right (isClosed_Iic.preimage hψ)
              have hkey : ∀ x, ({a ∈ K x | ∀ b ∈ K x, ψ a ≤ ψ b} ∩ C).Nonempty ↔
                  ∀ q : ℚ, ψ (μ x) < q → (K x ∩ (C ∩ ψ ⁻¹' Set.Iic (q : ℝ))).Nonempty := by
                intro x
                rw [hset x]
                constructor
                · rintro ⟨a, ⟨haK, ham⟩, haC⟩ q hq
                  exact ⟨a, haK, haC, le_trans ham hq.le⟩
                · intro H
                  obtain ⟨q0, hq0⟩ := exists_rat_gt (ψ (μ x))
                  have hne : (K x ∩ C).Nonempty := by
                    obtain ⟨a, haK, haC, _⟩ := H q0 hq0
                    exact ⟨a, haK, haC⟩
                  obtain ⟨b, ⟨hbK, hbC⟩, hbmin⟩ :=
                    ((hKc x).inter_right hC).exists_isMinOn hne hψ.continuousOn
                  by_cases hb : ψ b ≤ ψ (μ x)
                  · exact ⟨b, ⟨hbK, hb⟩, hbC⟩
                  · rw [not_le] at hb
                    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hb
                    obtain ⟨c, hcK, hcC, hcq⟩ := H q hq1
                    have := isMinOn_iff.1 hbmin c ⟨hcK, hcC⟩
                    have hcq' : ψ c ≤ q := hcq
                    exact absurd (lt_of_le_of_lt (this.trans hcq') hq2) (lt_irrefl _)
              have : {x | ({a ∈ K x | ∀ b ∈ K x, ψ a ≤ ψ b} ∩ C).Nonempty} =
                  ⋂ q : ℚ, ({x | ψ (μ x) < q}ᶜ ∪ {x | (K x ∩ (C ∩ ψ ⁻¹' Set.Iic (q : ℝ))).Nonempty}) := by
                ext x
                simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
                rw [hkey x]
                exact forall_congr' fun q => imp_iff_not_or
              rw [this]
              exact MeasurableSet.iInter fun q =>
                ((measurableSet_lt hmeas measurable_const).compl).union
                  (hKm _ (hC.inter (isClosed_Iic.preimage hψ)))
            -- the base level: argmin of `h (x, ·)` on `U x`
            have hmin0 : ∀ x, ∃ a ∈ M.U x, IsMinOn (fun a => h (x, a)) (M.U x) a := fun x =>
              (hsec x _ subset_rfl).exists_isMinOn (M.U_nonempty x) (M.U_compact x)
            choose ν hνU hνmin using hmin0
            have hset0 : ∀ x, {a ∈ M.U x | ∀ b ∈ M.U x, h (x, a) ≤ h (x, b)} =
                M.U x ∩ (fun a => h (x, a)) ⁻¹' Set.Iic (h (x, ν x)) := by
              intro x; ext a
              exact ⟨fun H => ⟨H.1, H.2 _ (hνU x)⟩,
                fun H => ⟨H.1, fun b hb => le_trans H.2 (isMinOn_iff.1 (hνmin x) b hb)⟩⟩
            have hbase : (∀ x, IsCompact {a ∈ M.U x | ∀ b ∈ M.U x, h (x, a) ≤ h (x, b)}) ∧
                (∀ x, ({a ∈ M.U x | ∀ b ∈ M.U x, h (x, a) ≤ h (x, b)}).Nonempty) ∧
                (∀ C : Set A, IsClosed C → MeasurableSet
                  {x | ({a ∈ M.U x | ∀ b ∈ M.U x, h (x, a) ≤ h (x, b)} ∩ C).Nonempty}) := by
              refine ⟨fun x => ?_, fun x => ⟨ν x, hνU x, isMinOn_iff.1 (hνmin x)⟩, fun C hC => ?_⟩
              · rw [hset0 x]
                exact (hsec x _ subset_rfl).isCompact_inter_preimage_Iic (M.U_compact x) _
              have hm1 := (hBerge _ (hres h C hC hh)).measurable
              have hm0 := (hBerge _ (hres (fun _ => 0) C hC
                (continuous_const.lowerSemicontinuous.lowerSemicontinuousOn _))).measurable
              have hm := (hBerge h hh).measurable
              have e : {x | ({a ∈ M.U x | ∀ b ∈ M.U x, h (x, a) ≤ h (x, b)} ∩ C).Nonempty} =
                  {x | (⨅ a ∈ M.U x, (fun p : S × A => if p.2 ∈ C then (0 : ℝ≥0∞) else ⊤) (x, a)) ≤ 0} ∩
                  {x | (⨅ a ∈ M.U x, (fun p : S × A => if p.2 ∈ C then h p else ⊤) (x, a)) ≤
                    ⨅ a ∈ M.U x, h (x, a)} := by
                ext x
                simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
                constructor
                · rintro ⟨a, ⟨haU, hamin⟩, haC⟩
                  refine ⟨?_, ?_⟩
                  · refine le_trans (iInf₂_le a haU) ?_
                    simp [haC]
                  · refine le_trans (iInf₂_le a haU) ?_
                    simp only [haC, if_true]
                    exact le_iInf₂ fun b hb => hamin b hb
                · rintro ⟨H0, H1⟩
                  have hne : (M.U x ∩ C).Nonempty := by
                    by_contra hne
                    rw [Set.not_nonempty_iff_eq_empty] at hne
                    have : (⨅ a ∈ M.U x, (fun p : S × A => if p.2 ∈ C then (0 : ℝ≥0∞) else ⊤) (x, a)) = ⊤ := by
                      simp only [iInf_eq_top]
                      intro a haU
                      have : a ∉ C := fun haC => (Set.eq_empty_iff_forall_notMem.1 hne a ⟨haU, haC⟩)
                      simp [this]
                    rw [this] at H0
                    exact absurd H0 (by simp)
                  obtain ⟨b, ⟨hbU, hbC⟩, hbmin⟩ :=
                    (hsec x _ Set.inter_subset_left).exists_isMinOn hne
                      ((M.U_compact x).inter_right hC)
                  refine ⟨b, ⟨hbU, fun c hc => ?_⟩, hbC⟩
                  refine le_trans ?_ (le_trans H1 (iInf₂_le c hc))
                  refine le_iInf₂ fun a haU => ?_
                  by_cases haC : a ∈ C
                  · simp only [haC, if_true]
                    exact isMinOn_iff.1 hbmin a ⟨haU, haC⟩
                  · simp [haC]
              rw [e]
              exact (measurableSet_le hm0 measurable_const).inter (measurableSet_le hm1 hm)
            -- the lexicographic argmin sequence
            obtain ⟨K, hK0, hKs⟩ : ∃ K : ℕ → S → Set A,
                K 0 = (fun x => {a ∈ M.U x | ∀ b ∈ M.U x, h (x, a) ≤ h (x, b)}) ∧
                ∀ n, K (n + 1) = fun x => {a ∈ K n x | ∀ b ∈ K n x, φ n a ≤ φ n b} :=
              ⟨fun n => Nat.rec (motive := fun _ => S → Set A)
                (fun x => {a ∈ M.U x | ∀ b ∈ M.U x, h (x, a) ≤ h (x, b)})
                (fun n Kn x => {a ∈ Kn x | ∀ b ∈ Kn x, φ n a ≤ φ n b}) n, rfl, fun n => rfl⟩
            have hKall : ∀ n, (∀ x, IsCompact (K n x)) ∧ (∀ x, (K n x).Nonempty) ∧
                (∀ C : Set A, IsClosed C → MeasurableSet {x | (K n x ∩ C).Nonempty}) := by
              intro n
              induction n with
              | zero => rw [hK0]; exact hbase
              | succ n ih => rw [hKs n]; exact hstep (K n) (φ n) (hφc n) ih.1 ih.2.1 ih.2.2
            have hsub : ∀ n x, K (n + 1) x ⊆ K n x := by
              intro n x a ha; rw [hKs n] at ha; exact ha.1
            have hsubU : ∀ x, K 0 x ⊆ M.U x := by intro x a ha; rw [hK0] at ha; exact ha.1
            have hinter : ∀ x, (⋂ n, K n x).Nonempty := fun x =>
              IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => K n x)
                (fun n => hsub n x) (fun n => (hKall n).2.1 x) ((hKall 0).1 x)
                (fun n => ((hKall n).1 x).isClosed)
            choose f hf using hinter
            have huniq : ∀ x a b, a ∈ ⋂ n, K n x → b ∈ ⋂ n, K n x → a = b := by
              intro x a b ha hb
              rw [Set.mem_iInter] at ha hb
              apply hφsep
              intro n
              have ha' := ha (n + 1)
              have hb' := hb (n + 1)
              rw [hKs n] at ha' hb'
              exact le_antisymm (ha'.2 b hb'.1) (hb'.2 a ha'.1)
            have hfU : ∀ x, f x ∈ M.U x := fun x => hsubU x (Set.mem_iInter.1 (hf x) 0)
            refine ⟨⟨f, ?_, hfU⟩, fun x => ?_⟩
            · apply measurable_of_isClosed
              intro C hC
              have e : f ⁻¹' C = ⋂ n, {x | (K n x ∩ C).Nonempty} := by
                ext x
                simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_setOf_eq]
                constructor
                · intro hx n; exact ⟨f x, Set.mem_iInter.1 (hf x) n, hx⟩
                · intro H
                  obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
                    (fun n => K n x ∩ C) (fun n => Set.inter_subset_inter_left _ (hsub n x)) H
                    (((hKall 0).1 x).inter_right hC) (fun n => ((hKall n).1 x).isClosed.inter hC)
                  rw [Set.mem_iInter] at hb
                  have : b = f x := huniq x b (f x) (Set.mem_iInter.2 fun n => (hb n).1) (hf x)
                  rw [← this]; exact (hb 0).2
              rw [e]; exact MeasurableSet.iInter fun n => (hKall n).2.2 C hC
            · have h0 := Set.mem_iInter.1 (hf x) 0
              rw [hK0] at h0
              exact le_antisymm (le_iInf₂ fun b hb => h0.2 b hb) (iInf₂_le _ h0.1)
          -- probabilistic substrate
          have hdisc : ∀ π x, discCost M π β x = ⨆ k, Jk π k x := by
            intro π x
            simp only [hJk]
            unfold discCost
            simp_rw [ENNReal.tsum_eq_iSup_nat]
            refine lintegral_iSup (fun k => ?_) (fun n m hnm ω => ?_)
            · exact Finset.measurable_sum _ (fun t _ => ENNReal.measurable_ofReal.comp
                (measurable_const.mul (M.c_meas.comp (measurable_pi_apply t))))
            · exact Finset.sum_le_sum_of_subset (Finset.range_mono hnm)
          have hLB : ∀ (π : Policy M) (v : ℕ → S → ℝ≥0∞), v 0 = 0 → (∀ m, Measurable (v m)) →
              (∀ t hist, ∀ᵐ a ∂(π.rule t hist), ∀ m, v (m + 1) hist.2 ≤ Tf (v m) (hist.2, a)) →
              ∀ k x, v k x ≤ Jk π k x := by
            intro π v hv0 hv hpol k x
            have hTfm : ∀ m, Measurable (Tf (v m)) := by
              intro m
              have e : Tf (v m) = fun p => ENNReal.ofReal (M.c p) + ENNReal.ofReal β * ∫⁻ y, v m y ∂(M.P p) :=
                funext (hTf _)
              rw [e]
              exact (ENNReal.measurable_ofReal.comp M.c_meas).add
                (measurable_const.mul ((hv m).lintegral_kernel))
            have hv1 : ∀ m, Measurable fun p : S × A => v m p.1 := fun m => (hv m).comp measurable_fst
            have hinit : IsProbabilityMeasure (initMeasure π x) := by
              unfold initMeasure; exact Measure.isProbabilityMeasure_map measurable_prodMk_left.aemeasurable
            have hK1 : ∀ t, IsMarkovKernel (M.P.comap (lastPair (S := S) (A := A) t) (measurable_pi_apply _)) :=
              fun t => Kernel.IsMarkovKernel.comap _ _
            have hK2 : ∀ t, IsMarkovKernel ((π.rule (t + 1)).comap
                (fun p : (Π _ : Finset.Iic t, S × A) × S => (histFin t p.1, p.2))
                (((measurable_histFin t).comp measurable_fst).prodMk measurable_snd)) :=
              fun t => Kernel.IsMarkovKernel.comap _ _
            -- law of the first pair
            have h0 : ∀ g : S × A → ℝ≥0∞, Measurable g →
                ∫⁻ ω, g (ω 0) ∂(pathMeasure M π x) = ∫⁻ p, g p ∂(initMeasure π x) := by
              intro g hg
              have hg0 : Measurable fun ω : ℕ → S × A => g (ω 0) := hg.comp (measurable_pi_apply 0)
              have hin : ∀ y : (Π _ : Finset.Iic 0, S × A), ∫⁻ ω : ℕ → S × A, g (ω 0)
                  ∂(Kernel.traj (X := fun _ => S × A) (stepKernel M π) 0 y) = g (y ⟨0, by simp⟩) := by
                intro y
                have h1 := Kernel.traj_map_frestrictLe_of_le (X := fun _ => S × A)
                  (κ := stepKernel M π) (le_refl 0)
                have hm : Measurable fun z : (Π i : Finset.Iic 0, S × A) => g (z ⟨0, by simp⟩) :=
                  hg.comp (measurable_pi_apply _)
                have h2 : ∫⁻ ω : ℕ → S × A, g (ω 0) ∂(Kernel.traj (X := fun _ => S × A)
                      (stepKernel M π) 0 y) =
                    ∫⁻ z : (Π _ : Finset.Iic 0, S × A), g (z ⟨0, by simp⟩) ∂((Kernel.traj
                      (X := fun _ => S × A) (stepKernel M π) 0 y).map (Preorder.frestrictLe 0)) :=
                  by rw [lintegral_map hm (Preorder.measurable_frestrictLe 0)]; rfl
                rw [h2]
                rw [← Kernel.map_apply _ (Preorder.measurable_frestrictLe 0), h1,
                  Kernel.deterministic_apply, lintegral_dirac' _ hm]
                rfl
              unfold pathMeasure Kernel.trajMeasure
              rw [Measure.lintegral_bind (Kernel.aemeasurable _) hg0.aemeasurable]
              simp_rw [hin]
              rw [lintegral_map (f := fun a : (Π _ : Finset.Iic 0, S × A) => g (a ⟨0, by simp⟩))
                (hg.comp (measurable_pi_apply _)) (MeasurableEquiv.measurable _)]
              rfl
            -- one-step law
            have hstep : ∀ t (g : S × A → ℝ≥0∞), Measurable g →
                ∫⁻ ω, g (ω (t + 1)) ∂(pathMeasure M π x) =
                  ∫⁻ ω, ∫⁻ z, g z ∂(stepKernel M π t (Preorder.frestrictLe t ω)) ∂(pathMeasure M π x) := by
              intro t g hg
              have hmap : ∫⁻ ω, g (ω (t+1)) ∂(pathMeasure M π x) =
                  ∫⁻ p, g p.2 ∂((pathMeasure M π x).map
                    (fun ω => (Preorder.frestrictLe t ω, ω (t + 1)))) :=
                (lintegral_map (hg.comp measurable_snd)
                  ((Preorder.measurable_frestrictLe t).prodMk (measurable_pi_apply _))).symm
              rw [hmap, pathMeasure,
                ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
                Measure.lintegral_compProd (f := fun p => g p.2) (hg.comp measurable_snd)]
              rw [lintegral_map (Measurable.lintegral_kernel (κ := stepKernel M π t) hg)
                (Preorder.measurable_frestrictLe t)]
            -- pointwise policy inequality
            have hpt : ∀ t h m, ∫⁻ z, v (m + 1) z.1 ∂(stepKernel M π t h) ≤
                ∫⁻ z, Tf (v m) z ∂(stepKernel M π t h) := by
              intro t h m
              rw [stepKernel, Kernel.lintegral_compProd (f := fun z : S × A => v (m + 1) z.1) _ _ _
                (hv1 _),
                Kernel.lintegral_compProd _ _ _ (hTfm m)]
              refine lintegral_mono fun y => ?_
              simp only [Kernel.comap_apply]
              exact lintegral_mono_ae ((hpol (t + 1) (histFin t h, y)).mono fun a ha => ha m)
            have hmarg : ∀ t h m, ∫⁻ z, v m z.1 ∂(stepKernel M π t h) =
                ∫⁻ y, v m y ∂(M.P (lastPair t h)) := by
              intro t h m
              rw [stepKernel, Kernel.lintegral_compProd (f := fun z : S × A => v m z.1) _ _ _
                (hv1 m)]
              simp only [Kernel.comap_apply, lintegral_const, measure_univ, mul_one]
              rfl
            have hA : ∀ j m, ∫⁻ ω, v (m + 1) (ω j).1 ∂(pathMeasure M π x) ≤
                ∫⁻ ω, Tf (v m) (ω j) ∂(pathMeasure M π x) := by
              intro j m
              cases j with
              | zero =>
                rw [h0 _ (hv1 _), h0 _ (hTfm m), initMeasure,
                  lintegral_map (hv1 _) measurable_prodMk_left,
                  lintegral_map (hTfm m) measurable_prodMk_left]
                exact lintegral_mono_ae ((hpol 0 (fun j => j.elim0, x)).mono fun a ha => ha m)
              | succ t =>
                rw [hstep t _ (hv1 _), hstep t _ (hTfm m)]
                exact lintegral_mono fun ω => hpt t _ m
            have hcm : ∀ j, Measurable fun ω : ℕ → S × A => ENNReal.ofReal (M.c (ω j)) :=
              fun j => (ENNReal.measurable_ofReal.comp M.c_meas).comp (measurable_pi_apply j)
            have hB' : ∀ j m, ∫⁻ ω, Tf (v m) (ω j) ∂(pathMeasure M π x) =
                ∫⁻ ω, ENNReal.ofReal (M.c (ω j)) ∂(pathMeasure M π x) +
                  ENNReal.ofReal β * ∫⁻ ω, v m (ω (j + 1)).1 ∂(pathMeasure M π x) := by
              intro j m
              have hPm : Measurable fun ω : ℕ → S × A => ∫⁻ y, v m y ∂(M.P (ω j)) :=
                ((hv m).lintegral_kernel).comp (measurable_pi_apply j)
              simp_rw [hTf]
              rw [lintegral_add_left (hcm j), lintegral_const_mul _ hPm,
                hstep j _ (hv1 m)]
              simp_rw [hmarg]
              rfl
            have hgm : ∀ t, Measurable fun ω : ℕ → S × A => ENNReal.ofReal (β ^ t * M.c (ω t)) :=
              fun t => ENNReal.measurable_ofReal.comp
                (measurable_const.mul (M.c_meas.comp (measurable_pi_apply t)))
            have hS : ∀ j, ∫⁻ ω, ∑ t ∈ Finset.range (j + 1), ENNReal.ofReal (β ^ t * M.c (ω t))
                  ∂(pathMeasure M π x) =
                ∫⁻ ω, ∑ t ∈ Finset.range j, ENNReal.ofReal (β ^ t * M.c (ω t)) ∂(pathMeasure M π x) +
                  ENNReal.ofReal (β ^ j) * ∫⁻ ω, ENNReal.ofReal (M.c (ω j)) ∂(pathMeasure M π x) := by
              intro j
              simp_rw [Finset.sum_range_succ]
              rw [lintegral_add_left (Finset.measurable_sum _ fun t _ => hgm t)]
              congr 1
              simp_rw [ENNReal.ofReal_mul (pow_nonneg hβ0.le j)]
              exact lintegral_const_mul _ (hcm j)
            have claim : ∀ j, j ≤ k → v k x ≤
                ∫⁻ ω, ∑ t ∈ Finset.range j, ENNReal.ofReal (β ^ t * M.c (ω t)) ∂(pathMeasure M π x) +
                  ENNReal.ofReal (β ^ j) * ∫⁻ ω, v (k - j) (ω j).1 ∂(pathMeasure M π x) := by
              intro j
              induction j with
              | zero =>
                intro _
                rw [h0 _ (hv1 _), initMeasure,
                  lintegral_map (hv1 _) measurable_prodMk_left]
                simp
              | succ j ih =>
                intro hj
                obtain ⟨m, hm⟩ : ∃ m, k - j = m + 1 := ⟨k - j - 1, by omega⟩
                have hm' : k - (j + 1) = m := by omega
                have h1 := ih (by omega)
                rw [hm] at h1
                rw [hm', hS j]
                calc v k x ≤ _ := h1
                  _ ≤ ∫⁻ ω, ∑ t ∈ Finset.range j, ENNReal.ofReal (β ^ t * M.c (ω t)) ∂(pathMeasure M π x) +
                      ENNReal.ofReal (β ^ j) * (∫⁻ ω, ENNReal.ofReal (M.c (ω j)) ∂(pathMeasure M π x) +
                        ENNReal.ofReal β * ∫⁻ ω, v m (ω (j + 1)).1 ∂(pathMeasure M π x)) := by
                    rw [← hB' j m]
                    exact add_le_add le_rfl (mul_le_mul' le_rfl (hA j m))
                  _ = _ := by
                    rw [pow_succ, ENNReal.ofReal_mul (pow_nonneg hβ0.le j)]
                    ring
            have hk := claim k le_rfl
            rw [Nat.sub_self, hv0] at hk
            simpa [hJk] using hk
          have hUB : ∀ (f : StationaryPolicy M) (v : S → ℝ≥0∞), Measurable v →
              (∀ x, Tf v (x, f.1 x) ≤ v x) → ∀ k x, Jk f.toPolicy k x ≤ v x := by
            intro f v hv hfv k x
            have hf : Measurable f.1 := f.2.1
            have hinit : IsProbabilityMeasure (initMeasure f.toPolicy x) := by
              unfold initMeasure
              exact Measure.isProbabilityMeasure_map (by fun_prop)
            have hP : IsProbabilityMeasure (pathMeasure M f.toPolicy x) := by
              unfold pathMeasure; infer_instance
            have hA0 : ∀ φ : S × A → ℝ≥0∞, Measurable φ →
                ∫⁻ ω, φ (ω 0) ∂(pathMeasure M f.toPolicy x) = φ (x, f.1 x) := by
              intro φ hφ
              have h1 : (pathMeasure M f.toPolicy x).map (Preorder.frestrictLe (π := fun _ : ℕ => S × A) 0) =
                  (initMeasure f.toPolicy x).map
                    (MeasurableEquiv.piUnique (fun _ : Finset.Iic (0:ℕ) => S × A)).symm := by
                unfold pathMeasure Kernel.trajMeasure
                rw [Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe, Kernel.partialTraj_self,
                  Measure.id_comp]
              have hφ0 : Measurable (fun h : (Finset.Iic (0:ℕ)) → S × A => φ (h ⟨0, Finset.mem_Iic.2 le_rfl⟩)) :=
                hφ.comp (measurable_pi_apply _)
              have h2 : ∫⁻ ω, φ (ω 0) ∂(pathMeasure M f.toPolicy x) =
                  ∫⁻ h, φ (h ⟨0, Finset.mem_Iic.2 le_rfl⟩)
                    ∂((pathMeasure M f.toPolicy x).map (Preorder.frestrictLe (π := fun _ : ℕ => S × A) 0)) := by
                rw [lintegral_map hφ0 (by fun_prop)]; rfl
              have h3 : ∀ a : S × A, (MeasurableEquiv.piUnique (fun _ : Finset.Iic (0:ℕ) => S × A)).symm a
                  ⟨0, Finset.mem_Iic.2 le_rfl⟩ = a := fun a =>
                (MeasurableEquiv.piUnique (fun _ : Finset.Iic (0:ℕ) => S × A)).apply_symm_apply a
              rw [h2, h1, lintegral_map hφ0 (by fun_prop)]
              simp only [h3]
              unfold initMeasure
              rw [lintegral_map hφ (by fun_prop)]
              change ∫⁻ a, _ ∂(Measure.dirac (f.1 x)) = _
              exact lintegral_dirac' _ (hφ.comp measurable_prodMk_left)
            have hA1 : ∀ (t : ℕ) (φ : S × A → ℝ≥0∞), Measurable φ →
                ∫⁻ ω, φ (ω (t+1)) ∂(pathMeasure M f.toPolicy x) =
                  ∫⁻ ω, ∫⁻ y, φ (y, f.1 y) ∂(M.P (ω t)) ∂(pathMeasure M f.toPolicy x) := by
              intro t φ hφ
              have h1 : ((pathMeasure M f.toPolicy x).map (Preorder.frestrictLe (π := fun _ : ℕ => S × A) t)
                  ⊗ₘ (stepKernel M f.toPolicy t)) =
                  (pathMeasure M f.toPolicy x).map
                    (fun ω => (Preorder.frestrictLe (π := fun _ : ℕ => S × A) t ω, ω (t+1))) :=
                Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
              have hφ2 : Measurable (fun q : (Finset.Iic t → S × A) × S × A => φ q.2) :=
                hφ.comp measurable_snd
              have h2 : ∫⁻ ω, φ (ω (t+1)) ∂(pathMeasure M f.toPolicy x) = ∫⁻ q, φ q.2
                  ∂((pathMeasure M f.toPolicy x).map
                    (fun ω => (Preorder.frestrictLe (π := fun _ : ℕ => S × A) t ω, ω (t+1)))) := by
                rw [lintegral_map hφ2 (by fun_prop)]
              rw [h2, ← h1, Measure.lintegral_compProd hφ2, lintegral_map _ (by fun_prop)]
              · refine lintegral_congr (fun ω => ?_)
                have k1 : IsMarkovKernel (M.P.comap (lastPair (S := S) (A := A) t) (measurable_pi_apply _)) :=
                  Kernel.IsMarkovKernel.comap _ _
                have k2 : IsMarkovKernel ((f.toPolicy.rule (t + 1)).comap
                    (fun p : (Π _ : Finset.Iic t, S × A) × S => (histFin t p.1, p.2))
                    (((measurable_histFin t).comp measurable_fst).prodMk measurable_snd)) :=
                  Kernel.IsMarkovKernel.comap _ _
                unfold stepKernel
                rw [Kernel.lintegral_compProd _ _ _ hφ]
                refine lintegral_congr (fun y => ?_)
                change ∫⁻ a, φ (y, a) ∂(Measure.dirac (f.1 y)) = _
                exact lintegral_dirac' _ (hφ.comp measurable_prodMk_left)
              · exact hφ2.lintegral_kernel_prod_right'
            have hC : ∀ (t : ℕ) (φ : S × A → ℝ≥0∞), Measurable φ →
                ∫⁻ ω, φ (ω t) ∂(pathMeasure M f.toPolicy x) =
                  ∫⁻ ω, φ ((ω t).1, f.1 (ω t).1) ∂(pathMeasure M f.toPolicy x) := by
              intro t φ hφ
              have hφ' : Measurable (fun p : S × A => φ (p.1, f.1 p.1)) :=
                hφ.comp (measurable_fst.prodMk (hf.comp measurable_fst))
              cases t with
              | zero => rw [hA0 φ hφ, hA0 _ hφ']
              | succ t => rw [hA1 t φ hφ, hA1 t _ hφ']
            have hcm : ∀ t, Measurable (fun ω : ℕ → S × A => ENNReal.ofReal (M.c (ω t))) := fun t =>
              ENNReal.measurable_ofReal.comp (M.c_meas.comp (measurable_pi_apply t))
            have hSm : ∀ j, Measurable (fun ω : ℕ → S × A =>
                ∑ t ∈ Finset.range j, ENNReal.ofReal (β ^ t * M.c (ω t))) := fun j =>
              Finset.measurable_sum _ (fun t _ => ENNReal.measurable_ofReal.comp
                (measurable_const.mul (M.c_meas.comp (measurable_pi_apply t))))
            have hvm : ∀ t, Measurable (fun ω : ℕ → S × A => v (ω t).1) := fun t =>
              hv.comp (measurable_fst.comp (measurable_pi_apply t))
            have hTfm : Measurable (Tf v) := by
              have : Tf v = fun p => ENNReal.ofReal (M.c p) + ENNReal.ofReal β * ∫⁻ y, v y ∂(M.P p) :=
                funext (hTf v)
              rw [this]
              exact (ENNReal.measurable_ofReal.comp M.c_meas).add (measurable_const.mul hv.lintegral_kernel)
            have hG : ∀ j, ∫⁻ ω, (∑ t ∈ Finset.range j, ENNReal.ofReal (β ^ t * M.c (ω t))) +
                ENNReal.ofReal (β ^ j) * v (ω j).1 ∂(pathMeasure M f.toPolicy x) ≤ v x := by
              intro j
              induction j with
              | zero =>
                simp only [Finset.range_zero, Finset.sum_empty, pow_zero, ENNReal.ofReal_one, one_mul,
                  zero_add]
                rw [hA0 (fun p => v p.1) (hv.comp measurable_fst)]
              | succ j ih =>
                refine le_trans ?_ ih
                have hpt : ∀ ω : ℕ → S × A, (∑ t ∈ Finset.range (j+1), ENNReal.ofReal (β ^ t * M.c (ω t))) +
                    ENNReal.ofReal (β ^ (j+1)) * v (ω (j+1)).1 =
                    (∑ t ∈ Finset.range j, ENNReal.ofReal (β ^ t * M.c (ω t))) +
                    ENNReal.ofReal (β ^ j) * (ENNReal.ofReal (M.c (ω j)) +
                      ENNReal.ofReal β * v (ω (j+1)).1) := by
                  intro ω
                  rw [Finset.sum_range_succ, ENNReal.ofReal_mul (pow_nonneg hβ0.le j), pow_succ,
                    ENNReal.ofReal_mul (pow_nonneg hβ0.le j)]
                  ring
                have hm2 : Measurable (fun ω : ℕ → S × A => ENNReal.ofReal (M.c (ω j)) +
                    ENNReal.ofReal β * v (ω (j+1)).1) := (hcm j).add (measurable_const.mul (hvm (j+1)))
                rw [lintegral_congr hpt, lintegral_add_left (hSm j), lintegral_const_mul _ hm2,
                  lintegral_add_left (hcm j),
                  lintegral_const_mul _ (hvm (j+1)), hA1 j (fun p => v p.1) (hv.comp measurable_fst),
                  lintegral_add_left (hSm j), lintegral_const_mul _ (hvm j)]
                gcongr
                have hT : ∫⁻ ω, Tf v (ω j) ∂(pathMeasure M f.toPolicy x) =
                    ∫⁻ ω, ENNReal.ofReal (M.c (ω j)) ∂(pathMeasure M f.toPolicy x) +
                      ENNReal.ofReal β * ∫⁻ ω, ∫⁻ y, v y ∂(M.P (ω j)) ∂(pathMeasure M f.toPolicy x) := by
                  simp only [hTf]
                  have hm3 : Measurable (fun ω : ℕ → S × A => ∫⁻ y, v y ∂(M.P (ω j))) :=
                    hv.lintegral_kernel.comp (measurable_pi_apply j)
                  rw [lintegral_add_left (hcm j), lintegral_const_mul _ hm3]
                rw [← hT, hC j _ hTfm]
                exact lintegral_mono (fun ω => hfv _)
            rw [hJk]
            refine le_trans (lintegral_mono (fun ω => le_self_add)) (hG k)
          ------------------------------------------------------------------
          have hTfmono : ∀ v v' : S → ℝ≥0∞, v ≤ v' → ∀ p, Tf v p ≤ Tf v' p := by
            intro v v' h p
            rw [hTf, hTf]
            gcongr
            exact h _
          have hBmono : ∀ v v' : S → ℝ≥0∞, v ≤ v' → ∀ x, B v x ≤ B v' x := by
            intro v v' h x
            rw [hB, hB]
            exact iInf₂_mono fun a _ => hTfmono v v' h _
          have hVmono : Monotone V := by
            refine monotone_nat_of_le_succ fun k => ?_
            induction k with
            | zero => rw [hV0]; exact fun _ => zero_le
            | succ k ih =>
              have := hBmono _ _ ih
              rw [← hVs, ← hVs] at this
              exact this
          have hVeq : ∀ k, V (k + 1) = fun x => ⨅ a ∈ M.U x, Tf (V k) (x, a) := by
            intro k; funext x; rw [hVs, hB]
          have hVlsc : ∀ k, LowerSemicontinuous (V k) := by
            intro k
            induction k with
            | zero => rw [hV0]; exact lowerSemicontinuous_const
            | succ k ih => rw [hVeq]; exact hBerge _ (hL1 _ ih)
          have hVmeas : ∀ k, Measurable (V k) := fun k => (hVlsc k).measurable
          have hWfun : W = fun x => ⨆ k, V k x := funext hW
          have hWlsc : LowerSemicontinuous W := by
            rw [hWfun]; exact lowerSemicontinuous_iSup fun k => hVlsc k
          have hWmeas : Measurable W := hWlsc.measurable
          have hTfsup : ∀ u : ℕ → S → ℝ≥0∞, (∀ m, Measurable (u m)) → Monotone u →
              ∀ p, Tf (fun y => ⨆ m, u m y) p = ⨆ m, Tf (u m) p := by
            intro u hu hmono p
            simp only [hTf]
            rw [lintegral_iSup hu hmono, ENNReal.mul_iSup, ENNReal.add_iSup]
          have hlscx : ∀ (g : S × A → ℝ≥0∞), LowerSemicontinuousOn g (graphK M) → ∀ x,
              LowerSemicontinuousOn (fun a => g (x, a)) (M.U x) := by
            intro g hg x a ha y hy
            have h1 := hg (x, a) ha y hy
            have h2 : Tendsto (fun a' : A => (x, a')) (𝓝[M.U x] a) (𝓝[graphK M] (x, a)) :=
              ((Continuous.prodMk_right x).continuousWithinAt).tendsto_nhdsWithin
                (fun a' ha' => ha')
            exact h2.eventually h1
          have hBW : ∀ x, B W x = W x := by
            intro x
            apply le_antisymm
            · -- compactness
              have hmin : ∀ k, ∃ a ∈ M.U x, V (k + 1) x = Tf (V k) (x, a) := by
                intro k
                obtain ⟨a, ha, hmin⟩ := (hlscx _ (hL1 _ (hVlsc k)) x).exists_isMinOn
                  (M.U_nonempty x) (M.U_compact x)
                refine ⟨a, ha, le_antisymm ?_ ?_⟩
                · rw [hVs, hB]; exact iInf₂_le a ha
                · rw [hVs, hB]; exact le_iInf₂ fun a' ha' => hmin ha'
              choose a ha haeq using hmin
              obtain ⟨a0, ha0, φ, hφ, hlim⟩ := (M.U_compact x).tendsto_subseq ha
              have hle : ∀ m, Tf (V m) (x, a0) ≤ W x := by
                intro m
                by_contra hcon
                push Not at hcon
                have hev := (hlscx _ (hL1 _ (hVlsc m)) x) a0 ha0 (W x) hcon
                have hlim' : Tendsto (a ∘ φ) atTop (𝓝[M.U x] a0) :=
                  tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => ha (φ n)⟩
                have hev2 := hlim'.eventually hev
                have hev3 : ∀ᶠ n in atTop, m ≤ φ n := hφ.tendsto_atTop.eventually (eventually_ge_atTop m)
                obtain ⟨n, hn1, hn2⟩ := (hev2.and hev3).exists
                have : Tf (V m) (x, a (φ n)) ≤ W x := by
                  calc Tf (V m) (x, a (φ n)) ≤ Tf (V (φ n)) (x, a (φ n)) :=
                        hTfmono _ _ (hVmono hn2) _
                    _ = V (φ n + 1) x := (haeq _).symm
                    _ ≤ W x := by rw [hW]; exact le_iSup (fun k => V k x) _
                exact absurd this (not_le.2 hn1)
              calc B W x ≤ Tf W (x, a0) := by rw [hB]; exact iInf₂_le a0 ha0
                _ = ⨆ m, Tf (V m) (x, a0) := by rw [hWfun]; exact hTfsup V hVmeas hVmono _
                _ ≤ W x := iSup_le hle
            · rw [hW]
              refine iSup_le fun k => ?_
              cases k with
              | zero => rw [hV0]; exact zero_le
              | succ k =>
                rw [hVs]
                exact hBmono _ _ (fun y => by rw [hW]; exact le_iSup (fun k => V k y) k) x
          have hadm : ∀ (π : Policy M) t hist, ∀ᵐ a ∂(π.rule t hist), a ∈ M.U hist.2 := by
            intro π t hist
            rw [ae_iff]
            exact π.adm t hist
          have hWle : ∀ (π : Policy M) x, W x ≤ discCost M π β x := by
            intro π x
            rw [hdisc, hW]
            refine iSup_le fun k => le_iSup_of_le k ?_
            refine hLB π V hV0 hVmeas (fun t hist => ?_) k x
            filter_upwards [hadm π t hist] with a ha m
            rw [hVs, hB]
            exact iInf₂_le a ha
          obtain ⟨fopt, hfopt⟩ := hsel (Tf W) (hL1 W hWlsc)
          have hfoptW : ∀ x, Tf W (x, fopt.1 x) = W x := by
            intro x; rw [hfopt, ← hB, hBW]
          have hJf_le : ∀ (f : StationaryPolicy M) (v : S → ℝ≥0∞), Measurable v →
              (∀ x, Tf v (x, f.1 x) ≤ v x) → ∀ x, discCost M f.toPolicy β x ≤ v x := by
            intro f v hv h x
            rw [hdisc]
            exact iSup_le fun k => hUB f v hv h k x
          have hJstar : ∀ x, discValue M β x = W x := by
            intro x
            apply le_antisymm
            · exact (iInf_le _ fopt.toPolicy).trans
                (hJf_le fopt W hWmeas (fun y => (hfoptW y).le) x)
            · exact le_iInf fun π => hWle π x
          have hJfun : discValue M β = W := funext hJstar
          -- policy evaluation for stationary policies
          have hJf : ∀ f : StationaryPolicy M, ∀ x,
              Tf (fun y => discCost M f.toPolicy β y) (x, f.1 x) = discCost M f.toPolicy β x := by
            intro f
            obtain ⟨u, hu0, hus⟩ : ∃ u : ℕ → S → ℝ≥0∞, u 0 = 0 ∧ ∀ m x, u (m + 1) x = Tf (u m) (x, f.1 x) :=
              ⟨fun m => (fun v x => Tf v (x, f.1 x))^[m] 0, rfl,
                fun m x => congrFun (Function.iterate_succ_apply' _ m 0) x⟩
            have hfm : Measurable fun x => (x, f.1 x) := measurable_id.prodMk f.2.1
            have humeas : ∀ m, Measurable (u m) := by
              intro m
              induction m with
              | zero => rw [hu0]; exact measurable_const
              | succ m ih =>
                have : u (m + 1) = fun x => ENNReal.ofReal (M.c (x, f.1 x)) +
                    ENNReal.ofReal β * ∫⁻ y, u m y ∂(M.P (x, f.1 x)) := by
                  funext x; rw [hus, hTf]
                rw [this]
                exact ((M.c_meas.comp hfm).ennreal_ofReal).add
                  (((ih.lintegral_kernel (κ := M.P)).comp hfm).const_mul _)
            have humono : Monotone u := by
              refine monotone_nat_of_le_succ fun m => ?_
              induction m with
              | zero => rw [hu0]; exact fun _ => zero_le
              | succ m ih => intro x; rw [hus (m + 1), hus m]; exact hTfmono _ _ ih _
            have hule : ∀ m x, u m x ≤ Jk f.toPolicy m x := by
              refine hLB f.toPolicy u hu0 humeas (fun t hist => ?_)
              have : f.toPolicy.rule t hist = Measure.dirac (f.1 hist.2) := by
                simp [StationaryPolicy.toPolicy, Kernel.deterministic_apply]
              rw [this, ae_dirac_eq]
              exact Filter.eventually_pure.2 fun m => (hus m hist.2).le
            have hUfix : ∀ x, Tf (fun y => ⨆ m, u m y) (x, f.1 x) = ⨆ m, u m x := by
              intro x
              rw [hTfsup u humeas humono]
              apply le_antisymm
              · exact iSup_le fun m => by rw [← hus]; exact le_iSup (fun m => u m x) (m + 1)
              · refine iSup_le fun m => ?_
                cases m with
                | zero => rw [hu0]; exact zero_le
                | succ m => rw [hus]; exact le_iSup (fun m => Tf (u m) (x, f.1 x)) m
            have heq : (fun y => discCost M f.toPolicy β y) = fun y => ⨆ m, u m y := by
              funext y
              apply le_antisymm
              · exact hJf_le f _ (Measurable.iSup humeas) (fun x => (hUfix x).le) y
              · rw [hdisc]; exact iSup_mono fun m => hule m y
            intro x
            simp only [heq]
            exact hUfix x
          ------------------------------------------------------------------
          -- EReal conversions
          have hcoeInf : ∀ (s : Set A) (g : A → ℝ≥0∞),
              ((⨅ a ∈ s, g a : ℝ≥0∞) : EReal) = ⨅ a ∈ s, (g a : EReal) := by
            intro s g
            apply le_antisymm
            · exact le_iInf₂ fun a ha => EReal.coe_ennreal_le_coe_ennreal_iff.2 (iInf₂_le a ha)
            · set m := ⨅ a ∈ s, (g a : EReal) with hm
              have hm0 : 0 ≤ m := le_iInf₂ fun a _ => EReal.coe_ennreal_nonneg _
              rw [← EReal.coe_toENNReal hm0]
              refine EReal.coe_ennreal_le_coe_ennreal_iff.2 (le_iInf₂ fun a ha => ?_)
              have : m ≤ (g a : EReal) := iInf₂_le a ha
              simpa using EReal.toENNReal_le_toENNReal this
          have hext : ∀ (μ : Measure S) (v : S → ℝ≥0∞),
              extIntegral μ (fun y => (v y : EReal)) = ((∫⁻ y, v y ∂μ : ℝ≥0∞) : EReal) := by
            intro μ v
            unfold extIntegral
            have : ∀ y, (-(v y : EReal)).toENNReal = 0 := fun y =>
              EReal.toENNReal_of_nonpos (by simpa using EReal.coe_ennreal_nonneg (v y))
            simp only [EReal.toENNReal_coe, this, lintegral_zero, EReal.coe_ennreal_zero, sub_zero]
          have hterm : ∀ (v : S → ℝ≥0∞) x a, a ∈ M.U x →
              (M.c (x, a) : EReal) + (β : EReal) * extIntegral (M.P (x, a)) (fun y => (v y : EReal)) =
                (Tf v (x, a) : EReal) := by
            intro v x a ha
            rw [hext, hTf, EReal.coe_ennreal_add, EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal,
              EReal.coe_ennreal_ofReal, max_eq_left (M.c_nonneg x a ha), max_eq_left hβ0.le]
          have hBell : ∀ (v : S → ℝ≥0∞) x,
              discBellman M β (fun y => (v y : EReal)) x = (B v x : EReal) := by
            intro v x
            unfold discBellman
            rw [hB, hcoeInf]
            exact iInf_congr fun a => iInf_congr fun ha => hterm v x a ha
          ------------------------------------------------------------------
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro x
            rw [hJfun, hBell, hBW]
          · intro f
            rw [hJfun]
            constructor
            · intro hopt x
              have hJW : (fun y => discCost M f.toPolicy β y) = W := by
                funext y; rw [hopt y, hJstar]
              rw [hterm W x _ (f.2.2 x), hBell, hBW, ← hJW, hJf f x]
            · intro h x
              have h' : ∀ x, Tf W (x, f.1 x) = W x := by
                intro x
                have := h x
                rw [hterm W x _ (f.2.2 x), hBell, hBW] at this
                exact_mod_cast this
              apply le_antisymm
              · rw [hJstar]; exact hJf_le f W hWmeas (fun y => (h' y).le) x
              · exact iInf_le _ _
          · refine ⟨fopt, fun x => le_antisymm ?_ (iInf_le _ _)⟩
            rw [hJstar]; exact hJf_le fopt W hWmeas (fun y => (hfoptW y).le) x
          · intro g _ hgb x0
            obtain ⟨C, hC⟩ := hgb
            have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x0)
            have hextmono : ∀ (μ : Measure S) (u u' : S → EReal), (∀ y, u y ≤ u' y) →
                extIntegral μ u ≤ extIntegral μ u' := by
              intro μ u u' h
              unfold extIntegral
              exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.2
                  (lintegral_mono fun y => EReal.toENNReal_le_toENNReal (h y)))
                (EReal.coe_ennreal_le_coe_ennreal_iff.2
                  (lintegral_mono fun y => EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (h y))))
            have hextup : ∀ (μ : Measure S), IsProbabilityMeasure μ → ∀ (v : S → ℝ≥0∞) (s : ℝ), 0 ≤ s →
                extIntegral μ (fun y => (v y : EReal) + s) = ((∫⁻ y, v y ∂μ : ℝ≥0∞) : EReal) + s := by
              intro μ _ v s hs
              have : (fun y => (v y : EReal) + s) = fun y => ((v y + ENNReal.ofReal s : ℝ≥0∞) : EReal) := by
                funext y; rw [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left hs]
              rw [this, hext, lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
                EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left hs]
            have hextdown : ∀ (μ : Measure S), IsProbabilityMeasure μ → ∀ (v : S → ℝ≥0∞) (s : ℝ), 0 ≤ s →
                ((∫⁻ y, v y ∂μ : ℝ≥0∞) : EReal) - s ≤ extIntegral μ (fun y => (v y : EReal) - s) := by
              intro μ _ v s hs
              set c := ENNReal.ofReal s with hcdef
              have hcs : (c : EReal) = s := by rw [hcdef, EReal.coe_ennreal_ofReal, max_eq_left hs]
              have h1 : ∀ y, ((v y : EReal) - s).toENNReal = v y - c := by
                intro y
                rw [← hcs, EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _), EReal.toENNReal_coe,
                  EReal.toENNReal_coe]
              have h2 : ∀ y, (-((v y : EReal) - s)).toENNReal = c - v y := by
                intro y
                rw [EReal.neg_sub (Or.inl (EReal.coe_ennreal_ne_bot _)) (Or.inr (EReal.coe_ne_top s)),
                  add_comm, ← sub_eq_add_neg, ← hcs, EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _),
                  EReal.toENNReal_coe, EReal.toENNReal_coe]
              unfold extIntegral
              simp only [h1, h2]
              have hN : ∫⁻ y, c - v y ∂μ ≤ c := by
                calc ∫⁻ y, c - v y ∂μ ≤ ∫⁻ _y, c ∂μ := lintegral_mono fun y => tsub_le_self
                  _ = c := by rw [lintegral_const, measure_univ, mul_one]
              have hkey : ∫⁻ y, v y ∂μ + ∫⁻ y, c - v y ∂μ ≤ ∫⁻ y, v y - c ∂μ + c := by
                calc ∫⁻ y, v y ∂μ + ∫⁻ y, c - v y ∂μ ≤ ∫⁻ y, (v y + (c - v y)) ∂μ := le_lintegral_add _ _
                  _ = ∫⁻ y, ((v y - c) + c) ∂μ := by
                      congr 1; funext y; rw [add_tsub_eq_max, tsub_add_eq_max, max_comm]
                  _ = ∫⁻ y, v y - c ∂μ + c := by
                      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
              have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
              have hNt : ∫⁻ y, c - v y ∂μ ≠ ⊤ := ne_top_of_le_ne_top hct hN
              rw [← hcs]
              rcases eq_or_ne (∫⁻ y, v y - c ∂μ) ⊤ with hA | hA
              · rw [hA, ← EReal.coe_ennreal_toReal hNt]
                simp
              · have hI : ∫⁻ y, v y ∂μ ≠ ⊤ := by
                  intro hI
                  rw [hI, top_add] at hkey
                  exact (ENNReal.add_ne_top.2 ⟨hA, hct⟩) (top_le_iff.1 hkey)
                rw [← EReal.coe_ennreal_toReal hNt, ← EReal.coe_ennreal_toReal hA,
                  ← EReal.coe_ennreal_toReal hI, ← EReal.coe_ennreal_toReal hct, ← EReal.coe_sub,
                  ← EReal.coe_sub, EReal.coe_le_coe_iff]
                have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA, hct⟩) hkey
                rw [ENNReal.toReal_add hI hNt, ENNReal.toReal_add hA hct] at this
                linarith
            -- one Bellman step
            have hTstep : ∀ (v : S → ℝ≥0∞), LowerSemicontinuous v → ∀ (u : S → EReal) (s : ℝ), 0 ≤ s →
                (∀ y, (v y : EReal) - s ≤ u y) → (∀ y, u y ≤ (v y : EReal) + s) → ∀ x,
                (B v x : EReal) - ((β * s : ℝ) : EReal) ≤ discBellman M β u x ∧
                  discBellman M β u x ≤ (B v x : EReal) + ((β * s : ℝ) : EReal) := by
              intro v hv u s hs hlo hhi x
              have hact : ∀ a ∈ M.U x,
                  (Tf v (x, a) : EReal) - ((β * s : ℝ) : EReal) ≤
                      (M.c (x, a) : EReal) + (β : EReal) * extIntegral (M.P (x, a)) u ∧
                  (M.c (x, a) : EReal) + (β : EReal) * extIntegral (M.P (x, a)) u ≤
                      (Tf v (x, a) : EReal) + ((β * s : ℝ) : EReal) := by
                intro a ha
                set E := extIntegral (M.P (x, a)) u with hEdef
                have hEl : ((∫⁻ y, v y ∂(M.P (x, a)) : ℝ≥0∞) : EReal) - s ≤ E :=
                  (hextdown _ inferInstance v s hs).trans (hextmono _ _ _ hlo)
                have hEu : E ≤ ((∫⁻ y, v y ∂(M.P (x, a)) : ℝ≥0∞) : EReal) + s :=
                  (hextmono _ _ _ hhi).trans (hextup _ inferInstance v s hs).le
                rw [← hterm v x a ha, hext]
                set I := ∫⁻ y, v y ∂(M.P (x, a)) with hIdef
                have hc0 := M.c_nonneg x a ha
                rcases eq_or_ne I ⊤ with hIt | hIt
                · rw [hIt] at hEl
                  have hE : E = ⊤ := by
                    have : ((⊤ : ℝ≥0∞) : EReal) - s = ⊤ := by simp
                    rw [this] at hEl; exact top_le_iff.1 hEl
                  rw [hE, hIt]
                  have hβE : (β : EReal) * ⊤ = ⊤ := EReal.coe_mul_top_of_pos hβ0
                  simp [hβE]
                  rw [← EReal.coe_mul, EReal.top_add_coe]
                · have hEt : E ≠ ⊤ := by
                    intro h; rw [h, ← EReal.coe_ennreal_toReal hIt] at hEu
                    exact absurd hEu (by rw [← EReal.coe_add]; exact not_le.2 (EReal.coe_lt_top _))
                  have hEb : E ≠ ⊥ := by
                    intro h; rw [h, ← EReal.coe_ennreal_toReal hIt, ← EReal.coe_sub] at hEl
                    exact absurd hEl (not_le.2 (EReal.bot_lt_coe _))
                  rw [← EReal.coe_toReal hEt hEb] at hEl hEu ⊢
                  rw [← EReal.coe_ennreal_toReal hIt] at hEl hEu ⊢
                  rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at hEl
                  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hEu
                  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub,
                    ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
                  constructor
                  · nlinarith
                  · nlinarith
              constructor
              · unfold discBellman
                refine le_iInf₂ fun a ha => le_trans ?_ (hact a ha).1
                refine EReal.sub_le_sub ?_ le_rfl
                rw [hB]
                exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (iInf₂_le a ha)
              · obtain ⟨a, ha, hmin⟩ := (hlscx _ (hL1 _ hv) x).exists_isMinOn
                  (M.U_nonempty x) (M.U_compact x)
                have hBa : B v x = Tf v (x, a) := by
                  rw [hB]
                  exact le_antisymm (iInf₂_le a ha) (le_iInf₂ fun a' ha' => hmin ha')
                unfold discBellman
                rw [hBa]
                exact (iInf₂_le a ha).trans (hact a ha).2
            have hbounds : ∀ k y,
                (V k y : EReal) - ((β ^ k * C : ℝ) : EReal) ≤ (discBellman M β)^[k] (fun y => (g y : EReal)) y ∧
                (discBellman M β)^[k] (fun y => (g y : EReal)) y ≤ (V k y : EReal) + ((β ^ k * C : ℝ) : EReal) := by
              intro k
              induction k with
              | zero =>
                intro y
                have := abs_le.1 (hC y)
                simp only [hV0, Pi.zero_apply, pow_zero, one_mul, Function.iterate_zero, id,
                  EReal.coe_ennreal_zero, zero_sub, zero_add]
                constructor
                · rw [← EReal.coe_neg, EReal.coe_le_coe_iff]; linarith
                · rw [EReal.coe_le_coe_iff]; linarith
              | succ k ih =>
                intro y
                rw [Function.iterate_succ_apply', hVs]
                have := hTstep (V k) (hVlsc k) _ (β ^ k * C) (by positivity) (fun y => (ih y).1)
                  (fun y => (ih y).2) y
                have he : β * (β ^ k * C) = β ^ (k + 1) * C := by ring
                rw [he] at this
                exact this
            have hVt : Tendsto (fun k => (V k x0 : EReal)) atTop (𝓝 (W x0 : EReal)) := by
              have : Tendsto (fun k => V k x0) atTop (𝓝 (W x0)) := by
                rw [hW]; exact tendsto_atTop_iSup fun i j hij => hVmono hij x0
              exact (continuous_coe_ennreal_ereal.tendsto _).comp this
            have hr : Tendsto (fun k : ℕ => ((β ^ k * C : ℝ) : EReal)) atTop (𝓝 ((0 : ℝ) : EReal)) := by
              have : Tendsto (fun k : ℕ => β ^ k * C) atTop (𝓝 0) := by
                simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const C
              exact (continuous_coe_real_ereal.tendsto _).comp this
            have hrn : Tendsto (fun k : ℕ => ((-(β ^ k * C) : ℝ) : EReal)) atTop (𝓝 ((0 : ℝ) : EReal)) := by
              have : Tendsto (fun k : ℕ => -(β ^ k * C)) atTop (𝓝 0) := by
                simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const C).neg
              exact (continuous_coe_real_ereal.tendsto _).comp this
            have hadd : ∀ (r : ℕ → ℝ), Tendsto (fun k : ℕ => ((r k : ℝ) : EReal)) atTop (𝓝 ((0 : ℝ) : EReal)) →
                Tendsto (fun k => (V k x0 : EReal) + ((r k : ℝ) : EReal)) atTop (𝓝 (W x0 : EReal)) := by
              intro r hr'
              have hc := (EReal.continuousAt_add (p := ((W x0 : EReal), ((0 : ℝ) : EReal)))
                (Or.inr (EReal.coe_ne_bot 0)) (Or.inr (EReal.coe_ne_top 0))).tendsto.comp
                  (hVt.prodMk_nhds hr')
              have h0 : ((W x0 : EReal) + ((0 : ℝ) : EReal)) = W x0 := by simp
              rw [h0] at hc
              exact hc
            rw [hJstar]
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hadd _ hrn) (hadd _ hr)
              (fun k => ?_) (fun k => (hbounds k x0).2)
            have := (hbounds k x0).1
            simpa [sub_eq_add_neg] using this
          · exact ⟨fun x => zero_le, hJfun ▸ hWlsc⟩
        ------------------------------------------------------------------
        -- (BELL) Bellman equation attained, and Bellman inequality, in ℝ≥0∞
        have hBell : ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∀ x, ∃ a ∈ M.U x,
            discValue M β x = ENNReal.ofReal (M.c (x, a)) +
              ENNReal.ofReal β * ∫⁻ y, discValue M β y ∂(M.P (x, a)) := by
          intro β hβ x
          obtain ⟨hi, hii, hiii, -, -, -⟩ := T21 β hβ
          obtain ⟨f, hf⟩ := hiii
          have hext : ∀ μ : Measure S, extIntegral μ (fun y => (discValue M β y : EReal)) =
              ((∫⁻ y, discValue M β y ∂μ : ℝ≥0∞) : EReal) := by
            intro μ
            unfold extIntegral
            simp only [EReal.toENNReal_coe]
            have : ∀ y, (-(discValue M β y : EReal)).toENNReal = 0 := fun y =>
              EReal.toENNReal_of_nonpos (EReal.neg_le_zero.mpr (EReal.coe_ennreal_nonneg _))
            simp only [this, lintegral_zero, EReal.coe_ennreal_zero, sub_zero]
          refine ⟨f.1 x, f.2.2 x, ?_⟩
          have h1 := (hii f).1 hf x
          rw [← hi x, hext] at h1
          have hc : (M.c (x, f.1 x) : EReal) = ((ENNReal.ofReal (M.c (x, f.1 x)) : ℝ≥0∞) : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left (M.c_nonneg x _ (f.2.2 x))]
          have hb : (β : EReal) = ((ENNReal.ofReal β : ℝ≥0∞) : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left hβ.1.le]
          rw [hc, hb, ← EReal.coe_ennreal_mul, ← EReal.coe_ennreal_add] at h1
          exact (EReal.coe_ennreal_eq_coe_ennreal_iff.1 h1).symm
        have hBellLE : ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∀ x, ∀ a ∈ M.U x,
            discValue M β x ≤ ENNReal.ofReal (M.c (x, a)) +
              ENNReal.ofReal β * ∫⁻ y, discValue M β y ∂(M.P (x, a)) := by
          intro β hβ x a ha
          obtain ⟨hi, -, -, -, -, -⟩ := T21 β hβ
          have hext : ∀ μ : Measure S, extIntegral μ (fun y => (discValue M β y : EReal)) =
              ((∫⁻ y, discValue M β y ∂μ : ℝ≥0∞) : EReal) := by
            intro μ
            unfold extIntegral
            simp only [EReal.toENNReal_coe]
            have : ∀ y, (-(discValue M β y : EReal)).toENNReal = 0 := fun y =>
              EReal.toENNReal_of_nonpos (EReal.neg_le_zero.mpr (EReal.coe_ennreal_nonneg _))
            simp only [this, lintegral_zero, EReal.coe_ennreal_zero, sub_zero]
          have h1 : (discValue M β x : EReal) ≤ (M.c (x, a) : EReal) +
              (β : EReal) * extIntegral (M.P (x, a)) (fun y => (discValue M β y : EReal)) := by
            rw [hi x]
            unfold discBellman
            exact iInf₂_le a ha
          rw [hext] at h1
          have hc : (M.c (x, a) : EReal) = ((ENNReal.ofReal (M.c (x, a)) : ℝ≥0∞) : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left (M.c_nonneg x _ ha)]
          have hb : (β : EReal) = ((ENNReal.ofReal β : ℝ≥0∞) : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left hβ.1.le]
          rw [hc, hb, ← EReal.coe_ennreal_mul, ← EReal.coe_ennreal_add] at h1
          exact EReal.coe_ennreal_le_coe_ennreal_iff.1 h1
        clear T21
        ------------------------------------------------------------------
        -- (ABEL) Abelian bound: discounted cost vs. average cost
        have hAbel : ∀ (π : Policy M) (x : S) (ℓ : ℝ), avgCost M π x < ENNReal.ofReal ℓ →
            ∃ C0 : ℝ, ∀ β ∈ Set.Ioo (0 : ℝ) 1,
              ENNReal.ofReal (1 - β) * discCost M π β x ≤ ENNReal.ofReal ((1 - β) * C0 + ℓ) := by
          clear * -
          intro π x ℓ hℓ
          obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ≥0∞, ∀ t,
              a t = ∫⁻ ω, ENNReal.ofReal (M.c (ω t)) ∂(pathMeasure M π x) := ⟨_, fun _ => rfl⟩
          have hcm : ∀ t, Measurable fun ω : ℕ → S × A => ENNReal.ofReal (M.c (ω t)) := fun t =>
            ENNReal.measurable_ofReal.comp (M.c_meas.comp (measurable_pi_apply t))
          have hcostN : ∀ N, costN M π N x = ∑ t ∈ Finset.range N, a t := by
            intro N
            rw [costN, lintegral_finset_sum _ (fun t _ => hcm t)]
            exact Finset.sum_congr rfl fun t _ => (ha t).symm
          have hdisc : ∀ β : ℝ, 0 ≤ β → discCost M π β x = ∑' t, ENNReal.ofReal β ^ t * a t := by
            intro β hβ
            rw [discCost]
            have e : ∀ ω : ℕ → S × A, ∑' t, ENNReal.ofReal (β ^ t * M.c (ω t)) =
                ∑' t, ENNReal.ofReal β ^ t * ENNReal.ofReal (M.c (ω t)) := fun ω =>
              tsum_congr fun t => by rw [ENNReal.ofReal_mul (pow_nonneg hβ t), ENNReal.ofReal_pow hβ]
            rw [lintegral_congr (fun ω => e ω),
              lintegral_tsum (fun t => ((hcm t).const_mul _).aemeasurable)]
            exact tsum_congr fun t => by rw [lintegral_const_mul _ (hcm t), ha]
          -- eventual linear bound on partial sums
          have hev := Filter.eventually_lt_of_limsup_lt hℓ
          obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 hev
          obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ≥0∞, ∀ N, S N = ∑ t ∈ Finset.range N, a t := ⟨_, fun _ => rfl⟩
          have hSmono : Monotone S := by
            intro N N' h; rw [hS, hS]
            exact Finset.sum_le_sum_of_subset (Finset.range_mono h)
          have hlin : ∀ N, N1 + 1 ≤ N → S N ≤ N * ENNReal.ofReal ℓ := by
            intro N hN
            have h1 := hN1 N (by omega)
            rw [hS, ← hcostN]
            have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
            calc costN M π N x = (N : ℝ≥0∞) * ((N : ℝ≥0∞)⁻¹ * costN M π N x) := by
                  rw [← mul_assoc, ENNReal.mul_inv_cancel hN0 (ENNReal.natCast_ne_top N), one_mul]
              _ ≤ N * ENNReal.ofReal ℓ := by
                  gcongr
          set N0 := N1 + 1 with hN0def
          have hS0 : S N0 < ⊤ := (hlin N0 le_rfl).trans_lt
            (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top)
          have hSall : ∀ N, S N ≤ S N0 + N * ENNReal.ofReal ℓ := by
            intro N
            rcases le_total N N0 with h | h
            · exact (hSmono h).trans le_self_add
            · exact (hlin N h).trans le_add_self
          have hℓ0 : 0 < ℓ := by
            by_contra hneg
            rw [ENNReal.ofReal_of_nonpos (not_lt.1 hneg)] at hℓ
            exact (ENNReal.not_lt_zero hℓ)
          refine ⟨(S N0).toReal, fun β hβ => ?_⟩
          obtain ⟨hβ0, hβ1⟩ := hβ
          set r := ENNReal.ofReal β with hr
          set L := ENNReal.ofReal ℓ with hL
          have hr1 : r < 1 := by rw [hr, ← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hβ1
          have hq : ENNReal.ofReal (1 - β) = 1 - r := by
            rw [ENNReal.ofReal_sub _ hβ0.le, ENNReal.ofReal_one]
          have hq0 : (1 - r) ≠ 0 := (tsub_pos_of_lt hr1).ne'
          have hqt : (1 - r) ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
          -- tail of the geometric series
          have htail : ∀ t : ℕ, ∑' N, (if t ≤ N then r ^ N else 0) = r ^ t * (1 - r)⁻¹ := by
            intro t
            have e1 : ∑ i ∈ Finset.range t, (if t ≤ i then r ^ i else 0) = 0 :=
              Finset.sum_eq_zero fun i hi => if_neg (by simpa using hi)
            have e2 : (fun n : ℕ => (fun N : ℕ => if t ≤ N then r ^ N else 0) (n + t)) =
                fun n : ℕ => r ^ t * r ^ n := by
              funext n
              show (if t ≤ n + t then r ^ (n + t) else 0) = r ^ t * r ^ n
              rw [if_pos (Nat.le_add_left t n), pow_add, mul_comm]
            have hs : HasSum (fun n : ℕ => (fun N : ℕ => if t ≤ N then r ^ N else 0) (n + t))
                (∑' n : ℕ, r ^ t * r ^ n) := by
              rw [e2]; exact ENNReal.summable.hasSum
            have h2 := HasSum.sum_range_add (f := fun N : ℕ => if t ≤ N then r ^ N else 0) (k := t) hs
            rw [h2.tsum_eq, e1, zero_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
          -- Abel identity
          have habel : ∀ b : ℕ → ℝ≥0∞, ∑' t, r ^ t * b t =
              (1 - r) * ∑' N, r ^ N * ∑ t ∈ Finset.range (N + 1), b t := by
            intro b
            have e1 : ∀ N, r ^ N * ∑ t ∈ Finset.range (N + 1), b t =
                ∑' t, (if t ≤ N then r ^ N * b t else 0) := by
              intro N
              rw [Finset.mul_sum, tsum_eq_sum (s := Finset.range (N + 1))]
              · refine Finset.sum_congr rfl fun t ht => ?_
                rw [if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht))]
              · intro t ht
                rw [if_neg]
                simpa [Nat.lt_succ_iff] using ht
            rw [tsum_congr e1, ENNReal.tsum_comm]
            have e2 : ∀ t, ∑' N, (if t ≤ N then r ^ N * b t else 0) = b t * (r ^ t * (1 - r)⁻¹) := by
              intro t
              rw [← htail t, ← ENNReal.tsum_mul_left]
              exact tsum_congr fun N => by split_ifs <;> simp [mul_comm]
            rw [tsum_congr e2, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun t => ?_
            calc r ^ t * b t = r ^ t * b t * ((1 - r) * (1 - r)⁻¹) := by
                  rw [ENNReal.mul_inv_cancel hq0 hqt, mul_one]
              _ = (1 - r) * (b t * (r ^ t * (1 - r)⁻¹)) := by ring
          have hone := habel (fun _ => 1)
          simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hone
          rw [ENNReal.tsum_geometric] at hone
          have hX : ∑' N, r ^ N * ((N + 1 : ℕ) : ℝ≥0∞) = (1 - r)⁻¹ * (1 - r)⁻¹ := by
            have : (1 - r)⁻¹ * (1 - r)⁻¹ = (1 - r)⁻¹ * ((1 - r) * ∑' N, r ^ N * ((N + 1 : ℕ) : ℝ≥0∞)) := by
              rw [hone]
            rw [this, ← mul_assoc, ENNReal.inv_mul_cancel hq0 hqt, one_mul]
          -- main estimate
          rw [hq, hdisc β hβ0.le, habel a]
          have hb : ∀ N, r ^ N * ∑ t ∈ Finset.range (N + 1), a t ≤
              S N0 * r ^ N + L * (r ^ N * ((N + 1 : ℕ) : ℝ≥0∞)) := by
            intro N
            rw [← hS]
            calc r ^ N * S (N + 1) ≤ r ^ N * (S N0 + ((N + 1 : ℕ) : ℝ≥0∞) * L) :=
                  by gcongr; exact hSall (N + 1)
              _ = S N0 * r ^ N + L * (r ^ N * ((N + 1 : ℕ) : ℝ≥0∞)) := by ring
          have hsum := ENNReal.tsum_le_tsum hb
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
            hX] at hsum
          have hrhs : ENNReal.ofReal ((1 - β) * (S N0).toReal + ℓ) = (1 - r) * S N0 + L := by
            rw [ENNReal.ofReal_add (mul_nonneg (by linarith) ENNReal.toReal_nonneg) hℓ0.le,
              ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_toReal hS0.ne, hq]
          rw [hrhs]
          calc (1 - r) * ((1 - r) * ∑' N, r ^ N * ∑ t ∈ Finset.range (N + 1), a t)
              ≤ (1 - r) * ((1 - r) * (S N0 * (1 - r)⁻¹ + L * ((1 - r)⁻¹ * (1 - r)⁻¹))) :=
                by gcongr
            _ = (1 - r) * S N0 * ((1 - r) * (1 - r)⁻¹) +
                  L * (((1 - r) * (1 - r)⁻¹) * ((1 - r) * (1 - r)⁻¹)) := by ring
            _ = (1 - r) * S N0 + L := by rw [ENNReal.mul_inv_cancel hq0 hqt]; ring
        ------------------------------------------------------------------
        -- (AVGUB) a stationary policy satisfying the ACOI inequality has average cost ≤ ρ
        have hAvgUB : ∀ (f : StationaryPolicy M) (w : S → ℝ≥0∞) (ρ : ℝ), Measurable w →
            (∀ x, w x < ⊤) →
            (∀ x, ENNReal.ofReal (M.c (x, f.1 x)) + ∫⁻ y, w y ∂(M.P (x, f.1 x)) ≤
              ENNReal.ofReal ρ + w x) →
            ∀ x, avgCost M f.toPolicy x ≤ ENNReal.ofReal ρ := by
          clear * - h22
          intro f w ρ hw hwfin hfw x
          have hf : Measurable f.1 := f.2.1
          have hinit : IsProbabilityMeasure (initMeasure f.toPolicy x) := by
            unfold initMeasure
            exact Measure.isProbabilityMeasure_map (by fun_prop)
          have hP : IsProbabilityMeasure (pathMeasure M f.toPolicy x) := by
            unfold pathMeasure; infer_instance
          have hA0 : ∀ φ : S × A → ℝ≥0∞, Measurable φ →
              ∫⁻ ω, φ (ω 0) ∂(pathMeasure M f.toPolicy x) = φ (x, f.1 x) := by
            intro φ hφ
            have h1 : (pathMeasure M f.toPolicy x).map (Preorder.frestrictLe (π := fun _ : ℕ => S × A) 0) =
                (initMeasure f.toPolicy x).map
                  (MeasurableEquiv.piUnique (fun _ : Finset.Iic (0:ℕ) => S × A)).symm := by
              unfold pathMeasure Kernel.trajMeasure
              rw [Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe, Kernel.partialTraj_self,
                Measure.id_comp]
            have hφ0 : Measurable (fun h : (Finset.Iic (0:ℕ)) → S × A => φ (h ⟨0, Finset.mem_Iic.2 le_rfl⟩)) :=
              hφ.comp (measurable_pi_apply _)
            have h2 : ∫⁻ ω, φ (ω 0) ∂(pathMeasure M f.toPolicy x) =
                ∫⁻ h, φ (h ⟨0, Finset.mem_Iic.2 le_rfl⟩)
                  ∂((pathMeasure M f.toPolicy x).map (Preorder.frestrictLe (π := fun _ : ℕ => S × A) 0)) := by
              rw [lintegral_map hφ0 (by fun_prop)]; rfl
            have h3 : ∀ a : S × A, (MeasurableEquiv.piUnique (fun _ : Finset.Iic (0:ℕ) => S × A)).symm a
                ⟨0, Finset.mem_Iic.2 le_rfl⟩ = a := fun a =>
              (MeasurableEquiv.piUnique (fun _ : Finset.Iic (0:ℕ) => S × A)).apply_symm_apply a
            rw [h2, h1, lintegral_map hφ0 (by fun_prop)]
            simp only [h3]
            unfold initMeasure
            rw [lintegral_map hφ (by fun_prop)]
            change ∫⁻ a, _ ∂(Measure.dirac (f.1 x)) = _
            exact lintegral_dirac' _ (hφ.comp measurable_prodMk_left)
          have hA1 : ∀ (t : ℕ) (φ : S × A → ℝ≥0∞), Measurable φ →
              ∫⁻ ω, φ (ω (t+1)) ∂(pathMeasure M f.toPolicy x) =
                ∫⁻ ω, ∫⁻ y, φ (y, f.1 y) ∂(M.P (ω t)) ∂(pathMeasure M f.toPolicy x) := by
            intro t φ hφ
            have h1 : ((pathMeasure M f.toPolicy x).map (Preorder.frestrictLe (π := fun _ : ℕ => S × A) t)
                ⊗ₘ (stepKernel M f.toPolicy t)) =
                (pathMeasure M f.toPolicy x).map
                  (fun ω => (Preorder.frestrictLe (π := fun _ : ℕ => S × A) t ω, ω (t+1))) :=
              Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
            have hφ2 : Measurable (fun q : (Finset.Iic t → S × A) × S × A => φ q.2) :=
              hφ.comp measurable_snd
            have h2 : ∫⁻ ω, φ (ω (t+1)) ∂(pathMeasure M f.toPolicy x) = ∫⁻ q, φ q.2
                ∂((pathMeasure M f.toPolicy x).map
                  (fun ω => (Preorder.frestrictLe (π := fun _ : ℕ => S × A) t ω, ω (t+1)))) := by
              rw [lintegral_map hφ2 (by fun_prop)]
            rw [h2, ← h1, Measure.lintegral_compProd hφ2, lintegral_map _ (by fun_prop)]
            · refine lintegral_congr (fun ω => ?_)
              have k1 : IsMarkovKernel (M.P.comap (lastPair (S := S) (A := A) t) (measurable_pi_apply _)) :=
                Kernel.IsMarkovKernel.comap _ _
              have k2 : IsMarkovKernel ((f.toPolicy.rule (t + 1)).comap
                  (fun p : (Π _ : Finset.Iic t, S × A) × S => (histFin t p.1, p.2))
                  (((measurable_histFin t).comp measurable_fst).prodMk measurable_snd)) :=
                Kernel.IsMarkovKernel.comap _ _
              unfold stepKernel
              rw [Kernel.lintegral_compProd _ _ _ hφ]
              refine lintegral_congr (fun y => ?_)
              change ∫⁻ a, φ (y, a) ∂(Measure.dirac (f.1 y)) = _
              exact lintegral_dirac' _ (hφ.comp measurable_prodMk_left)
            · exact hφ2.lintegral_kernel_prod_right'
          have hC : ∀ (t : ℕ) (φ : S × A → ℝ≥0∞), Measurable φ →
              ∫⁻ ω, φ (ω t) ∂(pathMeasure M f.toPolicy x) =
                ∫⁻ ω, φ ((ω t).1, f.1 (ω t).1) ∂(pathMeasure M f.toPolicy x) := by
            intro t φ hφ
            have hφ' : Measurable (fun p : S × A => φ (p.1, f.1 p.1)) :=
              hφ.comp (measurable_fst.prodMk (hf.comp measurable_fst))
            cases t with
            | zero => rw [hA0 φ hφ, hA0 _ hφ']
            | succ t => rw [hA1 t φ hφ, hA1 t _ hφ']
          have hcm : ∀ t, Measurable (fun ω : ℕ → S × A => ENNReal.ofReal (M.c (ω t))) := fun t =>
            ENNReal.measurable_ofReal.comp (M.c_meas.comp (measurable_pi_apply t))
          have hSm : ∀ j, Measurable (fun ω : ℕ → S × A =>
              ∑ t ∈ Finset.range j, ENNReal.ofReal (M.c (ω t))) := fun j =>
            Finset.measurable_sum _ (fun t _ => hcm t)
          have hvm : ∀ t, Measurable (fun ω : ℕ → S × A => w (ω t).1) := fun t =>
            hw.comp (measurable_fst.comp (measurable_pi_apply t))
          have hTm : Measurable (fun p : S × A => ENNReal.ofReal (M.c p) + ∫⁻ y, w y ∂(M.P p)) :=
            (ENNReal.measurable_ofReal.comp M.c_meas).add hw.lintegral_kernel
          have hG : ∀ j : ℕ, ∫⁻ ω, (∑ t ∈ Finset.range j, ENNReal.ofReal (M.c (ω t))) +
              w (ω j).1 ∂(pathMeasure M f.toPolicy x) ≤ (j : ℝ≥0∞) * ENNReal.ofReal ρ + w x := by
            intro j
            induction j with
            | zero =>
              simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, zero_mul]
              rw [hA0 (fun p => w p.1) (hw.comp measurable_fst)]
            | succ j ih =>
              have hpt : ∀ ω : ℕ → S × A, (∑ t ∈ Finset.range (j+1), ENNReal.ofReal (M.c (ω t))) +
                  w (ω (j+1)).1 =
                  (∑ t ∈ Finset.range j, ENNReal.ofReal (M.c (ω t))) +
                  (ENNReal.ofReal (M.c (ω j)) + w (ω (j+1)).1) := by
                intro ω
                rw [Finset.sum_range_succ, add_assoc]
              have hT : ∫⁻ ω, ENNReal.ofReal (M.c (ω j)) + w (ω (j+1)).1 ∂(pathMeasure M f.toPolicy x) ≤
                  ∫⁻ ω, ENNReal.ofReal ρ + w (ω j).1 ∂(pathMeasure M f.toPolicy x) := by
                rw [lintegral_add_left (hcm j), hA1 j (fun p => w p.1) (hw.comp measurable_fst)]
                have hm3 : Measurable (fun ω : ℕ → S × A => ∫⁻ y, w y ∂(M.P (ω j))) :=
                  hw.lintegral_kernel.comp (measurable_pi_apply j)
                rw [← lintegral_add_left (hcm j)]
                have h4 : ∫⁻ ω, ENNReal.ofReal (M.c (ω j)) + ∫⁻ y, w y ∂(M.P (ω j))
                    ∂(pathMeasure M f.toPolicy x) =
                    ∫⁻ ω, ENNReal.ofReal (M.c ((ω j).1, f.1 (ω j).1)) +
                      ∫⁻ y, w y ∂(M.P ((ω j).1, f.1 (ω j).1)) ∂(pathMeasure M f.toPolicy x) :=
                  hC j _ hTm
                rw [h4]
                exact lintegral_mono (fun ω => hfw _)
              calc ∫⁻ ω, (∑ t ∈ Finset.range (j+1), ENNReal.ofReal (M.c (ω t))) +
                    w (ω (j+1)).1 ∂(pathMeasure M f.toPolicy x)
                  = ∫⁻ ω, (∑ t ∈ Finset.range j, ENNReal.ofReal (M.c (ω t))) ∂(pathMeasure M f.toPolicy x)
                    + ∫⁻ ω, ENNReal.ofReal (M.c (ω j)) + w (ω (j+1)).1 ∂(pathMeasure M f.toPolicy x) := by
                    rw [lintegral_congr hpt, lintegral_add_left (hSm j)]
                _ ≤ ∫⁻ ω, (∑ t ∈ Finset.range j, ENNReal.ofReal (M.c (ω t))) ∂(pathMeasure M f.toPolicy x)
                    + ∫⁻ ω, ENNReal.ofReal ρ + w (ω j).1 ∂(pathMeasure M f.toPolicy x) := by gcongr
                _ = (∫⁻ ω, (∑ t ∈ Finset.range j, ENNReal.ofReal (M.c (ω t))) + w (ω j).1
                      ∂(pathMeasure M f.toPolicy x)) + ENNReal.ofReal ρ := by
                    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                      lintegral_add_left (hSm j)]
                    ring
                _ ≤ ((j : ℝ≥0∞) * ENNReal.ofReal ρ + w x) + ENNReal.ofReal ρ := by gcongr
                _ = ((j + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ρ + w x := by push_cast; ring
          have hcost : ∀ N : ℕ, costN M f.toPolicy N x ≤ (N : ℝ≥0∞) * ENNReal.ofReal ρ + w x := fun N =>
            le_trans (lintegral_mono (fun ω => le_self_add)) (hG N)
          have hlim : Tendsto (fun N : ℕ => (N : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) * ENNReal.ofReal ρ + w x))
              atTop (𝓝 (ENNReal.ofReal ρ)) := by
            have h1 : Tendsto (fun N : ℕ => ENNReal.ofReal ρ + (N : ℝ≥0∞)⁻¹ * w x) atTop
                (𝓝 (ENNReal.ofReal ρ + 0 * w x)) :=
              tendsto_const_nhds.add (ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero
                (Or.inr (hwfin x).ne))
            rw [zero_mul, add_zero] at h1
            refine h1.congr' ?_
            filter_upwards [eventually_ge_atTop 1] with N hN
            have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hN)
            rw [mul_add, ← mul_assoc, ENNReal.inv_mul_cancel hN0 (ENNReal.natCast_ne_top N), one_mul]
          unfold avgCost
          calc limsup (fun N : ℕ => (N : ℝ≥0∞)⁻¹ * costN M f.toPolicy N x) atTop
              ≤ limsup (fun N : ℕ => (N : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) * ENNReal.ofReal ρ + w x)) atTop :=
                limsup_le_limsup (Eventually.of_forall (fun N => mul_le_mul_of_nonneg_left (hcost N) bot_le))
            _ = ENNReal.ofReal ρ := hlim.limsup_eq
        ------------------------------------------------------------------
        -- (LINT) weak continuity: ∫⁻ w dP is lsc on K for lsc w
        have hLint : ∀ w : S → ℝ≥0∞, LowerSemicontinuous w →
            LowerSemicontinuousOn (fun p => ∫⁻ z, w z ∂(M.P p)) (graphK M) := by
          intro w hw
          intro p0 hp0 y hy
          by_contra hcon
          rw [Filter.not_eventually] at hcon
          obtain ⟨xs, hxs, hFx⟩ := exists_seq_forall_of_frequently hcon
          let μs : ℕ → ProbabilityMeasure S := fun n => ⟨M.P (xs n), inferInstance⟩
          let μ0 : ProbabilityMeasure S := ⟨M.P p0, inferInstance⟩
          have hconv : Tendsto μs atTop (𝓝 μ0) := by
            rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
            intro f
            have hc := h22 f f.continuous ⟨‖f‖, fun z => by
              simpa [Real.norm_eq_abs] using f.norm_coe_le_norm z⟩
            exact (hc p0 hp0).tendsto.comp hxs
          have hopen : ∀ G : Set S, IsOpen G → M.P p0 G ≤ atTop.liminf (fun n => M.P (xs n) G) :=
            fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv hG
          have hw_meas : Measurable w := hw.measurable
          have key : ∀ m : ℕ, ∫⁻ z, min (m : ℝ≥0∞) (w z) ∂(M.P p0) ≤
              atTop.liminf (fun n => ∫⁻ z, min (m : ℝ≥0∞) (w z) ∂(M.P (xs n))) := by
            intro m
            have hmt : (m : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top m
            set f : S → ℝ := fun z => ENNReal.truncateToReal m (w z) with hfdef
            have hf_lsc : LowerSemicontinuous f :=
              (ENNReal.continuous_truncateToReal hmt).comp_lowerSemicontinuous hw
                (ENNReal.monotone_truncateToReal hmt)
            have hf_eq : ∀ z, min (m : ℝ≥0∞) (w z) = ENNReal.ofReal (f z) := by
              intro z
              rw [hfdef]
              simp only [ENNReal.truncateToReal]
              rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top hmt (min_le_left _ _))]
            simp_rw [hf_eq]
            have hf_nn : 0 ≤ f := fun z => ENNReal.truncateToReal_nonneg
            have hf_meas : Measurable f := hf_lsc.measurable
            simp_rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall hf_nn)
              hf_meas.aemeasurable]
            calc ∫⁻ t in Set.Ioi 0, M.P p0 {a | t < f a}
                ≤ ∫⁻ t in Set.Ioi 0, atTop.liminf (fun n => M.P (xs n) {a | t < f a}) :=
                  lintegral_mono (fun t => hopen _ (lowerSemicontinuous_iff_isOpen_preimage.mp hf_lsc t))
              _ ≤ _ := lintegral_liminf_le (fun n => Antitone.measurable (fun s t hst =>
                  measure_mono (fun ω hω => lt_of_le_of_lt hst hω)))
          have hsup : ∀ q, ∫⁻ z, w z ∂(M.P q) = ⨆ m : ℕ, ∫⁻ z, min (m : ℝ≥0∞) (w z) ∂(M.P q) := by
            intro q
            rw [← lintegral_iSup (fun m => measurable_const.min hw_meas)
              (fun a b hab z => min_le_min_right _ (Nat.cast_le.mpr hab))]
            congr 1
            funext z
            change w z = ⨆ m : ℕ, (m : ℝ≥0∞) ⊓ w z
            rw [← iSup_inf_eq, ENNReal.iSup_natCast, top_inf_eq]
          change y < ∫⁻ z, w z ∂(M.P p0) at hy
          rw [hsup] at hy
          obtain ⟨m, hm⟩ := lt_iSup_iff.mp hy
          have h1 := lt_of_lt_of_le hm (key m)
          have h2 : atTop.liminf (fun n => ∫⁻ z, min (m : ℝ≥0∞) (w z) ∂(M.P (xs n))) ≤ y := by
            refine Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
            exact (lintegral_mono fun z => min_le_right _ _).trans (not_lt.mp (hFx n))
          exact lt_irrefl _ (h1.trans_le h2)
        -- (SEL) measurable argmin selector for an lsc function on K
        have hsel : ∀ h : S × A → ℝ≥0∞, LowerSemicontinuousOn h (graphK M) →
            ∃ f : StationaryPolicy M, ∀ x, h (x, f.1 x) = ⨅ a ∈ M.U x, h (x, a) := by
          have hBerge : ∀ h : S × A → ℝ≥0∞, LowerSemicontinuousOn h (graphK M) →
              LowerSemicontinuous (fun x => ⨅ a ∈ M.U x, h (x, a)) := by
            have husc : UpperSemicontinuousMulti M.U := h23.1
            clear * - husc
            intro h hh x0 y hy
            obtain ⟨y', hyy', hy'⟩ := exists_between hy
            have key : ∀ a ∈ M.U x0, ∃ N ∈ 𝓝 x0, ∃ O : Set A, IsOpen O ∧ a ∈ O ∧
                ∀ x' ∈ N, ∀ b ∈ O, b ∈ M.U x' → y' < h (x', b) := by
              intro a ha
              have hmem : (x0, a) ∈ graphK M := ha
              have hlt : y' < h (x0, a) :=
                lt_of_lt_of_le hy' (iInf₂_le (f := fun a (_ : a ∈ M.U x0) => h (x0, a)) a ha)
              have hev := hh (x0, a) hmem y' hlt
              rw [eventually_nhdsWithin_iff] at hev
              obtain ⟨u, hu, hu'⟩ := mem_nhds_prod_iff.1 hev
              obtain ⟨v, hv, hsub⟩ := hu'
              obtain ⟨O, hOv, hOo, haO⟩ := mem_nhds_iff.1 hv
              refine ⟨u, hu, O, hOo, haO, fun x' hx' b hb hbU => ?_⟩
              exact hsub (Set.mk_mem_prod hx' (hOv hb)) hbU
            choose N hN O hOo haO hO using key
            obtain ⟨t, ht⟩ := (M.U_compact x0).elim_nhds_subcover' O
              (fun a ha => (hOo a ha).mem_nhds (haO a ha))
            have hG : IsOpen (⋃ a ∈ t, O (a : A) a.2) :=
              isOpen_biUnion (fun a _ => hOo _ _)
            have h1 := husc x0 _ hG ht
            have h2 : ∀ᶠ x' in 𝓝 x0, ∀ a ∈ t, x' ∈ N (a : A) a.2 :=
              (Filter.eventually_all_finset t).2 (fun a _ => hN _ _)
            filter_upwards [h1, h2] with x' hx'1 hx'2
            refine lt_of_lt_of_le hyy' (le_iInf₂ fun b hb => ?_)
            obtain ⟨a, hat, hba⟩ := Set.mem_iUnion₂.1 (hx'1 hb)
            exact (hO _ _ x' (hx'2 a hat) b hba hb).le
          intro h hh
          -- a countable separating family of continuous real functions on `A`
          obtain ⟨φ, hφc, hφsep⟩ : ∃ φ : ℕ → A → ℝ, (∀ n, Continuous (φ n)) ∧
              ∀ a b, (∀ n, φ n a = φ n b) → a = b := by
            by_cases hA : Nonempty A
            · let _ : MetricSpace A := TopologicalSpace.metrizableSpaceMetric A
              refine ⟨fun n a => dist a (denseSeq A n), fun n => continuous_id.dist continuous_const,
                fun a b hab => ?_⟩
              have he : (fun y => dist a y) = fun y => dist b y :=
                Continuous.ext_on (denseRange_denseSeq A) (continuous_const.dist continuous_id)
                  (continuous_const.dist continuous_id)
                  (by rintro _ ⟨n, rfl⟩; simpa [dist_comm] using hab n)
              have := congrFun he a
              simp only [dist_self] at this
              exact (dist_eq_zero.1 this.symm).symm
            · exact ⟨fun _ _ => 0, fun _ => continuous_const, fun a _ _ => (hA ⟨a⟩).elim⟩
          -- sections of `h` are lower semicontinuous on subsets of `U x`
          have hsec : ∀ x (s : Set A), s ⊆ M.U x → LowerSemicontinuousOn (fun a => h (x, a)) s := by
            intro x s hs a ha y hy
            have h1 := hh (x, a) (hs ha) y hy
            have ht : Tendsto (fun a' : A => (x, a')) (𝓝[s] a) (𝓝[graphK M] (x, a)) := by
              rw [tendsto_nhdsWithin_iff]
              refine ⟨((continuous_const.prodMk continuous_id).tendsto a).mono_left nhdsWithin_le_nhds,
                ?_⟩
              filter_upwards [self_mem_nhdsWithin] with a' ha' using hs ha'
            exact ht.eventually h1
          -- the "restrict to `C`" modification preserves lower semicontinuity on the graph
          have hres : ∀ (g : S × A → ℝ≥0∞) (C : Set A), IsClosed C → LowerSemicontinuousOn g (graphK M) →
              LowerSemicontinuousOn (fun p => if p.2 ∈ C then g p else ⊤) (graphK M) := by
            intro g C hC hg p hp y hy
            by_cases hpC : p.2 ∈ C
            · simp only [hpC, if_true] at hy
              filter_upwards [hg p hp y hy] with q hq
              split_ifs
              · exact hq
              · exact lt_of_lt_of_le hq le_top
            · simp only [hpC, if_false] at hy
              have hO : {q : S × A | q.2 ∉ C} ∈ 𝓝[graphK M] p :=
                mem_nhdsWithin_of_mem_nhds ((hC.isOpen_compl.preimage continuous_snd).mem_nhds hpC)
              filter_upwards [hO] with q hq
              have hq' : q.2 ∉ C := hq
              simp only [hq', if_false]
              exact hy
          -- the argmin step
          have hstep : ∀ (K : S → Set A) (ψ : A → ℝ), Continuous ψ →
              (∀ x, IsCompact (K x)) → (∀ x, (K x).Nonempty) →
              (∀ C : Set A, IsClosed C → MeasurableSet {x | (K x ∩ C).Nonempty}) →
              (∀ x, IsCompact {a ∈ K x | ∀ b ∈ K x, ψ a ≤ ψ b}) ∧
              (∀ x, ({a ∈ K x | ∀ b ∈ K x, ψ a ≤ ψ b}).Nonempty) ∧
              (∀ C : Set A, IsClosed C →
                MeasurableSet {x | ({a ∈ K x | ∀ b ∈ K x, ψ a ≤ ψ b} ∩ C).Nonempty}) := by
            intro K ψ hψ hKc hKn hKm
            have hmin : ∀ x, ∃ a ∈ K x, IsMinOn ψ (K x) a := fun x =>
              (hKc x).exists_isMinOn (hKn x) hψ.continuousOn
            choose μ hμK hμmin using hmin
            have hiff0 : ∀ x a, (a ∈ K x ∧ ∀ b ∈ K x, ψ a ≤ ψ b) ↔ (a ∈ K x ∧ ψ a ≤ ψ (μ x)) :=
              fun x a => ⟨fun h => ⟨h.1, h.2 _ (hμK x)⟩,
                fun h => ⟨h.1, fun b hb => h.2.trans (isMinOn_iff.1 (hμmin x) b hb)⟩⟩
            have hset : ∀ x, {a ∈ K x | ∀ b ∈ K x, ψ a ≤ ψ b} = K x ∩ ψ ⁻¹' Set.Iic (ψ (μ x)) := by
              intro x; ext a; exact hiff0 x a
            have hmle : ∀ x (q : ℝ), ψ (μ x) ≤ q ↔ (K x ∩ ψ ⁻¹' Set.Iic q).Nonempty := by
              intro x q
              constructor
              · intro hq; exact ⟨μ x, hμK x, hq⟩
              · rintro ⟨a, ha, haq⟩; exact (isMinOn_iff.1 (hμmin x) a ha).trans haq
            have hmeas : Measurable fun x => ψ (μ x) := by
              apply measurable_of_Iic
              intro q
              have : (fun x => ψ (μ x)) ⁻¹' Set.Iic q = {x | (K x ∩ ψ ⁻¹' Set.Iic q).Nonempty} := by
                ext x; exact hmle x q
              rw [this]; exact hKm _ (isClosed_Iic.preimage hψ)
            refine ⟨fun x => ?_, fun x => ⟨μ x, hμK x, isMinOn_iff.1 (hμmin x)⟩, fun C hC => ?_⟩
            · rw [hset x]; exact (hKc x).inter_right (isClosed_Iic.preimage hψ)
            have hkey : ∀ x, ({a ∈ K x | ∀ b ∈ K x, ψ a ≤ ψ b} ∩ C).Nonempty ↔
                ∀ q : ℚ, ψ (μ x) < q → (K x ∩ (C ∩ ψ ⁻¹' Set.Iic (q : ℝ))).Nonempty := by
              intro x
              rw [hset x]
              constructor
              · rintro ⟨a, ⟨haK, ham⟩, haC⟩ q hq
                exact ⟨a, haK, haC, le_trans ham hq.le⟩
              · intro H
                obtain ⟨q0, hq0⟩ := exists_rat_gt (ψ (μ x))
                have hne : (K x ∩ C).Nonempty := by
                  obtain ⟨a, haK, haC, _⟩ := H q0 hq0
                  exact ⟨a, haK, haC⟩
                obtain ⟨b, ⟨hbK, hbC⟩, hbmin⟩ :=
                  ((hKc x).inter_right hC).exists_isMinOn hne hψ.continuousOn
                by_cases hb : ψ b ≤ ψ (μ x)
                · exact ⟨b, ⟨hbK, hb⟩, hbC⟩
                · rw [not_le] at hb
                  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hb
                  obtain ⟨c, hcK, hcC, hcq⟩ := H q hq1
                  have := isMinOn_iff.1 hbmin c ⟨hcK, hcC⟩
                  have hcq' : ψ c ≤ q := hcq
                  exact absurd (lt_of_le_of_lt (this.trans hcq') hq2) (lt_irrefl _)
            have : {x | ({a ∈ K x | ∀ b ∈ K x, ψ a ≤ ψ b} ∩ C).Nonempty} =
                ⋂ q : ℚ, ({x | ψ (μ x) < q}ᶜ ∪ {x | (K x ∩ (C ∩ ψ ⁻¹' Set.Iic (q : ℝ))).Nonempty}) := by
              ext x
              simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
              rw [hkey x]
              exact forall_congr' fun q => imp_iff_not_or
            rw [this]
            exact MeasurableSet.iInter fun q =>
              ((measurableSet_lt hmeas measurable_const).compl).union
                (hKm _ (hC.inter (isClosed_Iic.preimage hψ)))
          -- the base level: argmin of `h (x, ·)` on `U x`
          have hmin0 : ∀ x, ∃ a ∈ M.U x, IsMinOn (fun a => h (x, a)) (M.U x) a := fun x =>
            (hsec x _ subset_rfl).exists_isMinOn (M.U_nonempty x) (M.U_compact x)
          choose ν hνU hνmin using hmin0
          have hset0 : ∀ x, {a ∈ M.U x | ∀ b ∈ M.U x, h (x, a) ≤ h (x, b)} =
              M.U x ∩ (fun a => h (x, a)) ⁻¹' Set.Iic (h (x, ν x)) := by
            intro x; ext a
            exact ⟨fun H => ⟨H.1, H.2 _ (hνU x)⟩,
              fun H => ⟨H.1, fun b hb => le_trans H.2 (isMinOn_iff.1 (hνmin x) b hb)⟩⟩
          have hbase : (∀ x, IsCompact {a ∈ M.U x | ∀ b ∈ M.U x, h (x, a) ≤ h (x, b)}) ∧
              (∀ x, ({a ∈ M.U x | ∀ b ∈ M.U x, h (x, a) ≤ h (x, b)}).Nonempty) ∧
              (∀ C : Set A, IsClosed C → MeasurableSet
                {x | ({a ∈ M.U x | ∀ b ∈ M.U x, h (x, a) ≤ h (x, b)} ∩ C).Nonempty}) := by
            refine ⟨fun x => ?_, fun x => ⟨ν x, hνU x, isMinOn_iff.1 (hνmin x)⟩, fun C hC => ?_⟩
            · rw [hset0 x]
              exact (hsec x _ subset_rfl).isCompact_inter_preimage_Iic (M.U_compact x) _
            have hm1 := (hBerge _ (hres h C hC hh)).measurable
            have hm0 := (hBerge _ (hres (fun _ => 0) C hC
              (continuous_const.lowerSemicontinuous.lowerSemicontinuousOn _))).measurable
            have hm := (hBerge h hh).measurable
            have e : {x | ({a ∈ M.U x | ∀ b ∈ M.U x, h (x, a) ≤ h (x, b)} ∩ C).Nonempty} =
                {x | (⨅ a ∈ M.U x, (fun p : S × A => if p.2 ∈ C then (0 : ℝ≥0∞) else ⊤) (x, a)) ≤ 0} ∩
                {x | (⨅ a ∈ M.U x, (fun p : S × A => if p.2 ∈ C then h p else ⊤) (x, a)) ≤
                  ⨅ a ∈ M.U x, h (x, a)} := by
              ext x
              simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
              constructor
              · rintro ⟨a, ⟨haU, hamin⟩, haC⟩
                refine ⟨?_, ?_⟩
                · refine le_trans (iInf₂_le a haU) ?_
                  simp [haC]
                · refine le_trans (iInf₂_le a haU) ?_
                  simp only [haC, if_true]
                  exact le_iInf₂ fun b hb => hamin b hb
              · rintro ⟨H0, H1⟩
                have hne : (M.U x ∩ C).Nonempty := by
                  by_contra hne
                  rw [Set.not_nonempty_iff_eq_empty] at hne
                  have : (⨅ a ∈ M.U x, (fun p : S × A => if p.2 ∈ C then (0 : ℝ≥0∞) else ⊤) (x, a)) = ⊤ := by
                    simp only [iInf_eq_top]
                    intro a haU
                    have : a ∉ C := fun haC => (Set.eq_empty_iff_forall_notMem.1 hne a ⟨haU, haC⟩)
                    simp [this]
                  rw [this] at H0
                  exact absurd H0 (by simp)
                obtain ⟨b, ⟨hbU, hbC⟩, hbmin⟩ :=
                  (hsec x _ Set.inter_subset_left).exists_isMinOn hne
                    ((M.U_compact x).inter_right hC)
                refine ⟨b, ⟨hbU, fun c hc => ?_⟩, hbC⟩
                refine le_trans ?_ (le_trans H1 (iInf₂_le c hc))
                refine le_iInf₂ fun a haU => ?_
                by_cases haC : a ∈ C
                · simp only [haC, if_true]
                  exact isMinOn_iff.1 hbmin a ⟨haU, haC⟩
                · simp [haC]
            rw [e]
            exact (measurableSet_le hm0 measurable_const).inter (measurableSet_le hm1 hm)
          -- the lexicographic argmin sequence
          obtain ⟨K, hK0, hKs⟩ : ∃ K : ℕ → S → Set A,
              K 0 = (fun x => {a ∈ M.U x | ∀ b ∈ M.U x, h (x, a) ≤ h (x, b)}) ∧
              ∀ n, K (n + 1) = fun x => {a ∈ K n x | ∀ b ∈ K n x, φ n a ≤ φ n b} :=
            ⟨fun n => Nat.rec (motive := fun _ => S → Set A)
              (fun x => {a ∈ M.U x | ∀ b ∈ M.U x, h (x, a) ≤ h (x, b)})
              (fun n Kn x => {a ∈ Kn x | ∀ b ∈ Kn x, φ n a ≤ φ n b}) n, rfl, fun n => rfl⟩
          have hKall : ∀ n, (∀ x, IsCompact (K n x)) ∧ (∀ x, (K n x).Nonempty) ∧
              (∀ C : Set A, IsClosed C → MeasurableSet {x | (K n x ∩ C).Nonempty}) := by
            intro n
            induction n with
            | zero => rw [hK0]; exact hbase
            | succ n ih => rw [hKs n]; exact hstep (K n) (φ n) (hφc n) ih.1 ih.2.1 ih.2.2
          have hsub : ∀ n x, K (n + 1) x ⊆ K n x := by
            intro n x a ha; rw [hKs n] at ha; exact ha.1
          have hsubU : ∀ x, K 0 x ⊆ M.U x := by intro x a ha; rw [hK0] at ha; exact ha.1
          have hinter : ∀ x, (⋂ n, K n x).Nonempty := fun x =>
            IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => K n x)
              (fun n => hsub n x) (fun n => (hKall n).2.1 x) ((hKall 0).1 x)
              (fun n => ((hKall n).1 x).isClosed)
          choose f hf using hinter
          have huniq : ∀ x a b, a ∈ ⋂ n, K n x → b ∈ ⋂ n, K n x → a = b := by
            intro x a b ha hb
            rw [Set.mem_iInter] at ha hb
            apply hφsep
            intro n
            have ha' := ha (n + 1)
            have hb' := hb (n + 1)
            rw [hKs n] at ha' hb'
            exact le_antisymm (ha'.2 b hb'.1) (hb'.2 a ha'.1)
          have hfU : ∀ x, f x ∈ M.U x := fun x => hsubU x (Set.mem_iInter.1 (hf x) 0)
          refine ⟨⟨f, ?_, hfU⟩, fun x => ?_⟩
          · apply measurable_of_isClosed
            intro C hC
            have e : f ⁻¹' C = ⋂ n, {x | (K n x ∩ C).Nonempty} := by
              ext x
              simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_setOf_eq]
              constructor
              · intro hx n; exact ⟨f x, Set.mem_iInter.1 (hf x) n, hx⟩
              · intro H
                obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
                  (fun n => K n x ∩ C) (fun n => Set.inter_subset_inter_left _ (hsub n x)) H
                  (((hKall 0).1 x).inter_right hC) (fun n => ((hKall n).1 x).isClosed.inter hC)
                rw [Set.mem_iInter] at hb
                have : b = f x := huniq x b (f x) (Set.mem_iInter.2 fun n => (hb n).1) (hf x)
                rw [← this]; exact (hb 0).2
            rw [e]; exact MeasurableSet.iInter fun n => (hKall n).2.2 C hC
          · have h0 := Set.mem_iInter.1 (hf x) 0
            rw [hK0] at h0
            exact le_antisymm (le_iInf₂ fun b hb => h0.2 b hb) (iInf₂_le _ h0.1)
        -- probabilistic substrate
        -- (USCSEQ) sequences in U(y_k), y_k → x, have a subsequence converging in U(x)
        have huscseq : ∀ (y : ℕ → S) (a : ℕ → A) (x : S), Tendsto y atTop (𝓝 x) →
            (∀ k, a k ∈ M.U (y k)) →
            ∃ a' ∈ M.U x, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (a ∘ ψ) atTop (𝓝 a') := by
          clear * - h23
          intro y a x hy ha
          have husc : UpperSemicontinuousMulti M.U := h23.1
          have hclus : ∃ a' ∈ M.U x, MapClusterPt a' atTop a := by
            by_contra hcon
            push_neg at hcon
            have key : ∀ b ∈ M.U x, ∃ O : Set A, IsOpen O ∧ b ∈ O ∧ ∀ᶠ k in atTop, a k ∉ O := by
              intro b hb
              have h0 := hcon b hb
              rw [mapClusterPt_iff_frequently] at h0
              push_neg at h0
              obtain ⟨s, hs, hev⟩ := h0
              obtain ⟨O, hOs, hOo, hbO⟩ := mem_nhds_iff.1 hs
              exact ⟨O, hOo, hbO, hev.mono fun k hk hkO => hk (hOs hkO)⟩
            choose O hOo hbO hev using key
            obtain ⟨t, ht⟩ := (M.U_compact x).elim_nhds_subcover' O
              (fun b hb => (hOo b hb).mem_nhds (hbO b hb))
            have hG : IsOpen (⋃ b ∈ t, O (b : A) b.2) := isOpen_biUnion (fun b _ => hOo _ _)
            have h1 : ∀ᶠ k in atTop, M.U (y k) ⊆ ⋃ b ∈ t, O (b : A) b.2 :=
              hy.eventually (husc x _ hG ht)
            have h2 : ∀ᶠ k in atTop, ∀ b ∈ t, a k ∉ O (b : A) b.2 :=
              (Filter.eventually_all_finset t).2 (fun b _ => hev _ _)
            obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
            obtain ⟨b, hbt, hab⟩ := Set.mem_iUnion₂.1 (hk1 (ha k))
            exact hk2 b hbt hab
          obtain ⟨a', ha', hcl⟩ := hclus
          obtain ⟨ψ, hψ, hlim⟩ := MapClusterPt.tendsto_subseq hcl
          exact ⟨a', ha', ψ, hψ, hlim⟩
        ------------------------------------------------------------------
        -- (CORE) the vanishing-discount argument
        have hCore : ∀ (βs : ℕ → ℝ) (g : ℕ → S → ℝ) (m : ℕ → ℝ) (ρ : ℝ) (H : S → ℝ),
            (∀ n, βs n ∈ Set.Ioo (0 : ℝ) 1) → Tendsto βs atTop (𝓝 1) →
            (∀ n x, discValue M (βs n) x = ENNReal.ofReal (g n x + m n)) →
            (∀ n x, 0 ≤ g n x + m n) →
            (∀ n x, 0 ≤ g n x ∧ g n x ≤ H x) →
            Tendsto (fun n => (1 - βs n) * m n) atTop (𝓝 ρ) →
            ∃ ρs : ℝ, ∃ h : S → ℝ, Measurable h ∧ BddBelow (Set.range h) ∧ ACOI M ρs h ∧
              (∀ f : StationaryPolicy M, RealizesACOIMin M h f → IsAvgOptimal M f) ∧
              ∀ x, (optAvg M x : EReal) = (ρs : EReal) := by
          intro βs g m ρ H hβs hβ1 hV hgm0 hgH hρ
          rcases isEmpty_or_nonempty S with hSe | ⟨⟨xS⟩⟩
          · refine ⟨0, fun _ => 0, measurable_const, ⟨0, ?_⟩, fun x => isEmptyElim x,
              fun _ _ x => isEmptyElim x, fun x => isEmptyElim x⟩
            rintro _ ⟨y, rfl⟩; exact le_rfl
          -- one-step relation for the shifted values
          have hstep : ∀ n y, ∃ a ∈ M.U y, ENNReal.ofReal (M.c (y, a)) +
              ENNReal.ofReal (βs n) * ∫⁻ z, ENNReal.ofReal (g n z) ∂(M.P (y, a)) ≤
                ENNReal.ofReal ((1 - βs n) * m n + g n y) := by
            intro n y
            obtain ⟨a, ha, heq⟩ := hBell (βs n) (hβs n) y
            refine ⟨a, ha, le_of_eq ?_⟩
            have hid : ∀ u v : ℝ, 0 ≤ u → 0 ≤ u + v →
                ENNReal.ofReal (u + v) + ENNReal.ofReal (-v) = ENNReal.ofReal u + ENNReal.ofReal v := by
              intro u v hu huv
              rcases le_total 0 v with hv | hv
              · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 hv), add_zero, ENNReal.ofReal_add hu hv]
              · rw [ENNReal.ofReal_of_nonpos hv, add_zero, ← ENNReal.ofReal_add huv (neg_nonneg.2 hv)]
                congr 1; ring
            obtain ⟨hb0, hb1⟩ := hβs n
            simp only [hV n] at heq
            have hint : ∫⁻ z, ENNReal.ofReal (g n z + m n) ∂(M.P (y, a)) + ENNReal.ofReal (-m n) =
                ∫⁻ z, ENNReal.ofReal (g n z) ∂(M.P (y, a)) + ENNReal.ofReal (m n) := by
              have hc : ∀ r : ℝ≥0∞, ∫⁻ _z, r ∂(M.P (y, a)) = r := fun r => by
                rw [lintegral_const, measure_univ, mul_one]
              rw [← hc (ENNReal.ofReal (-m n)), ← hc (ENNReal.ofReal (m n)),
                ← lintegral_add_right _ measurable_const, ← lintegral_add_right _ measurable_const]
              exact lintegral_congr fun z => hid _ _ (hgH n z).1 (hgm0 n z)
            have hm1 : ENNReal.ofReal (βs n * m n) = ENNReal.ofReal (βs n) * ENNReal.ofReal (m n) :=
              ENNReal.ofReal_mul hb0.le
            have hm2 : ENNReal.ofReal (-(βs n * m n)) =
                ENNReal.ofReal (βs n) * ENNReal.ofReal (-m n) := by
              rw [← ENNReal.ofReal_mul hb0.le]; congr 1; ring
            have h1 : 0 ≤ (1 - βs n) * m n + g n y := by
              have := mul_nonneg (sub_nonneg.2 hb1.le) (hgm0 n y)
              have := mul_nonneg hb0.le (hgH n y).1
              linarith
            have h2 : 0 ≤ (1 - βs n) * m n + g n y + βs n * m n := by
              have := hgm0 n y
              linarith
            have hid2 := hid _ _ h1 h2
            have hsum : (1 - βs n) * m n + g n y + βs n * m n = g n y + m n := by ring
            rw [hsum, hm1, hm2] at hid2
            have hfin : ENNReal.ofReal (βs n) * ENNReal.ofReal (m n) ≠ ⊤ :=
              ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
            refine (ENNReal.add_left_inj hfin).1 ?_
            rw [add_assoc, ← mul_add, ← hint, mul_add, ← add_assoc, ← heq]
            exact hid2
          have hlim : ∀ x, Tendsto (fun n => (1 - βs n) * (g n x + m n)) atTop (𝓝 ρ) := by
            intro x
            have h1 : Tendsto (fun n => 1 - βs n) atTop (𝓝 0) := by
              simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hβ1
            have h2 : Tendsto (fun n => (1 - βs n) * g n x) atTop (𝓝 0) := by
              have hH : Tendsto (fun n => (1 - βs n) * H x) atTop (𝓝 0) := by
                simpa using h1.mul_const (H x)
              refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hH (fun n => ?_)
                (fun n => ?_)
              · exact mul_nonneg (sub_nonneg.2 (hβs n).2.le) (hgH n x).1
              · exact mul_le_mul_of_nonneg_left (hgH n x).2 (sub_nonneg.2 (hβs n).2.le)
            have := h2.add hρ
            simp only [zero_add] at this
            refine this.congr fun n => ?_
            ring
          have hρ0 : 0 ≤ ρ := by
            exact ge_of_tendsto (hlim xS) (Eventually.of_forall fun n =>
              mul_nonneg (sub_nonneg.2 (hβs n).2.le) (hgm0 n xS))
          -- lower bound for every policy
          have hlow : ∀ (π : Policy M) x, ENNReal.ofReal ρ ≤ avgCost M π x := by
            intro π x
            by_contra hlt
            rw [not_le] at hlt
            obtain ⟨ℓ, hℓ0, hℓa, hℓρ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
            have hℓρ' : ℓ < ρ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hℓ0).1 hℓρ
            obtain ⟨C0, hC0⟩ := hAbel π x ℓ hℓa
            have hb : ∀ n, (1 - βs n) * (g n x + m n) ≤ max ((1 - βs n) * C0 + ℓ) 0 := by
              intro n
              have h1 : ENNReal.ofReal (1 - βs n) * discValue M (βs n) x ≤
                  ENNReal.ofReal (1 - βs n) * discCost M π (βs n) x :=
                by gcongr; exact iInf_le (fun π => discCost M π (βs n) x) π
              rw [hV n x, ← ENNReal.ofReal_mul (sub_nonneg.2 (hβs n).2.le)] at h1
              rcases (ENNReal.ofReal_le_ofReal_iff').1 (h1.trans (hC0 _ (hβs n))) with h | h
              · exact h.trans (le_max_left _ _)
              · exact h.trans (le_max_right _ _)
            have hr : Tendsto (fun n => max ((1 - βs n) * C0 + ℓ) 0) atTop (𝓝 (max ℓ 0)) := by
              have h1 : Tendsto (fun n => 1 - βs n) atTop (𝓝 0) := by
                simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hβ1
              have := (h1.mul_const C0).add_const ℓ
              simp only [zero_mul, zero_add] at this
              exact this.max tendsto_const_nhds
            have := le_of_tendsto_of_tendsto' (hlim x) hr hb
            rw [max_eq_left hℓ0] at this
            linarith
          -- the lsc envelope
          obtain ⟨G, hG⟩ : ∃ G : ℕ → S → ℝ≥0∞, ∀ K y, G K y = ⨅ n, ENNReal.ofReal (g (n + K) y) :=
            ⟨fun K y => ⨅ n, ENNReal.ofReal (g (n + K) y), fun _ _ => rfl⟩
          obtain ⟨Gl, hGl⟩ : ∃ Gl : ℕ → S → ℝ≥0∞, ∀ K y, Gl K y = Filter.liminf (G K) (𝓝 y) :=
            ⟨fun K y => Filter.liminf (G K) (𝓝 y), fun _ _ => rfl⟩
          obtain ⟨hE, hhE⟩ : ∃ hE : S → ℝ≥0∞, ∀ y, hE y = ⨆ K, Gl K y :=
            ⟨fun y => ⨆ K, Gl K y, fun _ => rfl⟩
          obtain ⟨F, hF⟩ : ∃ F : S × A → ℝ≥0∞, ∀ p,
              F p = ENNReal.ofReal (M.c p) + ∫⁻ z, hE z ∂(M.P p) :=
            ⟨fun p => ENNReal.ofReal (M.c p) + ∫⁻ z, hE z ∂(M.P p), fun _ => rfl⟩
          have hGl_lsc : ∀ K, LowerSemicontinuous (Gl K) := by
            intro K y0 t ht
            rw [hGl] at ht
            obtain ⟨t', htt', ht'⟩ := exists_between ht
            have hev : ∀ᶠ y' in 𝓝 y0, t' < G K y' := Filter.eventually_lt_of_lt_liminf ht'
            filter_upwards [hev.eventually_nhds] with y hy
            rw [hGl]
            exact htt'.trans_le (Filter.le_liminf_of_le (h := hy.mono fun _ h => h.le))
          have hGl_le : ∀ K n, K ≤ n → ∀ y, Gl K y ≤ ENNReal.ofReal (g n y) := by
            intro K n hKn y
            rw [hGl]
            refine (Filter.liminf_le_of_frequently_le'
              (Filter.frequently_iff.mpr fun hU => ⟨y, mem_of_mem_nhds hU, le_rfl⟩)).trans ?_
            rw [hG]
            refine (iInf_le _ (n - K)).trans_eq ?_
            rw [Nat.sub_add_cancel hKn]
          have hGl_mono : ∀ K K', K ≤ K' → ∀ y, Gl K y ≤ Gl K' y := by
            intro K K' hK y
            have hGG : ∀ z, G K z ≤ G K' z := by
              intro z
              rw [hG, hG]
              refine le_iInf fun n => (iInf_le _ (n + (K' - K))).trans_eq ?_
              rw [show n + (K' - K) + K = n + K' by omega]
            rw [hGl, hGl]
            exact Filter.liminf_le_liminf (Filter.Eventually.of_forall hGG)
          have hE_lsc : LowerSemicontinuous hE := by
            have : hE = fun y => ⨆ K, Gl K y := funext hhE
            rw [this]
            exact lowerSemicontinuous_iSup hGl_lsc
          have hE_le : ∀ y, hE y ≤ ENNReal.ofReal (H y) := by
            intro y
            rw [hhE]
            exact iSup_le fun K => (hGl_le K K le_rfl y).trans (ENNReal.ofReal_le_ofReal (hgH K y).2)
          have hE_fin : ∀ y, hE y < ⊤ := fun y => (hE_le y).trans_lt ENNReal.ofReal_lt_top
          have hE_meas : Measurable hE := hE_lsc.measurable
          have hF_lsc : LowerSemicontinuousOn F (graphK M) := by
            have hc : LowerSemicontinuousOn (fun p => ENNReal.ofReal (M.c p)) (graphK M) :=
              ENNReal.continuous_ofReal.comp_lowerSemicontinuousOn h23.2.1
                (fun a b hab => ENNReal.ofReal_le_ofReal hab)
            have hfun : F = fun p => ENNReal.ofReal (M.c p) + ∫⁻ z, hE z ∂(M.P p) := funext hF
            rw [hfun]
            exact hc.add (hLint hE hE_lsc)
          -- approximating sequences for the envelope
          have happrox : ∀ x (t : ℝ≥0∞), hE x < t → ∃ n : ℕ → ℕ, ∃ y : ℕ → S,
              Tendsto n atTop atTop ∧ Tendsto y atTop (𝓝 x) ∧
              ∀ k, ENNReal.ofReal (g (n k) (y k)) < t := by
            intro x t ht
            obtain ⟨s, hs⟩ := (𝓝 x).exists_antitone_basis
            have hk : ∀ k, ∃ y ∈ s k, ∃ n, ENNReal.ofReal (g (n + k) y) < t := by
              intro k
              have h1 : Filter.liminf (G k) (𝓝 x) < t := by
                rw [← hGl]
                exact (le_iSup (fun K => Gl K x) k).trans_lt (hhE x ▸ ht)
              have hfr : ∃ᶠ y' in 𝓝 x, G k y' < t := Filter.frequently_lt_of_liminf_lt (h := h1)
              obtain ⟨y', hy'G, hy's⟩ := (hfr.and_eventually (hs.mem k)).exists
              rw [hG] at hy'G
              obtain ⟨n, hn⟩ := iInf_lt_iff.mp hy'G
              exact ⟨y', hy's, n, hn⟩
            choose y hys n hn using hk
            refine ⟨fun k => n k + k, y, ?_, hs.tendsto hys, fun k => hn k⟩
            exact tendsto_atTop_mono (fun k => Nat.le_add_left k (n k)) tendsto_id
          -- Fatou with moving measures: integrals of the envelope pieces
          have hiSup : ∀ p, F p = ⨆ K, (ENNReal.ofReal (M.c p) + ∫⁻ z, Gl K z ∂(M.P p)) := by
            intro p
            rw [hF, ← ENNReal.add_iSup]
            congr 1
            have : hE = fun y => ⨆ K, Gl K y := funext hhE
            rw [this, lintegral_iSup (fun K => (hGl_lsc K).measurable)
              (fun K K' h y => hGl_mono K K' h y)]
          -- the key inequality
          have hkey : ∀ x (t : ℝ≥0∞), hE x < t → ∃ a ∈ M.U x, F (x, a) ≤ ENNReal.ofReal ρ + t := by
            intro x t ht
            clear hlow hρ0 hlim hgH hgm0 hV hBell hBellLE hAbel hAvgUB hsel hE_lsc hE_meas hF_lsc hGl_mono
            obtain ⟨n, y, hn, hy, hgt⟩ := happrox x t ht
            choose a ha hle using fun k => hstep (n k) (y k)
            obtain ⟨a', ha', ψ, hψ, hψa⟩ := huscseq y a x hy ha
            refine ⟨a', ha', ?_⟩
            have hnψ : Tendsto (fun j => n (ψ j)) atTop atTop := hn.comp hψ.tendsto_atTop
            have hpair : Tendsto (fun j => (y (ψ j), a (ψ j))) atTop (𝓝[graphK M] (x, a')) := by
              refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j => ha (ψ j)⟩
              exact (hy.comp hψ.tendsto_atTop).prodMk_nhds hψa
            have hc : LowerSemicontinuousOn (fun p => ENNReal.ofReal (M.c p)) (graphK M) :=
              ENNReal.continuous_ofReal.comp_lowerSemicontinuousOn h23.2.1
                (fun a b hab => ENNReal.ofReal_le_ofReal hab)
            have hRHS : Tendsto (fun j => ENNReal.ofReal ((1 - βs (n (ψ j))) * m (n (ψ j))) + t) atTop
                (𝓝 (ENNReal.ofReal ρ + t)) :=
              ((ENNReal.continuous_ofReal.tendsto ρ).comp (hρ.comp hnψ)).add tendsto_const_nhds
            have hβt : Tendsto (fun j => ENNReal.ofReal (βs (n (ψ j)))) atTop (𝓝 1) := by
              have := (ENNReal.continuous_ofReal.tendsto 1).comp (hβ1.comp hnψ)
              rwa [ENNReal.ofReal_one] at this
            rw [hiSup]
            refine iSup_le fun K => ?_
            have hL : LowerSemicontinuousOn
                (fun p => ENNReal.ofReal (M.c p) + ∫⁻ z, Gl K z ∂(M.P p)) (graphK M) :=
              hc.add (hLint (Gl K) (hGl_lsc K))
            by_contra hcon
            rw [not_le] at hcon
            obtain ⟨s, hs1, hs2⟩ := exists_between hcon
            have hev : ∀ᶠ j in atTop, s < ENNReal.ofReal (M.c (y (ψ j), a (ψ j))) +
                ∫⁻ z, Gl K z ∂(M.P (y (ψ j), a (ψ j))) :=
              hpair.eventually (hL (x, a') ha' s hs2)
            have hK : ∀ᶠ j in atTop, K ≤ n (ψ j) := hnψ.eventually_ge_atTop K
            have hle' : ∀ᶠ j in atTop, ENNReal.ofReal (βs (n (ψ j))) * s ≤
                ENNReal.ofReal ((1 - βs (n (ψ j))) * m (n (ψ j))) + t := by
              filter_upwards [hev, hK] with j hj hKj
              set k := ψ j
              have hb1 : ENNReal.ofReal (βs (n k)) ≤ 1 := ENNReal.ofReal_le_one.2 (hβs (n k)).2.le
              calc ENNReal.ofReal (βs (n k)) * s
                  ≤ ENNReal.ofReal (βs (n k)) * (ENNReal.ofReal (M.c (y k, a k)) +
                      ∫⁻ z, Gl K z ∂(M.P (y k, a k))) := by gcongr
                _ = ENNReal.ofReal (βs (n k)) * ENNReal.ofReal (M.c (y k, a k)) +
                      ENNReal.ofReal (βs (n k)) * ∫⁻ z, Gl K z ∂(M.P (y k, a k)) := mul_add _ _ _
                _ ≤ ENNReal.ofReal (M.c (y k, a k)) +
                      ENNReal.ofReal (βs (n k)) * ∫⁻ z, ENNReal.ofReal (g (n k) z) ∂(M.P (y k, a k)) := by
                  gcongr
                  · exact mul_le_of_le_one_left zero_le hb1
                  · exact hGl_le K (n k) hKj _
                _ ≤ ENNReal.ofReal ((1 - βs (n k)) * m (n k) + g (n k) (y k)) := hle k
                _ ≤ ENNReal.ofReal ((1 - βs (n k)) * m (n k)) + ENNReal.ofReal (g (n k) (y k)) :=
                  ENNReal.ofReal_add_le
                _ ≤ ENNReal.ofReal ((1 - βs (n k)) * m (n k)) + t := by
                  gcongr; exact (hgt k).le
            have hLHS : Tendsto (fun j => ENNReal.ofReal (βs (n (ψ j))) * s) atTop (𝓝 (1 * s)) :=
              ENNReal.Tendsto.mul_const hβt (Or.inl one_ne_zero)
            rw [one_mul] at hLHS
            exact absurd (le_of_tendsto_of_tendsto hLHS hRHS hle') (not_le.2 hs1)
          obtain ⟨f0, hf0⟩ := hsel F hF_lsc
          have hf0le : ∀ x, F (x, f0.1 x) ≤ ENNReal.ofReal ρ + hE x := by
            intro x
            refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
            have ht : hE x < hE x + ε := ENNReal.lt_add_right (hE_fin x).ne (by exact_mod_cast hε.ne')
            obtain ⟨a, ha, hFa⟩ := hkey x _ ht
            calc F (x, f0.1 x) ≤ F (x, a) := by rw [hf0 x]; exact iInf₂_le a ha
              _ ≤ _ := hFa
              _ = _ := by rw [add_assoc]
          -- identification of acoiTerm
          have hterm : ∀ x, ∀ a ∈ M.U x,
              acoiTerm M (fun y => (hE y).toReal) x a = ((F (x, a) : ℝ≥0∞) : EReal) := by
            intro x a ha
            unfold acoiTerm extIntegral
            have h1 : ∀ y, (((hE y).toReal : ℝ) : EReal).toENNReal = hE y := fun y => by
              rw [EReal.real_coe_toENNReal, ENNReal.ofReal_toReal (hE_fin y).ne]
            have h2 : ∀ y, (-(((hE y).toReal : ℝ) : EReal)).toENNReal = 0 := fun y =>
              EReal.toENNReal_of_nonpos (EReal.neg_le_zero.mpr (EReal.coe_nonneg.mpr ENNReal.toReal_nonneg))
            simp only [h1, h2, lintegral_zero, EReal.coe_ennreal_zero, sub_zero]
            rw [hF, EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left (M.c_nonneg x a ha)]
          have hrhs : ∀ x, (((ρ + (hE x).toReal : ℝ)) : EReal) =
              ((ENNReal.ofReal ρ + hE x : ℝ≥0∞) : EReal) := by
            intro x
            rw [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left hρ0,
              ← EReal.coe_ennreal_toReal (hE_fin x).ne, EReal.coe_add]
          have hopt_le : ∀ x, optAvg M x ≤ ENNReal.ofReal ρ := by
            intro x
            refine (iInf_le (fun π => avgCost M π x) f0.toPolicy).trans ?_
            exact hAvgUB f0 hE ρ hE_meas hE_fin (fun y => by rw [← hF]; exact hf0le y) x
          have hupper : ∀ x, ENNReal.ofReal ρ ≤ optAvg M x := fun x => le_iInf fun π => hlow π x
          refine ⟨ρ, fun y => (hE y).toReal, ENNReal.measurable_toReal.comp hE_meas, ⟨0, ?_⟩, ?_, ?_, ?_⟩
          · rintro _ ⟨y, rfl⟩; exact ENNReal.toReal_nonneg
          · intro x
            refine ⟨f0.1 x, f0.2.2 x, fun a' ha' => ?_, ?_⟩
            · rw [hterm x _ (f0.2.2 x), hterm x a' ha']
              exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (by rw [hf0 x]; exact iInf₂_le a' ha')
            · rw [hterm x _ (f0.2.2 x), hrhs x]
              exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (hf0le x)
          · intro f hf x
            have hfle : ∀ y, ENNReal.ofReal (M.c (y, f.1 y)) + ∫⁻ z, hE z ∂(M.P (y, f.1 y)) ≤
                ENNReal.ofReal ρ + hE y := by
              intro y
              have h1 := hf y (f0.1 y) (f0.2.2 y)
              rw [hterm y _ (f.2.2 y), hterm y _ (f0.2.2 y)] at h1
              rw [← hF]
              exact (EReal.coe_ennreal_le_coe_ennreal_iff.1 h1).trans (hf0le y)
            exact le_antisymm ((hAvgUB f hE ρ hE_meas hE_fin hfle x).trans (hupper x))
              (iInf_le (fun π => avgCost M π x) f.toPolicy)
          · intro x
            rw [le_antisymm (hopt_le x) (hupper x), EReal.coe_ennreal_ofReal, max_eq_left hρ0]
        ------------------------------------------------------------------
        rcases hA with ⟨h68, -⟩ | ⟨h69, h610, -⟩
        · -- Assumption 6.8
          clear hAbel
          obtain ⟨x₀, b, Mc, βs, hbm, hb0, hMc, hβs, -, hβ1, hrel, hbint⟩ := h68
          have hfin : ∀ n x, discValue M (βs n) x₀ ≠ ⊤ ∧ discValue M (βs n) x ≠ ⊤ ∧
              -Mc ≤ (discValue M (βs n) x).toReal - (discValue M (βs n) x₀).toReal ∧
              (discValue M (βs n) x).toReal - (discValue M (βs n) x₀).toReal ≤ b x := by
            intro n x
            obtain ⟨h1, h2⟩ := hrel n x
            unfold hRelB at h1 h2
            have hx0 : discValue M (βs n) x₀ ≠ ⊤ := by
              intro htop
              rw [htop, EReal.coe_ennreal_top, EReal.sub_top] at h1
              exact absurd h1 (not_le.2 (EReal.bot_lt_coe _))
            have hx : discValue M (βs n) x ≠ ⊤ := by
              intro htop
              rw [htop, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hx0, EReal.top_sub_coe] at h2
              exact absurd h2 (not_le.2 (EReal.coe_lt_top _))
            rw [← EReal.coe_ennreal_toReal hx0, ← EReal.coe_ennreal_toReal hx, ← EReal.coe_sub] at h1 h2
            exact ⟨hx0, hx, EReal.coe_le_coe_iff.1 h1, EReal.coe_le_coe_iff.1 h2⟩
          obtain ⟨a₀, ha₀⟩ := M.U_nonempty x₀
          set B := ∫⁻ y, ENNReal.ofReal (b y) ∂(M.P (x₀, a₀)) with hBdef
          have hBfin : B ≠ ⊤ := (hbint x₀ a₀ ha₀).ne
          have hc0 : 0 ≤ M.c (x₀, a₀) := M.c_nonneg x₀ a₀ ha₀
          have hbound : ∀ n, (1 - βs n) * (discValue M (βs n) x₀).toReal ≤ M.c (x₀, a₀) + B.toReal := by
            intro n
            have hβ := hβs n
            have hx0 := (hfin n x₀).1
            have hle : ∀ y, discValue M (βs n) y ≤ discValue M (βs n) x₀ + ENNReal.ofReal (b y) := by
              intro y
              obtain ⟨-, hy, -, h2⟩ := hfin n y
              rw [← ENNReal.ofReal_toReal hy, ← ENNReal.ofReal_toReal hx0,
                ← ENNReal.ofReal_add ENNReal.toReal_nonneg (hb0 y)]
              exact ENNReal.ofReal_le_ofReal (by linarith)
            have hint : ∫⁻ y, discValue M (βs n) y ∂(M.P (x₀, a₀)) ≤ discValue M (βs n) x₀ + B := by
              calc ∫⁻ y, discValue M (βs n) y ∂(M.P (x₀, a₀))
                  ≤ ∫⁻ y, discValue M (βs n) x₀ + ENNReal.ofReal (b y) ∂(M.P (x₀, a₀)) :=
                    lintegral_mono hle
                _ = discValue M (βs n) x₀ + B := by
                    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
            have h1 := (hBellLE (βs n) hβ x₀ a₀ ha₀).trans
              (add_le_add_right (mul_le_mul_right hint _) _)
            have hR : ENNReal.ofReal (M.c (x₀, a₀)) + ENNReal.ofReal (βs n) *
                (discValue M (βs n) x₀ + B) ≠ ⊤ :=
              ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
                ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hx0, hBfin⟩)⟩
            have h2 := ENNReal.toReal_mono hR h1
            rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
                (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hx0, hBfin⟩)),
              ENNReal.toReal_mul, ENNReal.toReal_add hx0 hBfin, ENNReal.toReal_ofReal hc0,
              ENNReal.toReal_ofReal hβ.1.le] at h2
            have hB0 : 0 ≤ B.toReal := ENNReal.toReal_nonneg
            have : βs n * B.toReal ≤ B.toReal := mul_le_of_le_one_left hB0 hβ.2.le
            nlinarith
          obtain ⟨ρ, -, φ, hφ, hφlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc (-Mc)
              (M.c (x₀, a₀) + B.toReal))
            (x := fun n => (1 - βs n) * ((discValue M (βs n) x₀).toReal - Mc)) (by
              intro n
              have hβ := hβs n
              have h0 : 0 ≤ (discValue M (βs n) x₀).toReal := ENNReal.toReal_nonneg
              have hb := hbound n
              have h3 : (1 - βs n) * Mc ≤ Mc := mul_le_of_le_one_left hMc (by linarith [hβ.1])
              have h4 : 0 ≤ (1 - βs n) * (discValue M (βs n) x₀).toReal :=
                mul_nonneg (by linarith [hβ.2]) h0
              have h5 : 0 ≤ (1 - βs n) * Mc := mul_nonneg (by linarith [hβ.2]) hMc
              constructor <;> linarith [mul_sub (1 - βs n) (discValue M (βs n) x₀).toReal Mc])
          refine hCore (βs ∘ φ)
            (fun n x => (discValue M (βs (φ n)) x).toReal - (discValue M (βs (φ n)) x₀).toReal + Mc)
            (fun n => (discValue M (βs (φ n)) x₀).toReal - Mc) ρ (fun x => b x + Mc)
            (fun n => hβs (φ n)) (hβ1.comp hφ.tendsto_atTop) ?_ ?_ ?_ hφlim
          · intro n x
            simp only [Function.comp]
            rw [show (discValue M (βs (φ n)) x).toReal - (discValue M (βs (φ n)) x₀).toReal + Mc +
                ((discValue M (βs (φ n)) x₀).toReal - Mc) = (discValue M (βs (φ n)) x).toReal by ring,
              ENNReal.ofReal_toReal (hfin (φ n) x).2.1]
          · intro n x
            rw [show (discValue M (βs (φ n)) x).toReal - (discValue M (βs (φ n)) x₀).toReal + Mc +
                ((discValue M (βs (φ n)) x₀).toReal - Mc) = (discValue M (βs (φ n)) x).toReal by ring]
            exact ENNReal.toReal_nonneg
          · intro n x
            obtain ⟨-, -, h1, h2⟩ := hfin (φ n) x
            constructor <;> linarith
        · -- Assumptions 6.9, 6.10
          clear hBellLE
          obtain ⟨π, xh, hπ⟩ := h69
          obtain ⟨β', hβ', h610⟩ := h610
          set ℓ : ℝ := (avgCost M π xh).toReal + 1 with hℓ
          have hℓlt : avgCost M π xh < ENNReal.ofReal ℓ := by
            rw [← ENNReal.ofReal_toReal hπ.ne]
            exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := avgCost M π xh)])).2
              (by linarith)
          obtain ⟨C0, hC0⟩ := hAbel π xh ℓ hℓlt
          have hℓ0 : 0 < ℓ := by linarith [ENNReal.toReal_nonneg (a := avgCost M π xh)]
          set βs : ℕ → ℝ := fun n => 1 - (1 - β') / ((n : ℝ) + 2) with hβsdef
          have hβIoo : ∀ n, βs n ∈ Set.Ioo β' 1 := by
            intro n
            have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
            have hp : 0 < 1 - β' := by linarith [hβ'.2]
            have h1 : 0 < (1 - β') / ((n : ℝ) + 2) := div_pos hp (by linarith)
            have h2 : (1 - β') / ((n : ℝ) + 2) < 1 - β' := div_lt_self hp hn
            simp only [hβsdef, Set.mem_Ioo]
            constructor <;> linarith
          have hβs : ∀ n, βs n ∈ Set.Ioo (0 : ℝ) 1 := fun n =>
            ⟨hβ'.1.trans (hβIoo n).1, (hβIoo n).2⟩
          have hβ1 : Tendsto βs atTop (𝓝 1) := by
            have : Tendsto (fun n : ℕ => (1 - β') / ((n : ℝ) + 2)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
          -- finiteness at xh and of the infimum
          have hdc : ∀ n, discCost M π (βs n) xh ≠ ⊤ := by
            intro n htop
            have h := hC0 (βs n) (hβs n)
            rw [htop, ENNReal.mul_top (by
              rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith [(hβs n).2])] at h
            exact ENNReal.ofReal_ne_top (top_le_iff.1 h)
          have hVxh : ∀ n, discValue M (βs n) xh ≤ discCost M π (βs n) xh := fun n =>
            iInf_le (fun π => discCost M π (βs n) xh) π
          set I : ℕ → ℝ≥0∞ := fun n => ⨅ y, discValue M (βs n) y with hIdef
          have hIle : ∀ n y, I n ≤ discValue M (βs n) y := fun n y => iInf_le _ y
          have hIfin : ∀ n, I n ≠ ⊤ := fun n =>
            ne_top_of_le_ne_top (hdc n) ((hIle n xh).trans (hVxh n))
          have hVfin : ∀ n x, discValue M (βs n) x ≠ ⊤ := by
            intro n x htop
            have h1 : hLowRel M (βs n) x ≤ ⨆ β ∈ Set.Ioo β' 1, hLowRel M β x :=
              le_iSup₂ (f := fun β _ => hLowRel M β x) (βs n) (hβIoo n)
            unfold hLowRel at h1
            rw [htop, EReal.coe_ennreal_top] at h1
            change (⊤ : EReal) - ((I n : ℝ≥0∞) : EReal) ≤ _ at h1
            rw [← EReal.coe_ennreal_toReal (hIfin n), EReal.top_sub_coe] at h1
            exact absurd (h610 x) (not_lt.2 h1)
          -- the bound H
          have hgH : ∀ n x, 0 ≤ (discValue M (βs n) x).toReal - (I n).toReal ∧
              (discValue M (βs n) x).toReal - (I n).toReal ≤
                (⨆ β ∈ Set.Ioo β' 1, hLowRel M β x).toReal := by
            intro n x
            have h0 : (I n).toReal ≤ (discValue M (βs n) x).toReal :=
              ENNReal.toReal_mono (hVfin n x) (hIle n x)
            refine ⟨by linarith, ?_⟩
            have h1 : hLowRel M (βs n) x ≤ ⨆ β ∈ Set.Ioo β' 1, hLowRel M β x :=
              le_iSup₂ (f := fun β _ => hLowRel M β x) (βs n) (hβIoo n)
            have heq : hLowRel M (βs n) x =
                (((discValue M (βs n) x).toReal - (I n).toReal : ℝ) : EReal) := by
              unfold hLowRel
              change ((discValue M (βs n) x : ℝ≥0∞) : EReal) - ((I n : ℝ≥0∞) : EReal) = _
              rw [← EReal.coe_ennreal_toReal (hIfin n), ← EReal.coe_ennreal_toReal (hVfin n x),
                ← EReal.coe_sub]
            rw [heq] at h1
            have := EReal.toReal_le_toReal h1 (EReal.coe_ne_bot _) (h610 x).ne
            rwa [EReal.toReal_coe] at this
          -- boundedness of (1 - β) m
          have hbd : ∀ n, (1 - βs n) * (I n).toReal ∈ Set.Icc (0 : ℝ) (|C0| + ℓ) := by
            intro n
            have hβ := hβs n
            have hp : 0 ≤ 1 - βs n := by linarith [hβ.2]
            have hm0 : 0 ≤ (I n).toReal := ENNReal.toReal_nonneg
            refine ⟨mul_nonneg hp hm0, ?_⟩
            have h1 : (I n).toReal ≤ (discCost M π (βs n) xh).toReal :=
              ENNReal.toReal_mono (hdc n) ((hIle n xh).trans (hVxh n))
            have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hC0 (βs n) hβ)
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal'] at h2
            have h3 : (1 - βs n) * (I n).toReal ≤ (1 - βs n) * (discCost M π (βs n) xh).toReal :=
              mul_le_mul_of_nonneg_left h1 hp
            have h4 : (1 - βs n) * C0 ≤ |C0| := by
              calc (1 - βs n) * C0 ≤ (1 - βs n) * |C0| := mul_le_mul_of_nonneg_left (le_abs_self C0) hp
                _ ≤ |C0| := mul_le_of_le_one_left (abs_nonneg C0) (by linarith [hβ.1])
            have h5 : max ((1 - βs n) * C0 + ℓ) 0 ≤ |C0| + ℓ :=
              max_le (by linarith) (by linarith [abs_nonneg C0])
            linarith
          obtain ⟨ρ, -, φ, hφ, hφlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc (0 : ℝ)
              (|C0| + ℓ)) hbd
          refine hCore (βs ∘ φ)
            (fun n x => (discValue M (βs (φ n)) x).toReal - (I (φ n)).toReal)
            (fun n => (I (φ n)).toReal) ρ (fun x => (⨆ β ∈ Set.Ioo β' 1, hLowRel M β x).toReal)
            (fun n => hβs (φ n)) (hβ1.comp hφ.tendsto_atTop) ?_ ?_ (fun n x => hgH (φ n) x) hφlim
          · intro n x
            simp only [Function.comp, sub_add_cancel]
            exact (ENNReal.ofReal_toReal (hVfin (φ n) x)).symm
          · intro n x
            simp only [sub_add_cancel]
            exact ENNReal.toReal_nonneg
