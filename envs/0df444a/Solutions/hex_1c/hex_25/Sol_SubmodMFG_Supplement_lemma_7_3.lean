-- Prove2me | solution 1 for SubmodMFG.Supplement.lemma_7_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:50:05.534125+00:00
-- url     : https://prove2.me/submissions/37254550-aad5-4ee4-9a70-8d876509bc59

import Mathlib
import Definitions.hex_f3.hex_1a.Def_SubmodMFG_Supplement_SubProb
import Definitions.hex_e1.hex_9c.Def_RepairSched_UsualConditions
import Definitions.hex_87.hex_f0.Def_SubmodMFG_Supplement_Processes
import Definitions.hex_b0.hex_92.Def_SubmodMFG_Supplement_StoppingMFG

open MeasureTheory

open SubmodMFG
open SubmodMFG.Supplement

/-- **Lemma 7.3** — the projection `τ ↦ pτ` of (7.2) is well defined, `pτ ∈ L`.
Dianetti, Ferrari, Fischer, Nendel, *A Unifying Framework for Submodular Mean Field Games*,
arXiv:2201.07850v1, §7.2, Lemma 7.3, p.30: "The map p: E → L as in (7.2) is well defined; i.e.,
pτ ∈ L for any τ ∈ E." Here (7.2), p.29: "(pτ)_t(A) := P[ψ(X_t) ∈ A, t < τ | 𝓕^B_t], for all
A ∈ B(ℝ) and t ∈ [0, T]".

**Formalization Note.** Standing assumptions of §7.1 (`StopModel.Standing`) and Assumption 7.2.
"Well defined" is: the conditional sub-distributions (7.2) admit an `M≤1(ℝ)`-valued
`𝔽^B`-progressively measurable version, and every such version lies in `L` (it is `≤_L µ^ψ`). -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] {d₁ d₂ : ℕ} (M : StopModel Ω d₁ d₂)
    (hM : M.Standing) (h72 : M.Assumption72) :
    ∀ τ : M.StopTime,
      (∃ m : ℝ → Ω → SubProb, m ∈ M.Lpr ∧ M.IsCondProj (fun t => {ω | t < τ.1 ω}) m) ∧
      ∀ m : ℝ → Ω → SubProb, m ∈ M.Lpr → M.IsCondProj (fun t => {ω | t < τ.1 ω}) m →
        m ∈ M.Lset := by
          intro τ
          obtain ⟨hprob, ⟨hRC, hnull⟩, hT, -, -, hZ, hB, -, hindep, -, -, hψ⟩ := hM
          have hZc := h72.Z_cont
          have hBc := h72.B_cont
          have hBF : ∀ r ∈ Set.Icc (0:ℝ) M.T, Measurable[M.F r] (M.B r) := by
            intro r hr
            have := hB r hr
            exact this.comp (measurable_const.prodMk measurable_id) (f := fun ω => ((⟨r, hr.1, le_rfl⟩ : Set.Icc (0:ℝ) r), ω))
          have hZF : ∀ r ∈ Set.Icc (0:ℝ) M.T, Measurable[M.F r] (M.Z r) := by
            intro r hr
            have := hZ r hr
            exact this.comp (measurable_const.prodMk measurable_id) (f := fun ω => ((⟨r, hr.1, le_rfl⟩ : Set.Icc (0:ℝ) r), ω))
          have hBm : ∀ r ∈ Set.Icc (0:ℝ) M.T, Measurable (M.B r) := fun r hr => (hBF r hr).mono (M.F.le r) le_rfl
          have hZm : ∀ r ∈ Set.Icc (0:ℝ) M.T, Measurable (M.Z r) := fun r hr => (hZF r hr).mono (M.F.le r) le_rfl
          have hτm : Measurable τ.1 := by
            refine measurable_of_Iic fun x => ?_
            exact M.F.le x _ (τ.2.2 x)
          have hnullF : nullSigma M.P ≤ M.F 0 := MeasurableSpace.generateFrom_le fun N hN => hnull N hN
          have hFB_F : ∀ s ∈ Set.Icc (0:ℝ) M.T, M.FB s ≤ M.F s := by
            intro s hs
            have h1 : M.FB s ≤ ⨅ u ∈ Set.Ioi s, M.F u := by
              refine le_iInf₂ fun u hu => ?_
              refine (iInf₂_le u hu).trans (sup_le (iSup₂_le fun r hr => ?_) (hnullF.trans (M.F.mono (hs.1.trans (le_of_lt hu)))))
              have hr' : r ∈ Set.Icc (0:ℝ) M.T := ⟨hr.1, hr.2.trans (min_le_right _ _)⟩
              exact ((hBF r hr').comap_le).trans (M.F.mono (hr.2.trans (min_le_left _ _)))
            refine h1.trans ?_
            have := hRC.RC s
            rw [MeasureTheory.Filtration.rightCont_apply, if_pos (inferInstance : (nhdsWithin s (Set.Ioi s)).NeBot)] at this
            exact this
          have hFB_le : ∀ s ∈ Set.Icc (0:ℝ) M.T, M.FB s ≤ ‹MeasurableSpace Ω› := fun s hs => (hFB_F s hs).trans (M.F.le s)
          have hBFB : ∀ t ∈ Set.Icc (0:ℝ) M.T, ∀ r ∈ Set.Icc (0:ℝ) t, Measurable[M.FB t] (M.B r) := by
            intro t ht r hr
            refine Measurable.of_comap_le ?_
            refine le_iInf₂ fun u hu => le_sup_of_le_left ?_
            exact le_iSup₂_of_le (f := fun r _ => MeasurableSpace.comap (M.B r) inferInstance) r ⟨hr.1, le_min (hr.2.trans (le_of_lt hu)) (hr.2.trans ht.2)⟩ le_rfl
          have hEm : ∀ s ∈ Set.Icc (0:ℝ) M.T, ∀ A : Set ℝ, MeasurableSet A →
              MeasurableSet ({ω | M.ψ (M.X s ω) ∈ A} ∩ {ω | s < τ.1 ω}) := by
            intro s hs A hA
            exact ((hψ.measurable.comp ((hZm s hs).prodMk (hBm s hs))) hA).inter (measurableSet_lt measurable_const hτm)
          refine ⟨?_, ?_⟩
          swap
          · intro m hm hcp
            refine ⟨hm, ?_⟩
            refine ae_restrict_of_forall_mem measurableSet_Icc fun t ht y => ?_
            have h1 := hcp t ht (Set.Ioi y) measurableSet_Ioi
            refine h1.trans_le ?_
            refine condExp_mono ?_ ?_ ?_
            · exact (integrable_const (1:ℝ)).indicator (hEm t ht _ measurableSet_Ioi)
            · exact (integrable_const (1:ℝ)).indicator ((hψ.measurable.comp ((hZm t ht).prodMk (hBm t ht))) measurableSet_Ioi)
            · refine Filter.Eventually.of_forall fun ω => ?_
              refine Set.indicator_le_indicator_of_subset Set.inter_subset_left (fun _ => zero_le_one) ω
          let cl : ℝ → ℝ := fun r => max 0 (min r M.T)
          have hcl : ∀ r, cl r ∈ Set.Icc (0:ℝ) M.T := fun r => ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
          have hcl_id : ∀ r ∈ Set.Icc (0:ℝ) M.T, cl r = r := fun r hr => by
            simp only [cl]; rw [min_eq_left hr.2, max_eq_right hr.1]
          have hcl_cont : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
          let qn : ℝ → ℕ → ℚ := fun r n => ((⌊r * (n+1)⌋ : ℤ) : ℚ) / ((n:ℚ) + 1)
          have hqn : ∀ r, Filter.Tendsto (fun n => ((qn r n : ℚ) : ℝ)) Filter.atTop (nhds r) := by
            intro r
            have hc : ∀ n : ℕ, ((qn r n : ℚ) : ℝ) = (⌊r * (n+1)⌋ : ℝ) / ((n:ℝ)+1) := fun n => by simp [qn]
            have h1 : Filter.Tendsto (fun n : ℕ => r - 1 / ((n:ℝ) + 1)) Filter.atTop (nhds r) := by
              have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
              simpa using (tendsto_const_nhds (x := r)).sub h0
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_) (fun n => ?_)
            · have hn : (0:ℝ) < n+1 := by positivity
              rw [hc, le_div_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne']
              linarith [Int.lt_floor_add_one (r*(n+1))]
            · have hn : (0:ℝ) < n+1 := by positivity
              rw [hc, div_le_iff₀ hn]; exact Int.floor_le _
          have hqcl : ∀ r ∈ Set.Icc (0:ℝ) M.T, Filter.Tendsto (fun n => cl (qn r n)) Filter.atTop (nhdsWithin r (Set.Icc 0 M.T)) := by
            intro r hr
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n => hcl _⟩
            have := (hcl_cont.tendsto r).comp (hqn r)
            rwa [hcl_id r hr] at this
          let Bp : Ω → ℚ → (Fin d₂ → ℝ) := fun ω q => M.B (cl q) ω
          let Wp : Ω → ℚ → ℝ := fun ω q => M.ψ (M.X (cl q) ω)
          let W : Ω → (ℚ → ℝ) × ℝ := fun ω => (Wp ω, τ.1 ω)
          have hBp : Measurable Bp := measurable_pi_lambda _ fun q => hBm _ (hcl q)
          have hWp : Measurable Wp := measurable_pi_lambda _ fun q => hψ.measurable.comp ((hZm _ (hcl q)).prodMk (hBm _ (hcl q)))
          have hW : Measurable W := hWp.prodMk hτm
          have hXc : ∀ ω, ContinuousOn (fun t => M.ψ (M.X t ω)) (Set.Icc 0 M.T) := fun ω => hψ.comp_continuousOn ((hZc ω).prodMk (hBc ω))
          let Fs : ℝ → (ℚ → ℝ) → ℝ := fun s w => Filter.limUnder Filter.atTop (fun n => w (qn s n))
          have hFs : ∀ s ∈ Set.Icc (0:ℝ) M.T, ∀ ω, Fs s (Wp ω) = M.ψ (M.X s ω) := by
            intro s hs ω
            show Filter.limUnder _ _ = _
            exact (((hXc ω) s hs).tendsto.comp (hqcl s hs)).limUnder_eq
          have hFsm : Measurable (fun p : ℝ × (ℚ → ℝ) => Fs p.1 p.2) := by
            have : ∀ n, Measurable (fun p : ℝ × (ℚ → ℝ) => p.2 (qn p.1 n)) := by
              intro n
              have h1 : Measurable (fun x : ℚ × (ℚ → ℝ) => x.2 x.1) := measurable_from_prod_countable_right fun q => measurable_pi_apply q
              have h2 : Measurable (fun r : ℝ => qn r n) := by
                have : Measurable (fun r : ℝ => ⌊r * (n+1)⌋) := Int.measurable_floor.comp (measurable_id.mul measurable_const)
                exact (measurable_from_top (f := fun k : ℤ => ((k : ℚ) / ((n:ℚ)+1)))).comp this
              exact h1.comp ((h2.comp measurable_fst).prodMk measurable_snd)
            exact (StronglyMeasurable.limUnder (l := Filter.atTop) (fun n => (this n).stronglyMeasurable)).measurable
          have hBr_path : ∀ r ∈ Set.Icc (0:ℝ) M.T, Measurable[MeasurableSpace.comap Bp inferInstance] (M.B r) := by
            intro r hr
            have hf : ∀ n, Measurable[MeasurableSpace.comap Bp inferInstance] (fun ω => Bp ω (qn r n)) :=
              fun n => (measurable_pi_apply (qn r n)).comp (comap_measurable Bp)
            refine @measurable_of_tendsto_metrizable Ω _ (MeasurableSpace.comap Bp inferInstance) _ _ _ _ (fun n ω => Bp ω (qn r n)) _ hf ?_
            rw [tendsto_pi_nhds]; intro ω
            exact ((hBc ω) r hr).tendsto.comp (hqcl r hr)
          have happrox : ∀ s ∈ Set.Icc (0:ℝ) M.T, ∀ G, MeasurableSet[M.FB s] G → ∃ G', MeasurableSet[MeasurableSpace.comap Bp inferInstance] G' ∧ G =ᵐ[M.P] G' := by
            intro s hs G hG
            have hle : M.FB s ≤ MeasurableSpace.generateFrom ({G | MeasurableSet[MeasurableSpace.comap Bp inferInstance] G} ∪ {N | M.P N = 0}) := by
              refine le_trans (iInf₂_le (f := fun u (_ : u ∈ Set.Ioi s) => ((⨆ r ∈ Set.Icc (0 : ℝ) (min u M.T), MeasurableSpace.comap (M.B r) inferInstance) ⊔ nullSigma M.P)) (s+1) (by simp)) ?_
              refine sup_le (iSup₂_le fun r hr => ?_) ?_
              · refine ((hBr_path r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩).comap_le).trans ?_
                exact fun G hG => MeasurableSpace.measurableSet_generateFrom (Or.inl hG)
              · exact MeasurableSpace.generateFrom_le fun N hN => MeasurableSpace.measurableSet_generateFrom (Or.inr hN)
            have hG' := hle G hG
            clear hG
            induction hG' with
            | basic u hu =>
              rcases hu with hu | hu
              · exact ⟨u, hu, Filter.EventuallyEq.rfl⟩
              · exact ⟨∅, @MeasurableSet.empty _ (MeasurableSpace.comap Bp inferInstance), ae_eq_empty.mpr hu⟩
            | empty => exact ⟨∅, @MeasurableSet.empty _ (MeasurableSpace.comap Bp inferInstance), Filter.EventuallyEq.rfl⟩
            | compl u hu ih =>
              obtain ⟨G', h1, h2⟩ := ih
              exact ⟨G'ᶜ, @MeasurableSet.compl _ _ (MeasurableSpace.comap Bp inferInstance) h1, h2.compl⟩
            | iUnion f hf ih =>
              choose g hg1 hg2 using ih
              exact ⟨⋃ i, g i, @MeasurableSet.iUnion _ _ (MeasurableSpace.comap Bp inferInstance) _ _ hg1, Filter.EventuallyEq.countable_iUnion hg2⟩
          clear_value Fs
          obtain ⟨κ, hκ⟩ : ∃ κ, κ = ProbabilityTheory.condDistrib W Bp M.P := ⟨_, rfl⟩
          have : ProbabilityTheory.IsMarkovKernel κ := hκ ▸ inferInstance
          let Ss : ℝ → Set ℝ → Set ((ℚ → ℝ) × ℝ) := fun s A => {w | Fs s w.1 ∈ A ∧ s < w.2}
          have hSs : ∀ A : Set ℝ, MeasurableSet A → MeasurableSet {p : ℝ × ((ℚ → ℝ) × ℝ) | Fs p.1 p.2.1 ∈ A ∧ p.1 < p.2.2} := fun A hA =>
            (hA.preimage (hFsm.comp (measurable_fst.prodMk measurable_snd.fst))).inter (measurableSet_lt measurable_fst measurable_snd.snd)
          have hSs' : ∀ s, ∀ A : Set ℝ, MeasurableSet A → MeasurableSet (Ss s A) := fun s A hA =>
            (hSs A hA).preimage (measurable_const.prodMk measurable_id)
          have hκS : ∀ A : Set ℝ, MeasurableSet A → Measurable (fun x : ℝ × (ℚ → Fin d₂ → ℝ) => κ x.2 (Ss x.1 A)) := by
            intro A hA
            exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := ProbabilityTheory.Kernel.prodMkLeft ℝ κ) (t := {p : (ℝ × (ℚ → Fin d₂ → ℝ)) × ((ℚ → ℝ) × ℝ) | Fs p.1.1 p.2.1 ∈ A ∧ p.1.1 < p.2.2}) ((hSs A hA).preimage (measurable_fst.fst.prodMk measurable_snd))
          let ν : ℝ → (ℚ → Fin d₂ → ℝ) → Measure ℝ := fun s b => ((κ b).restrict {w | s < w.2}).map (fun w => Fs s w.1)
          have hν : ∀ s b A, MeasurableSet A → ν s b A = κ b (Ss s A) := by
            intro s b A hA
            simp only [ν]
            have hm1 : Measurable (fun w : (ℚ → ℝ) × ℝ => Fs s w.1) := hFsm.comp (measurable_const.prodMk measurable_fst)
            rw [Measure.map_apply hm1 hA, Measure.restrict_apply (hm1 hA)]
            rfl
          have hνm : ∀ s, Measurable (ν s) := fun s => Measure.measurable_of_measurable_coe _ fun A hA => by
            simp_rw [hν s _ A hA]; exact (hκS A hA).comp (measurable_const.prodMk measurable_id)
          let U : ℝ → Ω → ℚ → (Fin d₂ → ℝ) := fun s ω q => M.B (min (cl q) s) ω
          let V : ℝ → Ω → ℚ → (Fin d₂ → ℝ) := fun s ω q => M.B (max (cl q) s) ω - M.B s ω
          have hVm : ∀ s ∈ Set.Icc (0:ℝ) M.T, Measurable (V s) := fun s hs =>
            measurable_pi_lambda _ fun q => (hBm _ ⟨(hcl q).1.trans (le_max_left _ _), max_le (hcl q).2 hs.2⟩).sub (hBm s hs)
          have hUV : ∀ s ∈ Set.Icc (0:ℝ) M.T, ∀ ω, U s ω + V s ω = Bp ω := by
            intro s hs ω
            funext q
            simp only [U, V, Bp, Pi.add_apply]
            rcases le_total (cl q) s with h | h
            · rw [min_eq_left h, max_eq_right h]; abel
            · rw [min_eq_right h, max_eq_left h]; abel
          let m : ℝ → Ω → SubProb := fun s ω => ⟨M.P.bind (fun ω' => ν s (U s ω + V s ω')), by
              by_cases hf : AEMeasurable (fun ω' => ν s (U s ω + V s ω')) M.P
              · rw [Measure.bind_apply MeasurableSet.univ hf]
                calc ∫⁻ ω', ν s (U s ω + V s ω') Set.univ ∂M.P ≤ ∫⁻ _, 1 ∂M.P := lintegral_mono fun ω' => by
                        rw [hν _ _ _ MeasurableSet.univ]; exact prob_le_one
                  _ = 1 := by simp
              · rw [Measure.bind, Measure.map_of_not_aemeasurable hf, Measure.join_zero]; simp⟩
          have hm_eq : ∀ s ∈ Set.Icc (0:ℝ) M.T, ∀ ω A, MeasurableSet A →
              (m s ω).1 A = ∫⁻ ω', κ (U s ω + V s ω') (Ss s A) ∂M.P := by
            intro s hs ω A hA
            show M.P.bind (fun ω' => ν s (U s ω + V s ω')) A = _
            have hf : Measurable (fun ω' => ν s (U s ω + V s ω')) := (hνm s).comp (measurable_const.add (hVm s hs))
            rw [Measure.bind_apply hA hf.aemeasurable]
            simp_rw [hν _ _ _ hA]
          have hLpr : m ∈ M.Lpr := by
            intro t ht
            refine Measurable.subtype_mk ?_
            refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
            have hUq : ∀ q : ℚ, @Measurable (Set.Icc (0:ℝ) t × Ω) _ (@Prod.instMeasurableSpace _ _ _ (M.FB t)) _
                (fun p => M.B (min (cl q) p.1) p.2) := by
              intro q
              refine @measurable_uncurry_of_continuous_of_measurable Ω (Fin d₂ → ℝ) (Set.Icc (0:ℝ) t) _ _ _ _ _ _ _ _ _ (M.FB t)
                (fun (i : Set.Icc (0:ℝ) t) ω => M.B (min (cl q) i) ω) ?_ ?_
              · intro ω
                exact (hBc ω).comp_continuous (continuous_const.min continuous_subtype_val)
                  (fun i => ⟨le_min (hcl q).1 i.2.1, (min_le_right _ _).trans (i.2.2.trans ht.2)⟩)
              · intro i
                exact hBFB t ht _ ⟨le_min (hcl q).1 i.2.1, (min_le_right _ _).trans i.2.2⟩
            have hVq : ∀ q : ℚ, Measurable (fun p : Set.Icc (0:ℝ) t × Ω => M.B (max (cl q) p.1) p.2 - M.B p.1 p.2) := by
              intro q
              refine measurable_uncurry_of_continuous_of_measurable (u := fun (i : Set.Icc (0:ℝ) t) ω => M.B (max (cl q) i) ω - M.B i ω) ?_ ?_
              · intro ω
                exact ((hBc ω).comp_continuous (continuous_const.max continuous_subtype_val)
                  (fun i => ⟨(hcl q).1.trans (le_max_left _ _), max_le (hcl q).2 (i.2.2.trans ht.2)⟩)).sub
                  ((hBc ω).comp_continuous continuous_subtype_val (fun i => ⟨i.2.1, i.2.2.trans ht.2⟩))
              · intro i
                exact (hBm _ ⟨(hcl q).1.trans (le_max_left _ _), max_le (hcl q).2 (i.2.2.trans ht.2)⟩).sub (hBm _ ⟨i.2.1, i.2.2.trans ht.2⟩)
            have hC : @Measurable ((Set.Icc (0:ℝ) t × Ω) × Ω) _ (@Prod.instMeasurableSpace _ _ (@Prod.instMeasurableSpace _ _ _ (M.FB t)) _) _
                (fun p => U p.1.1 p.1.2 + V p.1.1 p.2) := by
              have pil : ∀ (mα : MeasurableSpace ((Set.Icc (0:ℝ) t × Ω) × Ω)) (f : (Set.Icc (0:ℝ) t × Ω) × Ω → ℚ → Fin d₂ → ℝ),
                  (∀ q, Measurable fun c => f c q) → Measurable f := fun mα f hf => measurable_pi_lambda f hf
              refine pil _ _ fun q => ?_
              exact ((hUq q).comp measurable_fst).add ((hVq q).comp (measurable_fst.fst.prodMk measurable_snd))
            have hjoint : @Measurable ((Set.Icc (0:ℝ) t × Ω) × Ω) _ (@Prod.instMeasurableSpace _ _ (@Prod.instMeasurableSpace _ _ _ (M.FB t)) _) _
                (fun p => κ (U p.1.1 p.1.2 + V p.1.1 p.2) (Ss p.1.1 A)) :=
              (hκS A hA).comp ((measurable_subtype_coe.comp measurable_fst.fst).prodMk hC)
            have heq : (fun p : Set.Icc (0:ℝ) t × Ω => (m p.1 p.2).1 A) = fun p => ∫⁻ ω', κ (U p.1 p.2 + V p.1 ω') (Ss p.1 A) ∂M.P := by
              funext p
              exact hm_eq p.1 ⟨p.1.2.1, p.1.2.2.trans ht.2⟩ p.2 A hA
            have lpr : ∀ (mα : MeasurableSpace (Set.Icc (0:ℝ) t × Ω)) (f : (Set.Icc (0:ℝ) t × Ω) × Ω → ENNReal),
                Measurable f → Measurable (fun x => ∫⁻ y, f (x,y) ∂M.P) := fun mα f hf => hf.lintegral_prod_right'
            rw [heq]
            exact lpr _ _ hjoint
          clear_value m
          refine ⟨m, hLpr, ?_⟩
          intro s hs A hA
          show (fun ω => ((m s ω).1 A).toReal) =ᵐ[M.P] M.P[({ω | M.ψ (M.X s ω) ∈ A} ∩ {ω | s < τ.1 ω}).indicator (fun _ => (1:ℝ)) | M.FB s]
          have hE := hEm s hs A hA
          have hmA : Measurable[M.FB s] (fun ω => (m s ω).1 A) := by
            have h1 := hLpr s hs
            have h2 : @Measurable Ω (Set.Icc (0:ℝ) s × Ω) (M.FB s) (@Prod.instMeasurableSpace _ _ _ (M.FB s))
                (fun ω => ((⟨s, hs.1, le_rfl⟩ : Set.Icc (0:ℝ) s), ω)) := measurable_const.prodMk (@measurable_id _ (M.FB s))
            have h3 := h1.comp h2
            exact (Measure.measurable_coe hA).comp (measurable_subtype_coe.comp h3)
          have hgm : Measurable (fun ω => (m s ω).1 A) := hmA.mono (hFB_le s hs) le_rfl
          have hle1 : ∀ ω, (m s ω).1 A ≤ 1 := fun ω => (measure_mono (Set.subset_univ A)).trans (m s ω).2
          have pil2 : ∀ (mα : MeasurableSpace Ω) (f : Ω → ℚ → Fin d₂ → ℝ), (∀ q, Measurable fun c => f c q) → Measurable f :=
            fun mα f hf => measurable_pi_lambda f hf
          have hkey : ∀ G, MeasurableSet[M.FB s] G → ∫⁻ ω in G, (m s ω).1 A ∂M.P = M.P (G ∩ ({ω | M.ψ (M.X s ω) ∈ A} ∩ {ω | s < τ.1 ω})) := by
            intro G hG
            have hGm : MeasurableSet G := hFB_le s hs _ hG
            have hh : Measurable (fun b => κ b (Ss s A)) := (hκS A hA).comp (measurable_const.prodMk measurable_id)
            have hUm : Measurable[M.F s] (U s) := pil2 (M.F s) (U s) fun q =>
              ((hBF _ ⟨le_min (hcl q).1 hs.1, (min_le_right _ _).trans hs.2⟩).mono (M.F.mono (min_le_right _ _)) le_rfl)
            have hVm' : Measurable[M.FBincr s] (V s) := pil2 (M.FBincr s) (V s) fun q =>
              Measurable.of_comap_le (le_iSup_of_le s (le_iSup_of_le (max (cl q) s) (le_iSup_of_le ⟨le_rfl, le_max_right _ _, max_le (hcl q).2 hs.2⟩ le_rfl)))
            let f1 : Ω → ENNReal × (ℚ → Fin d₂ → ℝ) := fun ω => (G.indicator 1 ω, U s ω)
            have hind1 : Measurable[M.F s] (G.indicator (1 : Ω → ENNReal)) := by
              have : ∀ (mα : MeasurableSpace Ω), MeasurableSet G → Measurable (G.indicator (1 : Ω → ENNReal)) :=
                fun mα h => measurable_one.indicator h
              exact this (M.F s) (hFB_F s hs _ hG)
            have hf1F : Measurable[M.F s] f1 := hind1.prodMk hUm
            have hind : ProbabilityTheory.IndepFun f1 (V s) M.P :=
              ProbabilityTheory.indep_of_indep_of_le_left (ProbabilityTheory.indep_of_indep_of_le_right (hindep s hs) hVm'.comap_le) hf1F.comap_le
            have hf1 : Measurable f1 := hf1F.mono (M.F.le s) le_rfl
            have hV := hVm s hs
            have hmap := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hf1.aemeasurable hV.aemeasurable).1 hind
            let H : (ENNReal × (ℚ → Fin d₂ → ℝ)) × (ℚ → Fin d₂ → ℝ) → ENNReal := fun z => z.1.1 * κ (z.1.2 + z.2) (Ss s A)
            have hH : Measurable H := measurable_fst.fst.mul (hh.comp (measurable_fst.snd.add measurable_snd))
            have hin : Measurable (fun x => ∫⁻ ω', H (x, V s ω') ∂M.P) := (hH.comp (measurable_fst.prodMk (hV.comp measurable_snd))).lintegral_prod_right'
            have e2 : ∫⁻ ω, H (f1 ω, V s ω) ∂M.P = ∫⁻ ω, ∫⁻ ω', H (f1 ω, V s ω') ∂M.P ∂M.P := by
              calc ∫⁻ ω, H (f1 ω, V s ω) ∂M.P = ∫⁻ z, H z ∂(M.P.map (fun ω => (f1 ω, V s ω))) := (lintegral_map hH (hf1.prodMk hV)).symm
                _ = ∫⁻ z, H z ∂((M.P.map f1).prod (M.P.map (V s))) := by rw [hmap]
                _ = ∫⁻ x, ∫⁻ y, H (x, y) ∂(M.P.map (V s)) ∂(M.P.map f1) := lintegral_prod _ hH.aemeasurable
                _ = ∫⁻ x, ∫⁻ ω', H (x, V s ω') ∂M.P ∂(M.P.map f1) := by
                    congr 1; funext x; exact lintegral_map (hH.comp (measurable_const.prodMk measurable_id)) hV
                _ = _ := lintegral_map hin hf1
            have e1 : ∫⁻ ω in G, (m s ω).1 A ∂M.P = ∫⁻ ω, ∫⁻ ω', H (f1 ω, V s ω') ∂M.P ∂M.P := by
              rw [← lintegral_indicator hGm]
              congr 1; funext ω
              simp only [H, f1]
              have hmeas : Measurable (fun ω' => κ (U s ω + V s ω') (Ss s A)) := hh.comp (measurable_const.add hV)
              rw [lintegral_const_mul _ hmeas]
              by_cases hω : ω ∈ G
              · simp [hω, hm_eq s hs ω A hA]
              · simp [hω]
            have e3 : ∫⁻ ω, H (f1 ω, V s ω) ∂M.P = ∫⁻ ω in G, κ (Bp ω) (Ss s A) ∂M.P := by
              rw [← lintegral_indicator hGm]
              congr 1; funext ω
              simp only [H, f1, hUV s hs ω]
              by_cases hω : ω ∈ G <;> simp [hω]
            obtain ⟨G', hG'm, hGG'⟩ := happrox s hs G hG
            obtain ⟨T', hT'm, rfl⟩ := hG'm
            have e4 : ∫⁻ ω in G, κ (Bp ω) (Ss s A) ∂M.P = M.P (G ∩ W ⁻¹' (Ss s A)) := by
              rw [setLIntegral_congr hGG', hκ, ProbabilityTheory.setLIntegral_preimage_condDistrib hBp hW.aemeasurable (hSs' s A hA) hT'm]
              exact measure_congr (hGG'.symm.inter Filter.EventuallyEq.rfl)
            have e5 : W ⁻¹' (Ss s A) = {ω | M.ψ (M.X s ω) ∈ A} ∩ {ω | s < τ.1 ω} := by
              ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff, Ss, W, hFs s hs ω]
            rw [e1, ← e2, e3, e4, e5]
          refine ae_eq_condExp_of_forall_setIntegral_eq (hFB_le s hs) ((integrable_const (1:ℝ)).indicator hE) ?_ ?_ ?_
          · intro G _ _
            refine Integrable.mono' (integrable_const (1:ℝ)) hgm.ennreal_toReal.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle1 ω)
          · intro G hG _
            rw [integral_toReal hgm.aemeasurable.restrict (Filter.Eventually.of_forall fun ω => (hle1 ω).trans_lt ENNReal.one_lt_top), hkey G hG]
            rw [integral_indicator hE, Measure.restrict_restrict hE, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Set.inter_comm]
          · exact (hmA.ennreal_toReal).stronglyMeasurable.aestronglyMeasurable
