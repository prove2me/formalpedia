-- Prove2me | solution 1 for HalfinWhitt81.Stationary.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:43:23.374432+00:00
-- url     : https://prove2.me/submissions/ff67e2a8-476c-4f1e-aab9-e0bed0478bbf

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_32.hex_d9.Def_ErlangA_Diffusion_Queue
import Definitions.hex_56.hex_a9.Def_HalfinWhitt81_Stationary_Supplement_Model

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

open HalfinWhitt81
open HalfinWhitt81.Stationary
open HalfinWhitt81.Stationary.Supplement

open BellWilliams2001.ThresholdPolicy ErlangA.Diffusion
set_option maxHeartbeats 0

/-- Halfin–Whitt (1981), Theorem 3, p. 580. For `n ≥ 1` let `Q_n` be a `GI/M/n` queue with
service rate `μ > 0`, interarrival times `u_n` (law depending on `n`), arrival rate `λ_n`,
`0 < λ_n < nμ`, an arrival at time `0`, all systems on one probability space. Assume (2.2):
`(1 − λ_n/(nμ))√n → β > 0`, and (3.1): `E u_n = 1/λ_n`, `λ_n² Var u_n → c²`,
`sup_{n ≥ 1} λ_n³ E u_n³ < ∞`. If `Y_n(0) = (Q_n(0) − n)/√n ⇒ ν`, then there is a diffusion `Y*`
with drift `−μβ` on `x ≥ 0`, `−μ(x + β)` on `x < 0` and infinitesimal variance `μ(1 + c²)`,
started from `ν`, with `Y_n ⇒ Y*` in `D[0, ∞)` (coupling form `CouplingConverges`). -/
theorem solution (μ β c2 : ℝ) (hμ : 0 < μ) (hβ : 0 < β) (lam : ℕ → ℝ)
    (hlam : ∀ n : ℕ, 1 ≤ n → 0 < lam n ∧ lam n < n * μ)
    (hβlim : Tendsto (fun n : ℕ => (1 - lam n / (n * μ)) * Real.sqrt n) atTop (𝓝 β))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (u : ℕ → ℕ → Ω → ℝ) (S : ℕ → Ω → ℝ → ℝ) (q0 : ℕ → Ω → ℕ) (Q : ℕ → Ω → ℝ → ℕ)
    (hsys : ∀ n : ℕ, 1 ≤ n → IsGIMnSystem P n μ (u n) (S n) (q0 n) (Q n))
    (hL3 : ∀ n : ℕ, 1 ≤ n → MemLp (u n 1) 3 P)
    (hmean : ∀ n : ℕ, 1 ≤ n → ∫ ω, u n 1 ω ∂P = 1 / lam n)
    (hvar : Tendsto (fun n : ℕ => lam n ^ 2 * variance (u n 1) P) atTop (𝓝 c2))
    (hthird : ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → lam n ^ 3 * ∫ ω, u n 1 ω ^ 3 ∂P ≤ K)
    (ν : ProbabilityMeasure ℝ)
    (h0 : ∀ g : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ => ∫ ω, g (scaled n (Q n) ω 0 0) ∂P) atTop
      (𝓝 (∫ x, g x ∂(ν : Measure ℝ)))) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (b : ℝ≥0 → Ω' → ℝ)
        (Y : Ω' → ℝ → ℝ),
        IsGIDiffusionSolution P' μ β c2 (ν : Measure ℝ) b Y ∧
        CouplingConverges P P' (fun n => scaled n (Q n)) (fun ω t (_ : Fin 1) => Y ω t) := by
          have P1 : ∀ (C : Type) [MeasurableSpace C] (m0 : Measure C) [IsProbabilityMeasure m0]
              (D : ℕ → Type) [∀ n, MeasurableSpace (D n)] (m : ∀ n, Measure (D n))
              [∀ n, IsProbabilityMeasure (m n)] (R : ∀ n, ℝ → D n → C → Prop)
              (_ : ∀ n (ε ε' : ℝ) y x, ε ≤ ε' → R n ε y x → R n ε' y x)
              (_ : ∀ ε : ℝ, 0 < ε → ∃ (M : ℕ) (A : Fin M → Set C), (∀ i, MeasurableSet (A i)) ∧
                (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ ENNReal.ofReal (1 - ε) ≤ ∑ i, m0 (A i) ∧
                ∀ᶠ n in atTop, ∃ B : Fin M → Set (D n), (∀ i, MeasurableSet (B i)) ∧
                  (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
                  (∀ i, ENNReal.ofReal (1 - ε) * m0 (A i) ≤ m n (B i)) ∧
                  ∀ i, ∀ y ∈ B i, ∀ x ∈ A i, R n ε y x),
              ∃ (Ω'' : Type) (_ : MeasurableSpace Ω'') (P'' : Measure Ω'') (X : Ω'' → C)
                (Y : ∀ n, Ω'' → D n), IsProbabilityMeasure P'' ∧ Measurable X ∧ P''.map X = m0 ∧
                (∀ n, Measurable (Y n) ∧ P''.map (Y n) = m n) ∧
                ∀ᵐ ω ∂P'', ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, R n ε (Y n ω) (X ω) := by
            clear h0 hsys 
            as_aux_lemma =>
              classical
              -- single coupling claim
              have S : ∀ (U D : Type) [MeasurableSpace U] [MeasurableSpace D] (μ : Measure U)
                  [IsProbabilityMeasure μ] (m : Measure D) [IsProbabilityMeasure m] (M : ℕ)
                  (E : Fin M → Set U) (B : Fin M → Set D), (∀ i, MeasurableSet (E i)) →
                  (∀ i j, i ≠ j → Disjoint (E i) (E j)) → (∀ i, MeasurableSet (B i)) →
                  (∀ i j, i ≠ j → Disjoint (B i) (B j)) → (∀ i, μ (E i) ≤ m (B i)) →
                  ∃ (V : Type) (_ : MeasurableSpace V) (κ : Measure V) (f : U × V → D),
                    IsProbabilityMeasure κ ∧ Measurable f ∧ (μ.prod κ).map f = m ∧
                    ∀ᵐ p ∂(μ.prod κ), ∀ i, p.1 ∈ E i → f p ∈ B i := by
                intro U D _ _ μ _ m _ M E B hE hEd hB hBd hle
                obtain ⟨ν, hνp, hνm, hνB⟩ : ∃ ν : Option (Fin M) → Measure D,
                    (∀ o, IsProbabilityMeasure (ν o)) ∧
                    (∀ T, MeasurableSet T →
                      (∑ i, μ (E i) * ν (some i) T) + μ (⋃ i, E i)ᶜ * ν none T = m T) ∧
                    (∀ i, μ (E i) ≠ 0 → ν (some i) (B i)ᶜ = 0) := by
                  let ν1 : Fin M → Measure D := fun i => if m (B i) = 0 then m else ProbabilityTheory.cond m (B i)
                  have hν1p : ∀ i, IsProbabilityMeasure (ν1 i) := by
                    intro i
                    by_cases h : m (B i) = 0
                    · simp only [ν1, h, if_true]; infer_instance
                    · simp only [ν1, h, if_false]; exact cond_isProbabilityMeasure h
                  have hν1 : ∀ i T, MeasurableSet T → m (B i) * ν1 i T = m (T ∩ B i) := by
                    intro i T hT
                    by_cases h : m (B i) = 0
                    · rw [h, zero_mul]; exact (measure_mono_null Set.inter_subset_right h).symm
                    · simp only [ν1, h, if_false]
                      rw [cond_apply (hB i), ← mul_assoc, ENNReal.mul_inv_cancel h (measure_ne_top _ _), one_mul,
                        Set.inter_comm]
                  let ρ : Measure D := (∑ i, (m (B i) - μ (E i)) • ν1 i) + m.restrict (⋃ i, B i)ᶜ
                  have hUB : MeasurableSet (⋃ i, B i) := MeasurableSet.iUnion hB
                  have hUE : MeasurableSet (⋃ i, E i) := MeasurableSet.iUnion hE
                  have hρ : ∀ T, MeasurableSet T → (∑ i, μ (E i) * ν1 i T) + ρ T = m T := by
                    intro T hT
                    have e1 : ρ T = (∑ i, (m (B i) - μ (E i)) * ν1 i T) + m (T ∩ (⋃ i, B i)ᶜ) := by
                      simp only [ρ, Measure.add_apply, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
                        Measure.restrict_apply hT]
                    rw [e1, ← add_assoc, ← Finset.sum_add_distrib]
                    have e2 : ∀ i, μ (E i) * ν1 i T + (m (B i) - μ (E i)) * ν1 i T = m (T ∩ B i) := by
                      intro i
                      rw [← add_mul, add_tsub_cancel_of_le (hle i), hν1 i T hT]
                    simp only [e2]
                    rw [← measure_inter_add_sdiff T hUB, Set.inter_iUnion, measure_iUnion, tsum_fintype,
                      Set.sdiff_eq]
                    · intro i j hij
                      exact (hBd i j hij).mono Set.inter_subset_right Set.inter_subset_right
                    · intro i; exact hT.inter (hB i)
                  have hsumE : (∑ i, μ (E i)) + μ (⋃ i, E i)ᶜ = 1 := by
                    rw [← prob_add_prob_compl (μ := μ) hUE, measure_iUnion (fun i j hij => hEd i j hij) hE,
                      tsum_fintype]
                  have hρu : ρ Set.univ = μ (⋃ i, E i)ᶜ := by
                    have h := hρ Set.univ MeasurableSet.univ
                    simp only [measure_univ, mul_one] at h
                    have hfin : (∑ i, μ (E i)) ≠ ∞ := by
                      intro h'
                      rw [h'] at hsumE
                      simp at hsumE
                    exact (ENNReal.add_right_inj hfin).1 (h.trans hsumE.symm)
                  refine ⟨fun o => o.elim (if μ (⋃ i, E i)ᶜ = 0 then m else (μ (⋃ i, E i)ᶜ)⁻¹ • ρ) ν1, ?_, ?_, ?_⟩
                  · rintro (_ | i)
                    · by_cases h : μ (⋃ i, E i)ᶜ = 0
                      · simp only [Option.elim, h, if_true]; infer_instance
                      · simp only [Option.elim, h, if_false]
                        refine ⟨?_⟩
                        rw [Measure.smul_apply, hρu, smul_eq_mul, ENNReal.inv_mul_cancel h (measure_ne_top _ _)]
                    · exact hν1p i
                  · intro T hT
                    rw [← hρ T hT]
                    simp only [Option.elim]
                    congr 1
                    by_cases h : μ (⋃ i, E i)ᶜ = 0
                    · rw [h, zero_mul]
                      rw [h] at hρu
                      exact (measure_mono_null (Set.subset_univ _) hρu).symm
                    · simp only [h, if_false, Measure.smul_apply, smul_eq_mul]
                      rw [← mul_assoc, ENNReal.mul_inv_cancel h (measure_ne_top _ _), one_mul]
                  · intro i hi
                    have h : m (B i) ≠ 0 := fun h => hi (le_antisymm (h ▸ hle i) zero_le)
                    simp only [Option.elim, ν1, h, if_false]
                    rw [cond_apply (hB i)]
                    simp
                let _ : MeasurableSpace (Option (Fin M)) := ⊤
                let j : U → Option (Fin M) := fun u => if h : ∃ i, u ∈ E i then some h.choose else none
                have hj1 : ∀ i u, u ∈ E i → j u = some i := by
                  intro i u hu
                  have h : ∃ i, u ∈ E i := ⟨i, hu⟩
                  have : h.choose = i := by
                    by_contra hne
                    exact Set.disjoint_left.1 (hEd _ _ hne) h.choose_spec hu
                  simp only [j, dif_pos h, this]
                have hj2 : ∀ u, u ∉ (⋃ i, E i) → j u = none := by
                  intro u hu
                  have h : ¬ ∃ i, u ∈ E i := by simpa using hu
                  simp only [j, dif_neg h]
                have hps : ∀ i, j ⁻¹' {some i} = E i := by
                  intro i
                  ext u
                  constructor
                  · intro hu
                    by_cases h : u ∈ ⋃ i, E i
                    · obtain ⟨i', hi'⟩ := Set.mem_iUnion.1 h
                      have h1 := hj1 _ _ hi'
                      have h2 : j u = some i := hu
                      rw [h1] at h2
                      cases h2
                      exact hi'
                    · have h1 := hj2 _ h
                      have h2 : j u = some i := hu
                      rw [h1] at h2
                      cases h2
                  · exact hj1 i u
                have hpn : j ⁻¹' {none} = (⋃ i, E i)ᶜ := by
                  ext u
                  constructor
                  · intro hu h
                    obtain ⟨i', hi'⟩ := Set.mem_iUnion.1 h
                    have h1 := hj1 _ _ hi'
                    have h2 : j u = none := hu
                    rw [h1] at h2
                    cases h2
                  · exact hj2 u
                have hjm : Measurable j := by
                  refine measurable_to_countable' ?_
                  rintro (_ | i)
                  · rw [hpn]; exact (MeasurableSet.iUnion hE).compl
                  · rw [hps]; exact hE i
                have hf : Measurable (fun p : U × (Option (Fin M) → D) => p.2 (j p.1)) := by
                  have h1 : Measurable (fun q : (Option (Fin M)) × (Option (Fin M) → D) => q.2 q.1) :=
                    measurable_from_prod_countable_right (fun o => measurable_pi_apply o)
                  exact h1.comp ((hjm.comp measurable_fst).prodMk measurable_snd)
                have hev : ∀ (o : Option (Fin M)) T, MeasurableSet T →
                    (Measure.pi ν) {w | w o ∈ T} = ν o T := by
                  intro o T hT
                  rw [← (measurePreserving_eval ν o).measure_preimage hT.nullMeasurableSet]
                  rfl
                refine ⟨Option (Fin M) → D, inferInstance, Measure.pi ν, fun p => p.2 (j p.1), inferInstance,
                  hf, ?_, ?_⟩
                · ext T hT
                  rw [Measure.map_apply hf hT, Measure.prod_apply (hf hT)]
                  have e1 : ∀ u, (Measure.pi ν) (Prod.mk u ⁻¹' ((fun p : U × (Option (Fin M) → D) => p.2 (j p.1)) ⁻¹' T))
                      = (fun o => ν o T) (j u) := by
                    intro u
                    exact hev (j u) T hT
                  simp only [e1]
                  rw [← lintegral_map (μ := μ) (f := fun o => ν o T) (g := j) (measurable_of_countable _) hjm,
                    lintegral_fintype, Fintype.sum_option, add_comm, ← hνm T hT]
                  congr 1
                  · refine Finset.sum_congr rfl fun i _ => ?_
                    rw [Measure.map_apply hjm (MeasurableSet.singleton _), hps, mul_comm]
                  · rw [Measure.map_apply hjm (MeasurableSet.singleton _), hpn, mul_comm]
                · rw [ae_all_iff]
                  intro i
                  by_cases h0 : μ (E i) = 0
                  · have h1 : ∀ᵐ p ∂(μ.prod (Measure.pi ν)), p.1 ∉ E i :=
                      Measure.quasiMeasurePreserving_fst.ae (measure_eq_zero_iff_ae_notMem.1 h0)
                    filter_upwards [h1] with p hp hp'
                    exact absurd hp' hp
                  · have h2 : ∀ᵐ w ∂(Measure.pi ν), w (some i) ∈ B i := by
                      have := hev (some i) (B i)ᶜ (hB i).compl
                      rw [hνB i h0] at this
                      exact this
                    have h1 : ∀ᵐ p ∂(μ.prod (Measure.pi ν)), p.2 (some i) ∈ B i :=
                      Measure.quasiMeasurePreserving_snd.ae h2
                    filter_upwards [h1] with p hp hp'
                    show p.2 (j p.1) ∈ B i
                    rw [hj1 i _ hp']
                    exact hp
              intro C _ m0 _ D _ m _ R hmono H
              let e : ℕ → ℝ := fun k => (1/2)^(k+1)
              have he0 : ∀ k, 0 < e k := fun k => by positivity
              have he1 : ∀ k, e k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
              have het : Tendsto e atTop (𝓝 0) :=
                (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
              choose M A hA hAd hAs hev using fun k => H (e k) (he0 k)
              choose N hN using fun k => eventually_atTop.1 (hev k)
              let lvl : ℕ → ℕ := fun n => Nat.findGreatest (fun k => ∀ i ≤ k, N i ≤ n) n
              have hlvl : Tendsto lvl atTop atTop := by
                refine tendsto_atTop.2 fun K => ?_
                have h1 : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (K+1), N i ≤ n :=
                  (Finset.eventually_all (Finset.range (K+1))).2 fun i _ => eventually_ge_atTop (N i)
                filter_upwards [h1, eventually_ge_atTop K] with n hn hK
                exact Nat.le_findGreatest hK fun i hi => hn i (by simp; omega)
              have hlvl2 : ∀ n, N 0 ≤ n → N (lvl n) ≤ n := by
                intro n hn
                have := Nat.findGreatest_spec (P := fun k => ∀ i ≤ k, N i ≤ n) (Nat.zero_le n)
                  (by intro i hi; obtain rfl : i = 0 := by omega
                      exact hn)
                exact this _ le_rfl
              let μ : Measure (C × unitInterval) := m0.prod volume
              have L : ∀ n, ∃ (V : Type) (_ : MeasurableSpace V) (κ : Measure V)
                  (f : (C × unitInterval) × V → D n),
                    IsProbabilityMeasure κ ∧ Measurable f ∧ (μ.prod κ).map f = m n ∧
                    ∀ᵐ p ∂(μ.prod κ), N 0 ≤ n → p.1.1 ∈ (⋃ i, A (lvl n) i) → (p.1.2 : ℝ) ≤ 1 - e (lvl n) →
                      R n (e (lvl n)) (f p) p.1.1 := by
                intro n
                by_cases hn : N 0 ≤ n
                · obtain ⟨B, hB, hBd, hBm, hBR⟩ := hN (lvl n) n (hlvl2 n hn)
                  let c : unitInterval := ⟨1 - e (lvl n), by linarith [he1 (lvl n)], by linarith [he0 (lvl n)]⟩
                  obtain ⟨V, mV, κ, f, h1, h2, h3, h4⟩ := S (C × unitInterval) (D n) μ (m n) (M (lvl n))
                    (fun i => A (lvl n) i ×ˢ Set.Iic c) B (fun i => (hA _ i).prod measurableSet_Iic)
                    (fun i j hij => Set.disjoint_prod.2 (Or.inl (hAd _ i j hij))) hB hBd (by
                      intro i
                      refine le_trans (le_of_eq ?_) (hBm i)
                      rw [Measure.prod_prod, unitInterval.volume_Iic, mul_comm])
                  refine ⟨V, mV, κ, f, h1, h2, h3, ?_⟩
                  filter_upwards [h4] with p hp _ hx hxi
                  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
                  exact hBR i _ (hp i ⟨hi, hxi⟩) _ hi
                · refine ⟨D n, inferInstance, m n, Prod.snd, inferInstance, measurable_snd, ?_, ?_⟩
                  · simp
                  · exact Eventually.of_forall fun p h => absurd h hn
              choose V mV κ f hκ hf hfm hfR using L
              have hpr : ∀ n, MeasurePreserving (fun ω : (C × unitInterval) × (∀ n, V n) => (ω.1, ω.2 n))
                  (μ.prod (Measure.infinitePi κ)) (μ.prod (κ n)) := fun n =>
                (MeasurePreserving.id μ).prod (measurePreserving_eval_infinitePi κ n)
              refine ⟨(C × unitInterval) × (∀ n, V n), inferInstance, μ.prod (Measure.infinitePi κ),
                fun ω => ω.1.1, fun n ω => f n (ω.1, ω.2 n), inferInstance, measurable_fst.comp measurable_fst,
                ?_, ?_, ?_⟩
              · have h : MeasurePreserving (fun ω : (C × unitInterval) × (∀ n, V n) => ω.1.1)
                    (μ.prod (Measure.infinitePi κ)) m0 := measurePreserving_fst.comp measurePreserving_fst
                exact h.map_eq
              · intro n
                refine ⟨(hf n).comp (hpr n).measurable, ?_⟩
                have := Measure.map_map (μ := μ.prod (Measure.infinitePi κ)) (hf n) (hpr n).measurable
                rw [(hpr n).map_eq, hfm n] at this
                exact this.symm
              · have g1 : ∀ᵐ ω ∂(μ.prod (Measure.infinitePi κ)), ∀ n, N 0 ≤ n →
                    ω.1.1 ∈ (⋃ i, A (lvl n) i) → (ω.1.2 : ℝ) ≤ 1 - e (lvl n) →
                      R n (e (lvl n)) (f n (ω.1, ω.2 n)) ω.1.1 := by
                  rw [ae_all_iff]
                  intro n
                  exact (hpr n).quasiMeasurePreserving.ae (hfR n)
                have g2 : ∀ᵐ ω ∂(μ.prod (Measure.infinitePi κ)), ω.1.2 ≠ (1 : unitInterval) := by
                  have h : ∀ᵐ t : unitInterval, t ≠ 1 := by
                    rw [ae_iff]
                    have : {t : unitInterval | ¬ t ≠ 1} = {1} := by ext; simp
                    rw [this]
                    exact measure_singleton _
                  exact Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae h)
                have g3 : ∀ᵐ ω ∂(μ.prod (Measure.infinitePi κ)), ∀ᶠ k in atTop, ω.1.1 ∈ (⋃ i, A k i) := by
                  have h : ∀ᵐ x ∂m0, ∀ᶠ k in atTop, x ∉ (⋃ i, A k i)ᶜ := by
                    refine ae_eventually_notMem ?_
                    have hb : ∀ k, m0 (⋃ i, A k i)ᶜ ≤ ENNReal.ofReal (e k) := by
                      intro k
                      rw [prob_compl_eq_one_sub (MeasurableSet.iUnion (hA k)),
                        measure_iUnion (fun i j hij => hAd k i j hij) (hA k), tsum_fintype]
                      refine (tsub_le_tsub_left (hAs k) 1).trans ?_
                      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith [he1 k])]
                      apply ENNReal.ofReal_le_ofReal; linarith
                    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
                    have hs : Summable e := (summable_nat_add_iff 1).2
                      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ) < 1))
                    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (he0 k).le) hs]
                    exact ENNReal.ofReal_ne_top
                  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
                    (Measure.quasiMeasurePreserving_fst.ae h)] with ω hω
                  filter_upwards [hω] with k hk
                  simpa using hk
                filter_upwards [g1, g2, g3] with ω h1 h2 h3 ε hε
                have hlt : (ω.1.2 : ℝ) < 1 := lt_of_le_of_ne ω.1.2.2.2 fun h => h2 (Subtype.ext h)
                have t1 := het.comp hlvl
                filter_upwards [eventually_ge_atTop (N 0), hlvl.eventually h3,
                  t1.eventually (gt_mem_nhds hε), t1.eventually (gt_mem_nhds (sub_pos.2 hlt))] with n a1 a2 a3 a4
                simp only [Function.comp] at a3 a4
                exact hmono n _ _ _ _ a3.le (h1 n a1 a2 (by linarith))
          have P2a : ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (B : ℝ≥0 → Ω' → ℝ),
              IsProbabilityMeasure P' ∧ IsStandardBM P' B ∧ ∀ ω, B 0 ω = 0 := by
            clear h0 hsys P1
            as_aux_lemma =>
              have A1 : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
                  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
                    (Φ : H →ₗᵢ[ℝ] Lp ℝ 2 P), ∀ h, P.map (Φ h) = gaussianReal 0 (‖h‖₊ ^ 2) := by
                intro H _ _ _
                classical
                obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ H
                obtain ⟨Ω, mΩ, P, Y, hYm, hlaw, hind, hP⟩ := exists_iid w (gaussianReal 0 1)
                have hmem : ∀ i : w, MemLp (fun ω => Y i ω) 2 P := fun i =>
                  (hlaw i).hasGaussianLaw.memLp_two
                have hmean : ∀ i : w, ∫ ω, Y i ω ∂P = 0 := fun i => by
                  have := (hlaw i).integral_eq
                  rw [integral_id_gaussianReal] at this
                  exact this
                let ξ : w → Lp ℝ 2 P := fun i => (hmem i).toLp _
                have hξ : ∀ i, ξ i =ᵐ[P] fun ω => Y i ω := fun i => (hmem i).coeFn_toLp
                have hinner : ∀ i j, inner ℝ (ξ i) (ξ j) = ∫ ω, Y i ω * Y j ω ∂P := by
                  intro i j
                  rw [L2.inner_def]
                  refine integral_congr_ae ?_
                  filter_upwards [hξ i, hξ j] with ω h1 h2
                  rw [h1, h2]; simp [mul_comm]
                have hon : Orthonormal ℝ ξ := by
                  rw [orthonormal_iff_ite]
                  intro i j
                  rw [hinner]
                  split_ifs with hij
                  · subst hij
                    have h1 : Var[fun ω => Y i ω; P] = 1 := by
                      have := (hlaw i).variance_eq
                      simpa using this
                    rw [variance_of_integral_eq_zero (hYm i).aemeasurable (hmean i)] at h1
                    simpa [sq] using h1
                  · have := (hind.indepFun hij).integral_fun_mul_eq_mul_integral (hYm i).aestronglyMeasurable (hYm j).aestronglyMeasurable
                    simpa [hmean] using this
                let Φ : H →ₗᵢ[ℝ] Lp ℝ 2 P :=
                  (hon.orthogonalFamily.linearIsometry).comp b.repr.toLinearIsometry
                have hΦ : ∀ i, Φ (b i) = ξ i := by
                  intro i
                  show hon.orthogonalFamily.linearIsometry (b.repr (b i)) = ξ i
                  rw [b.repr_self, OrthogonalFamily.linearIsometry_apply_single]
                  simp
                refine ⟨_, _, P, inferInstance, Φ, ?_⟩
                have key : ∀ h : H, ∫ ω, Complex.exp (Φ h ω * Complex.I) ∂P
                    = Complex.exp (-(‖h‖ ^ 2 : ℝ) / 2) := by
                  intro h
                  have hcl : IsClosed {h : H | ∫ ω, Complex.exp (Φ h ω * Complex.I) ∂P
                    = Complex.exp (-(‖h‖ ^ 2 : ℝ) / 2)} := by
                    refine isClosed_eq ?_ (by fun_prop)
                    have hL : ∀ f : Lp ℝ 2 P, Integrable (fun ω => Complex.exp (f ω * Complex.I)) P := by
                      intro f
                      refine Integrable.of_bound (C := 1) ?_ ?_
                      · have := (Lp.stronglyMeasurable f).measurable
                        exact Measurable.aestronglyMeasurable (by fun_prop)
                      · filter_upwards with ω
                        rw [Complex.norm_exp_ofReal_mul_I]
                    have hlip : ∀ f g : Lp ℝ 2 P, dist (∫ ω, Complex.exp (f ω * Complex.I) ∂P)
                        (∫ ω, Complex.exp (g ω * Complex.I) ∂P) ≤ 1 * dist f g := by
                      intro f g
                      have hfg : Integrable (f - g : Lp ℝ 2 P) P :=
                        (Lp.memLp (f - g)).integrable (by norm_num)
                      rw [dist_eq_norm, ← integral_sub (hL f) (hL g), one_mul, dist_eq_norm]
                      calc _ ≤ ∫ ω, ‖(f - g : Lp ℝ 2 P) ω‖ ∂P := by
                            refine (norm_integral_le_integral_norm _).trans ?_
                            refine integral_mono_ae ((hL f).sub (hL g)).norm hfg.norm ?_
                            filter_upwards [Lp.coeFn_sub f g] with ω hω
                            rw [hω, Pi.sub_apply]
                            have e : Complex.exp (f ω * Complex.I) - Complex.exp (g ω * Complex.I)
                              = Complex.exp (g ω * Complex.I) *
                                (Complex.exp (Complex.I * ((f ω - g ω : ℝ) : ℂ)) - 1) := by
                              rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
                            show ‖Complex.exp (f ω * Complex.I) - Complex.exp (g ω * Complex.I)‖ ≤ _
                            rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
                            exact Real.norm_exp_I_mul_ofReal_sub_one_le
                        _ ≤ ‖f - g‖ := by
                            rw [integral_norm_eq_lintegral_enorm hfg.1, Lp.norm_def,
                              ← eLpNorm_one_eq_lintegral_enorm]
                            exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
                              (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hfg.1)
                    have hc : Continuous (fun f : Lp ℝ 2 P => ∫ ω, Complex.exp (f ω * Complex.I) ∂P) :=
                      (LipschitzWith.of_dist_le_mul (K := 1) (by simpa using hlip)).continuous
                    exact hc.comp Φ.continuous
                  have hd : Dense ((Submodule.span ℝ (Set.range b) : Submodule ℝ H) : Set H) := by
                    rw [Submodule.dense_iff_topologicalClosure_eq_top]; exact b.dense_span
                  refine hcl.closure_subset_iff.2 ?_ (hd h)
                  intro x hx
                  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hx
                  set x := c.sum fun i a => a • b i with hxdef
                  have hae : Φ x =ᵐ[P] fun ω => ∑ i ∈ c.support, c i * Y i ω := by
                    have : Φ x = ∑ i ∈ c.support, c i • ξ i := by
                      rw [hxdef, Finsupp.sum, map_sum]; simp [hΦ]
                    rw [this]
                    refine (Lp.coeFn_finsetSum _ _).trans ?_
                    have : ∀ᵐ ω ∂P, ∀ i ∈ c.support, (c i • ξ i : Lp ℝ 2 P) ω = c i * Y i ω := by
                      rw [Finset.eventually_all]
                      intro i _
                      filter_upwards [hξ i, Lp.coeFn_smul (c i) (ξ i)] with ω h1 h2
                      rw [h2, Pi.smul_apply, h1, smul_eq_mul]
                    filter_upwards [this] with ω h
                    simp only [Finset.sum_apply]
                    exact Finset.sum_congr rfl h
                  have hg : HasGaussianLaw (fun ω => ∑ i ∈ c.support, c i * Y i ω) P := by
                    have h1 : iIndepFun (fun (i : c.support) (ω : Ω) => c i * Y i ω) P :=
                      (hind.precomp (g := ((↑) : c.support → w)) Subtype.val_injective).comp
                        (fun i x => c i * x) (fun i => by fun_prop)
                    have h2 := iIndepFun.hasGaussianLaw_fun_sum (fun i : c.support => (hlaw i).hasGaussianLaw.fun_smul (c i)) h1
                    refine h2.congr ?_
                    filter_upwards with ω
                    exact Finset.sum_coe_sort c.support (fun i => c i * Y i ω)
                  have hg' : HasGaussianLaw (Φ x) P := hg.congr hae.symm
                  have hm : ∫ ω, Φ x ω ∂P = 0 := by
                    rw [integral_congr_ae hae, integral_finsetSum]
                    · simp [integral_const_mul, hmean]
                    · intro i _; exact ((hmem i).integrable (by norm_num)).const_mul _
                  have hv : Var[Φ x; P] = ‖x‖ ^ 2 := by
                    rw [variance_of_integral_eq_zero hg'.aemeasurable hm, ← Φ.norm_map,
                      ← real_inner_self_eq_norm_sq, L2.inner_def]
                    simp [sq]
                  have hcf := hg'.map_eq_gaussianReal
                  rw [hm, hv] at hcf
                  have h3 := charFun_gaussianReal (μ := 0) (v := (‖x‖ ^ 2).toNNReal) 1
                  rw [← hcf, charFun_apply_real, integral_map hg'.aemeasurable
                    (Measurable.aestronglyMeasurable (by fun_prop))] at h3
                  simp only [Set.mem_ofPred_eq]
                  convert h3 using 1
                  · simp
                  · congr 1
                    have : ((‖x‖ ^ 2).toNNReal : ℝ) = ‖x‖ ^ 2 := Real.coe_toNNReal _ (by positivity)
                    simp [this, neg_div]
                intro h
                have hmΦ : Measurable (Φ h) := (Lp.stronglyMeasurable _).measurable
                have : IsProbabilityMeasure (P.map (Φ h)) := Measure.isProbabilityMeasure_map hmΦ.aemeasurable
                apply Measure.ext_of_charFun
                ext t
                rw [charFun_gaussianReal, charFun_apply_real, integral_map hmΦ.aemeasurable
                    (Measurable.aestronglyMeasurable (by fun_prop))]
                have := key (t • h)
                rw [integral_congr_ae (g := fun ω => Complex.exp (t * Φ h ω * Complex.I))] at this
                · rw [this]; congr 1; simp [norm_smul, mul_pow]; ring
                · rw [map_smul]
                  filter_upwards [Lp.coeFn_smul t (Φ h)] with ω h2
                  rw [h2]; simp
              have A2 : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ),
                  IsProbabilityMeasure P ∧ IsPreBrownianReal X P ∧ ∀ t, Measurable (X t) := by
                obtain ⟨Ω, mΩ, P, hP, Φ, hΦ⟩ := A1 (Lp ℝ 2 (volume : Measure ℝ))
                have hfin : ∀ t : ℝ≥0, volume (Set.Icc (0:ℝ) t) ≠ ∞ := fun t => by simp
                let e : ℝ≥0 → Lp ℝ 2 (volume : Measure ℝ) := fun t =>
                  indicatorConstLp 2 (measurableSet_Icc (a := (0:ℝ)) (b := t)) (hfin t) (1:ℝ)
                have he : ∀ s t, s ≤ t → inner ℝ (e s) (e t) = (s : ℝ) := by
                  intro s t hst
                  refine (L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Icc
                    measurableSet_Icc (hfin s) (hfin t)).trans ?_
                  rw [Set.Icc_inter_Icc]
                  have : min (s:ℝ) t = s := min_eq_left (by exact_mod_cast hst)
                  simp [this]
                have hm : ∀ h, Measurable (Φ h) := fun h => (Lp.stronglyMeasurable _).measurable
                have hG : ∀ h, HasGaussianLaw (Φ h) P := fun h => ⟨by rw [hΦ]; infer_instance⟩
                have hmean : ∀ h, ∫ ω, Φ h ω ∂P = 0 := by
                  intro h
                  have : HasLaw (Φ h) (gaussianReal 0 (‖h‖₊ ^ 2)) P := ⟨(hm h).aemeasurable, hΦ h⟩
                  rw [this.integral_eq, integral_id_gaussianReal]
                refine ⟨Ω, mΩ, P, fun t => Φ (e t), hP, ?_, fun t => hm _⟩
                refine IsGaussianProcess.isPreBrownianReal_of_covariance ⟨fun I => ⟨?_⟩⟩ (fun t => hmean _) ?_
                · have hmr : Measurable (fun ω => I.restrict (fun t => Φ (e t) ω)) :=
                    measurable_pi_lambda _ fun i => hm _
                  refine isGaussian_of_isGaussian_map fun L => ?_
                  rw [Measure.map_map (by fun_prop) hmr]
                  have hL : ∀ x : I → ℝ, L x = ∑ i, L (Pi.single i 1) * x i := by
                    intro x
                    conv_lhs => rw [← Finset.univ_sum_single x]
                    rw [map_sum]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    have : (Pi.single i (x i) : I → ℝ) = x i • Pi.single i 1 := by
                      rw [← Pi.single_smul]; simp
                    rw [this, map_smul, smul_eq_mul, mul_comm]
                  have hae : Φ (∑ i : I, L (Pi.single i 1) • e i) =ᵐ[P]
                      L ∘ (fun ω => I.restrict (fun t => Φ (e t) ω)) := by
                    have : Φ (∑ i : I, L (Pi.single i 1) • e i) = ∑ i : I, L (Pi.single i 1) • Φ (e i) := by
                      simp [map_sum]
                    rw [this]
                    refine (Lp.coeFn_finsetSum _ _).trans ?_
                    have : ∀ᵐ ω ∂P, ∀ i : I, (L (Pi.single i 1) • Φ (e i) : Lp ℝ 2 P) ω
                        = L (Pi.single i 1) * Φ (e i) ω := by
                      rw [ae_all_iff]
                      intro i
                      filter_upwards [Lp.coeFn_smul (L (Pi.single i 1)) (Φ (e i))] with ω h2
                      rw [h2, Pi.smul_apply, smul_eq_mul]
                    filter_upwards [this] with ω h
                    simp only [Finset.sum_apply, Function.comp]
                    rw [hL]
                    exact Finset.sum_congr rfl fun i _ => h i
                  exact ((hG _).congr hae).isGaussian_map
                · intro s t hst
                  rw [covariance_eq_sub (hG _).memLp_two (hG _).memLp_two, hmean, hmean]
                  have := Φ.inner_map_map (e s) (e t)
                  rw [he s t hst, L2.inner_def] at this
                  rw [mul_zero, sub_zero, ← this]
                  refine integral_congr_ae ?_
                  filter_upwards with ω
                  simp [mul_comm]
              have B0 : ∃ M : ℝ≥0, ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ),
                  IsPreBrownianReal X P → ∀ s t,
                    ∫⁻ ω, ‖X s ω - X t ω‖ₑ ^ 4 ∂P = ((nndist (s:ℝ) (t:ℝ)) ^ 2 * M : ℝ≥0) := by
                have hM : ∫⁻ x : ℝ, ‖x‖ₑ ^ 4 ∂gaussianReal 0 1 ≠ ∞ := by
                  have h : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 1) :=
                    IsGaussian.hasGaussianLaw_id.memLp (by norm_num)
                  have := (MemLp.eLpNorm_lt_top h)
                  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)] at this
                  convert this.ne using 3
                  norm_num
                refine ⟨(∫⁻ x : ℝ, ‖x‖ₑ ^ 4 ∂gaussianReal 0 1).toNNReal, ?_⟩
                intro Ω _ P X hX s t
                have h1 : HasLaw (X s - X t) (gaussianReal 0 (nndist (s:ℝ) (t:ℝ))) P := hX.hasLaw_sub s t
                have h2 : ∫⁻ ω, ‖X s ω - X t ω‖ₑ ^ 4 ∂P
                    = ∫⁻ x, ‖x‖ₑ ^ 4 ∂gaussianReal 0 (nndist (s:ℝ) (t:ℝ)) := by
                  rw [← h1.map_eq, lintegral_map' (by fun_prop) h1.aemeasurable]
                  rfl
                set v := nndist (s:ℝ) (t:ℝ)
                have h3 : gaussianReal 0 v = (gaussianReal 0 1).map ((NNReal.sqrt v : ℝ) * ·) := by
                  rw [gaussianReal_map_const_mul]
                  congr 1
                  · simp
                  · ext; simp
                rw [h2, h3, lintegral_map (by fun_prop) (by fun_prop)]
                simp_rw [enorm_mul, mul_pow]
                rw [lintegral_const_mul _ (by fun_prop), ENNReal.coe_mul, ENNReal.coe_toNNReal hM]
                congr 1
                rw [Real.enorm_eq_ofReal (by positivity), ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_pow]
                congr 1
                rw [show 4 = 2 * 2 from rfl, pow_mul, NNReal.sq_sqrt]
              have B1 : ∀ (M : ℝ≥0) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
                  (_ : ∀ t, Measurable (X t)) (_ : ∀ s t,
                    ∫⁻ ω, ‖X s ω - X t ω‖ₑ ^ 4 ∂P = ((nndist (s:ℝ) (t:ℝ)) ^ 2 * M : ℝ≥0)),
                  ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∀ n i : ℕ, i < n * 2 ^ n →
                    |X (((i + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω - X ((i : ℝ≥0) / 2 ^ n) ω| ≤ C * (9 / 10) ^ n := by
                intro M Ω _ P X hm h4
                let a : ℕ → ℝ≥0 := fun n => (10 / 9) ^ (4 * n)
                let T : ℕ → ℕ → Ω → ℝ≥0∞ := fun n i ω =>
                  a n * ‖X (((i + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω - X ((i : ℝ≥0) / 2 ^ n) ω‖ₑ ^ 4
                have hT : ∀ n i, Measurable (T n i) := by intro n i; simp only [T]; fun_prop
                let S : Ω → ℝ≥0∞ := fun ω => ∑' n, ∑ i ∈ Finset.range (n * 2 ^ n), T n i ω
                have hSm : Measurable S := by
                  simp only [S]
                  exact Measurable.tsum fun n => Finset.measurable_sum _ fun i _ => hT n i
                have hS : ∫⁻ ω, S ω ∂P ≠ ∞ := by
                  simp only [S]
                  rw [lintegral_tsum (fun n => (Finset.measurable_sum _ fun i _ => hT n i).aemeasurable)]
                  have h1 : ∀ n, ∫⁻ ω, ∑ i ∈ Finset.range (n * 2 ^ n), T n i ω ∂P
                      = ((n * ((10 / 9) ^ 4 / 2) ^ n * M : ℝ≥0) : ℝ≥0∞) := by
                    intro n
                    rw [lintegral_finsetSum _ fun i _ => hT n i]
                    have h2 : ∀ i, ∫⁻ ω, T n i ω ∂P = ((a n * ((1 / 2 ^ n) ^ 2 * M) : ℝ≥0) : ℝ≥0∞) := by
                      intro i
                      simp only [T]
                      have e : nndist ((((i + 1 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ) (((i : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ)
                          = 1 / 2 ^ n := by
                        rw [← NNReal.coe_inj, coe_nndist, Real.dist_eq]
                        push_cast
                        rw [← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]
                      rw [lintegral_const_mul _ (by fun_prop), h4, e, ← ENNReal.coe_mul]
                    simp_rw [h2]
                    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.coe_natCast,
                      ← ENNReal.coe_mul]
                    congr 1
                    simp only [a]
                    push_cast
                    rw [div_pow _ 2, pow_mul]
                    field_simp
                    try ring
                  simp_rw [h1]
                  rw [ENNReal.tsum_coe_ne_top_iff_summable]
                  refine Summable.mul_right M ?_
                  rw [← NNReal.summable_coe]
                  have := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := (10 / 9) ^ 4 / 2)
                    (by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; norm_num)
                  simpa using this
                filter_upwards [ae_lt_top hSm hS] with ω hω
                refine ⟨(S ω).toReal + 1, by positivity, ?_⟩
                intro n i hi
                set d := X (((i + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω - X ((i : ℝ≥0) / 2 ^ n) ω with hd
                have h1 : T n i ω ≤ S ω := by
                  refine le_trans ?_ (ENNReal.le_tsum n)
                  exact Finset.single_le_sum (f := fun i => T n i ω) (fun _ _ => zero_le)
                    (Finset.mem_range.2 hi)
                have h2 : (10 / 9 : ℝ) ^ (4 * n) * |d| ^ 4 ≤ (S ω).toReal := by
                  have := ENNReal.toReal_mono hω.ne h1
                  simp only [T, a, ← hd] at this
                  simpa using this
                have hK : 0 ≤ (S ω).toReal := ENNReal.toReal_nonneg
                set K := (S ω).toReal
                have h3 : |d| ^ 4 ≤ ((K + 1) * (9 / 10) ^ n) ^ 4 := by
                  have e1 : (9 / 10 : ℝ) ^ (4 * n) * (10 / 9 : ℝ) ^ (4 * n) = 1 := by
                    rw [← mul_pow]; norm_num
                  calc |d| ^ 4 = (9 / 10 : ℝ) ^ (4 * n) * ((10 / 9 : ℝ) ^ (4 * n) * |d| ^ 4) := by
                        rw [← mul_assoc, e1, one_mul]
                    _ ≤ (9 / 10 : ℝ) ^ (4 * n) * (K + 1) ^ 4 := by
                        refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
                        calc K ≤ (K + 1) ^ 1 := by linarith
                          _ ≤ (K + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
                    _ = _ := by rw [mul_pow, ← pow_mul, mul_comm n 4]; ring
                exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h3
              have B2 : ∀ (x : ℝ≥0 → ℝ) (C : ℝ) (_ : 0 ≤ C) (_ : ∀ n i : ℕ, i < n * 2 ^ n →
                  |x (((i + 1 : ℕ) : ℝ≥0) / 2 ^ n) - x ((i : ℝ≥0) / 2 ^ n)| ≤ C * (9 / 10) ^ n),
                  ∃ g : ℝ≥0 → ℝ, Continuous g ∧ ∀ t : ℝ≥0, Tendsto (fun n : ℕ =>
                    x ((⌊(t : ℝ) * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n)) atTop (𝓝 (g t)) := by
                intro x C hC hx
                let f : ℕ → ℝ≥0 → ℝ := fun n t => x ((⌊(t : ℝ) * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n)
                have hfl : ∀ (t : ℝ≥0) (n : ℕ), (t : ℝ) < n → ⌊(t : ℝ) * 2 ^ n⌋₊ < n * 2 ^ n := by
                  intro t n h
                  rw [Nat.floor_lt (by positivity)]
                  push_cast
                  exact mul_lt_mul_of_pos_right h (by positivity)
                have hnear : ∀ (s t : ℝ≥0) (n : ℕ), s ≤ t → (t : ℝ) < n → (t : ℝ) * 2 ^ n < s * 2 ^ n + 1 →
                    |f n t - f n s| ≤ C * (9 / 10) ^ n := by
                  intro s t n hst ht h
                  have h1 : ⌊(s : ℝ) * 2 ^ n⌋₊ ≤ ⌊(t : ℝ) * 2 ^ n⌋₊ :=
                    Nat.floor_le_floor (mul_le_mul_of_nonneg_right (by exact_mod_cast hst) (by positivity))
                  have h2 : ⌊(t : ℝ) * 2 ^ n⌋₊ ≤ ⌊(s : ℝ) * 2 ^ n⌋₊ + 1 := by
                    rw [← Nat.floor_add_one (by positivity)]
                    exact Nat.floor_le_floor h.le
                  rcases Nat.eq_or_lt_of_le h1 with h3 | h3
                  · simp only [f, h3, sub_self, abs_zero]; positivity
                  · have h4 : ⌊(t : ℝ) * 2 ^ n⌋₊ = ⌊(s : ℝ) * 2 ^ n⌋₊ + 1 := by omega
                    simp only [f, h4]
                    refine hx n _ ?_
                    exact hfl s n (lt_of_le_of_lt (by exact_mod_cast hst) ht)
                have hstep : ∀ (t : ℝ≥0) (n : ℕ), (t : ℝ) < n → dist (f n t) (f (n + 1) t) ≤ C * (9 / 10) ^ n := by
                  intro t n ht
                  set m := ⌊(t : ℝ) * 2 ^ n⌋₊ with hm
                  have hm1 : (m : ℝ) ≤ t * 2 ^ n := Nat.floor_le (by positivity)
                  have hm2 : (t : ℝ) * 2 ^ n < m + 1 := Nat.lt_floor_add_one _
                  have e : f n t = x (((2 * m : ℕ) : ℝ≥0) / 2 ^ (n + 1)) := by
                    simp only [f, ← hm]
                    congr 1
                    push_cast
                    rw [pow_succ']
                    rw [mul_div_mul_left _ _ (by norm_num)]
                  have hl : 2 * m ≤ ⌊(t : ℝ) * 2 ^ (n + 1)⌋₊ := by
                    apply Nat.le_floor; push_cast; rw [pow_succ]; linarith
                  have hu : ⌊(t : ℝ) * 2 ^ (n + 1)⌋₊ < 2 * m + 2 := by
                    rw [Nat.floor_lt (by positivity)]; push_cast; rw [pow_succ]; linarith
                  have hp : C * (9 / 10 : ℝ) ^ (n + 1) ≤ C * (9 / 10) ^ n := by
                    refine mul_le_mul_of_nonneg_left ?_ hC
                    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
                  rw [dist_comm, Real.dist_eq, e]
                  rcases Nat.eq_or_lt_of_le hl with h3 | h3
                  · simp only [f, ← h3, sub_self, abs_zero]; positivity
                  · have h4 : ⌊(t : ℝ) * 2 ^ (n + 1)⌋₊ = 2 * m + 1 := by omega
                    simp only [f, h4]
                    refine (hx (n + 1) (2 * m) ?_).trans hp
                    have := hfl t n ht
                    rw [pow_succ]
                    nlinarith [Nat.zero_le (2 ^ n)]
                have hex : ∀ t : ℝ≥0, ∃ l, Tendsto (fun n => f n t) atTop (𝓝 l) ∧
                    ∀ N n : ℕ, (t : ℝ) < N → N ≤ n → dist (f n t) l ≤ 10 * C * (9 / 10) ^ n := by
                  intro t
                  have hc : ∀ N : ℕ, (t : ℝ) < N → ∀ k, dist (f (N + k) t) (f (N + (k + 1)) t)
                      ≤ (C * (9 / 10) ^ N) * (9 / 10) ^ k := by
                    intro N hN k
                    have : (t : ℝ) < ((N + k : ℕ) : ℝ) := by
                      push_cast; have : (0:ℝ) ≤ k := by positivity
                      linarith
                    refine (hstep t (N + k) this).trans (le_of_eq ?_)
                    rw [pow_add]; ring
                  obtain ⟨N, hN⟩ := exists_nat_gt (t : ℝ)
                  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete
                    (cauchySeq_of_le_geometric (f := fun k => f (N + k) t) _ _ (by norm_num) (hc N hN))
                  have hl' : Tendsto (fun n => f n t) atTop (𝓝 l) := by
                    rw [← tendsto_add_atTop_iff_nat N]
                    simpa [add_comm] using hl
                  refine ⟨l, hl', ?_⟩
                  intro N' n hN' hn
                  have hn' : (t : ℝ) < n := hN'.trans_le (by exact_mod_cast hn)
                  have hl2 : Tendsto (fun k => f (n + k) t) atTop (𝓝 l) := by
                    have := (tendsto_add_atTop_iff_nat n).2 hl'
                    simpa [add_comm] using this
                  have := dist_le_of_le_geometric_of_tendsto (f := fun k => f (n + k) t) _ _ (by norm_num)
                    (hc n hn') hl2 0
                  simp only [add_zero, pow_zero, mul_one] at this
                  refine this.trans (le_of_eq ?_)
                  ring
                choose g hg1 hg2 using hex
                refine ⟨g, ?_, hg1⟩
                rw [Metric.continuous_iff]
                intro t ε hε
                obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) + 1)
                have hlim : Tendsto (fun n : ℕ => 21 * C * (9 / 10 : ℝ) ^ n) atTop (𝓝 0) := by
                  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (9 / 10 : ℝ))
                    (by norm_num) (by norm_num)).const_mul (21 * C)
                obtain ⟨n, hn1, hn2⟩ := ((hlim.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop N)).exists
                have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn2
                refine ⟨1 / 2 ^ n, by positivity, ?_⟩
                intro s hs
                rw [NNReal.dist_eq] at hs
                have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
                have hs1 : |(s : ℝ) - t| * 2 ^ n < 1 := by rwa [lt_div_iff₀ (by positivity)] at hs
                have hs2 : |(s : ℝ) - t| < 1 := hs.trans_le (by rw [div_le_one (by positivity)]; exact hpow)
                have hsN : (s : ℝ) < N := by have := (abs_lt.1 hs2).2; linarith
                have htN : (t : ℝ) < N := by linarith
                have hmid : dist (f n s) (f n t) ≤ C * (9 / 10) ^ n := by
                  rcases le_total s t with h | h
                  · rw [dist_comm, Real.dist_eq]
                    refine hnear s t n h (htN.trans_le hNn) ?_
                    have := neg_abs_le ((s : ℝ) - t)
                    nlinarith
                  · rw [Real.dist_eq]
                    refine hnear t s n h (hsN.trans_le hNn) ?_
                    have := le_abs_self ((s : ℝ) - t)
                    nlinarith
                have h1 := hg2 s N n hsN hn2
                have h2 := hg2 t N n htN hn2
                calc dist (g s) (g t) ≤ dist (g s) (f n s) + dist (f n s) (f n t) + dist (f n t) (g t) :=
                      dist_triangle4 _ _ _ _
                  _ ≤ 10 * C * (9 / 10) ^ n + C * (9 / 10) ^ n + 10 * C * (9 / 10) ^ n := by
                      rw [dist_comm (g s)]; gcongr
                  _ = 21 * C * (9 / 10) ^ n := by ring
                  _ < ε := hn1
              classical
              obtain ⟨Ω, mΩ, P, X, hP, hX, hXm⟩ := A2
              obtain ⟨M, hM⟩ := B0
              have h4 := hM Ω mΩ P X hX
              obtain ⟨s, hsP, hsm, hs⟩ := (B1 M Ω P X hXm h4).exists_measurable_mem
              let F : ℕ → ℝ≥0 → Ω → ℝ := fun n t =>
                s.indicator (X ((⌊(t : ℝ) * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n))
              have hFm : ∀ n t, Measurable (F n t) := fun n t => (hXm _).indicator hsm
              have hex : ∀ ω, ∃ g : ℝ≥0 → ℝ, Continuous g ∧
                  ∀ t, Tendsto (fun n => F n t ω) atTop (𝓝 (g t)) := by
                intro ω
                by_cases hω : ω ∈ s
                · obtain ⟨C, hC, hb⟩ := hs ω hω
                  obtain ⟨g, hg, hgt⟩ := B2 (fun t => X t ω) C hC hb
                  refine ⟨g, hg, fun t => ?_⟩
                  simpa [F, hω] using hgt t
                · exact ⟨fun _ => 0, continuous_const, fun t => by simp [F, hω]⟩
              choose g hgc hgt using hex
              have hgm : ∀ t, Measurable (fun ω => g ω t) := fun t =>
                measurable_of_tendsto_metrizable (fun n => hFm n t) (tendsto_pi_nhds.2 fun ω => hgt ω t)
              have hmod : ∀ t, ∀ᵐ ω ∂P, g ω t = X t ω := by
                intro t
                have hb : ∀ n : ℕ, ∫⁻ ω, ‖F n t ω - X t ω‖ₑ ^ 4 ∂P ≤ (((1 / 2 ^ n) ^ 2 * M : ℝ≥0) : ℝ≥0∞) := by
                  intro n
                  have : ∫⁻ ω, ‖F n t ω - X t ω‖ₑ ^ 4 ∂P
                      = ∫⁻ ω, ‖X ((⌊(t : ℝ) * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n) ω - X t ω‖ₑ ^ 4 ∂P := by
                    refine lintegral_congr_ae ?_
                    filter_upwards [hsP] with ω hω
                    simp [F, hω]
                  rw [this, h4]
                  refine ENNReal.coe_le_coe.2 ?_
                  refine mul_le_mul_left (pow_le_pow_left₀ zero_le ?_ 2) _
                  rw [← NNReal.coe_le_coe, coe_nndist, Real.dist_eq]
                  push_cast
                  have h1 : ((⌊(t : ℝ) * 2 ^ n⌋₊ : ℝ)) ≤ t * 2 ^ n := Nat.floor_le (by positivity)
                  have h2 : (t : ℝ) * 2 ^ n < ⌊(t : ℝ) * 2 ^ n⌋₊ + 1 := Nat.lt_floor_add_one _
                  have hp : (0 : ℝ) < 2 ^ n := by positivity
                  have e : ((⌊(t : ℝ) * 2 ^ n⌋₊ : ℝ)) / 2 ^ n - t = (⌊(t : ℝ) * 2 ^ n⌋₊ - t * 2 ^ n) / 2 ^ n := by
                    field_simp
                  rw [e, abs_div, abs_of_pos hp]
                  refine div_le_div_of_nonneg_right ?_ hp.le
                  rw [abs_le]; constructor <;> linarith
                have hlim : Tendsto (fun n : ℕ => ∫⁻ ω, ‖F n t ω - X t ω‖ₑ ^ 4 ∂P) atTop (𝓝 0) := by
                  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
                    (fun _ => zero_le) hb
                  rw [← ENNReal.coe_zero, ENNReal.tendsto_coe, ← NNReal.tendsto_coe]
                  have h1 : Tendsto (fun n : ℕ => ((1 / 4 : ℝ)) ^ n * M) atTop (𝓝 (0 * M)) :=
                    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
                  rw [zero_mul] at h1
                  refine h1.congr fun n => ?_
                  push_cast
                  rw [div_pow, div_pow, one_pow, one_pow, ← pow_mul, mul_comm n 2, pow_mul]
                  norm_num
                have hz : ∫⁻ ω, ‖g ω t - X t ω‖ₑ ^ 4 ∂P = 0 := by
                  refine le_antisymm ?_ zero_le
                  have hF := lintegral_liminf_le (μ := P) (u := (atTop : Filter ℕ)) (f := fun n ω => ‖F n t ω - X t ω‖ₑ ^ 4)
                    (fun n => by have := hFm n t; have := hXm t; fun_prop)
                  rw [hlim.liminf_eq] at hF
                  refine le_trans (le_of_eq ?_) hF
                  refine lintegral_congr fun ω => ?_
                  have : Tendsto (fun n => ‖F n t ω - X t ω‖ₑ ^ 4) atTop (𝓝 (‖g ω t - X t ω‖ₑ ^ 4)) := by
                    have h0 := ((hgt ω t).sub_const (X t ω)).enorm
                    exact ((ENNReal.continuous_pow 4).tendsto _).comp h0
                  exact (Tendsto.liminf_eq (f := (atTop : Filter ℕ)) this).symm
                rw [lintegral_eq_zero_iff (by have := hgm t; have := hXm t; fun_prop)] at hz
                filter_upwards [hz] with ω hω
                simpa [sub_eq_zero] using hω
              refine ⟨Ω, mΩ, P, fun t ω => g ω t - g ω 0, hP, ⟨⟨?_, ?_⟩, ?_, ?_⟩, fun ω => sub_self _⟩
              · refine hX.congr fun t => ?_
                filter_upwards [hmod t, hmod 0, hX.eval_zero_ae_eq_zero] with ω h1 h2 h3
                rw [h1, h2, h3, sub_zero]
              · exact Eventually.of_forall fun ω => (hgc ω).sub continuous_const
              · exact fun t => (hgm t).sub (hgm 0)
              · exact fun ω => (hgc ω).sub continuous_const
          have P2b (hBM : ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (B : ℝ≥0 → Ω' → ℝ),
              IsProbabilityMeasure P' ∧ IsStandardBM P' B ∧ ∀ ω, B 0 ω = 0)
              (μ c2 : ℝ) (hμ : 0 < μ) (hc2 : 0 ≤ c2) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
              ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (B1 B2 b : ℝ≥0 → Ω' → ℝ)
                (X0 : Ω' → ℝ), IsProbabilityMeasure P' ∧ IsStandardBM P' B1 ∧ IsStandardBM P' B2 ∧
                IsStandardBM P' b ∧ (∀ ω, B1 0 ω = 0) ∧ (∀ ω, B2 0 ω = 0) ∧ (∀ ω, b 0 ω = 0) ∧
                Measurable X0 ∧ P'.map X0 = ν ∧
                IndepFun X0 (fun ω (t : ℝ≥0) => b t ω) P' ∧
                (∀ ω (t : ℝ≥0), Real.sqrt (μ * (1 + c2)) * b t ω =
                  Real.sqrt c2 * B1 (μ.toNNReal * t) ω - B2 (μ.toNNReal * t) ω) ∧
                IndepFun (fun ω (t : ℝ≥0) => B1 t ω) (fun ω => ((fun t : ℝ≥0 => B2 t ω), X0 ω)) P' ∧
                IndepFun (fun ω (t : ℝ≥0) => B2 t ω) X0 P' := by
            clear h0 hsys P1 P2a
            as_aux_lemma =>
              obtain ⟨Ω₀, mΩ₀, P₀, B, hP₀, ⟨hB, hBm, hBc⟩, hB0⟩ := hBM
              -- linear combination of two independent pre-Brownian motions
              have key : ∀ (Ω' : Type) (_ : MeasurableSpace Ω') (P : Measure Ω') (W1 W2 : ℝ≥0 → Ω' → ℝ)
                  (α β : ℝ), IsPreBrownianReal W1 P → IsPreBrownianReal W2 P →
                  IndepFun (fun ω (t : ℝ≥0) => W1 t ω) (fun ω (t : ℝ≥0) => W2 t ω) P →
                  α ^ 2 + β ^ 2 = 1 →
                  IsPreBrownianReal (fun t ω => α * W1 t ω + β * W2 t ω) P := by
                intro Ω' _ P W1 W2 α β h1 h2 hind hab
                have hP : IsProbabilityMeasure P := h1.isGaussianProcess.isProbabilityMeasure
                have hl1 : ∀ t, MemLp (W1 t) 2 P := fun t =>
                  (h1.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
                have hl2 : ∀ t, MemLp (W2 t) 2 P := fun t =>
                  (h2.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
                refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ (fun t => ?_) (fun s t hst => ?_)
                · constructor
                  intro I
                  have hi : IndepFun (fun ω => I.restrict (W1 · ω)) (fun ω => I.restrict (W2 · ω)) P :=
                    hind.comp (φ := fun f : ℝ≥0 → ℝ => I.restrict f) (ψ := fun f : ℝ≥0 → ℝ => I.restrict f)
                      (by fun_prop) (by fun_prop)
                  have hj := hi.hasGaussianLaw (h1.isGaussianProcess.hasGaussianLaw I)
                    (h2.isGaussianProcess.hasGaussianLaw I)
                  exact hj.map_fun (α • ContinuousLinearMap.fst ℝ (I → ℝ) (I → ℝ) +
                    β • ContinuousLinearMap.snd ℝ (I → ℝ) (I → ℝ))
                · rw [integral_add ((h1.integrable_eval t).const_mul α) ((h2.integrable_eval t).const_mul β),
                    integral_const_mul, integral_const_mul, h1.integral_eval, h2.integral_eval]
                  simp
                · have e12 : ∀ s t, cov[W1 s, W2 t; P] = 0 := fun s t =>
                    IndepFun.covariance_eq_zero (hind.comp (φ := fun f : ℝ≥0 → ℝ => f s)
                      (ψ := fun f : ℝ≥0 → ℝ => f t) (by fun_prop) (by fun_prop)) (hl1 s) (hl2 t)
                  have e21 : ∀ s t, cov[W2 s, W1 t; P] = 0 := fun s t => by
                    rw [covariance_comm]; exact e12 t s
                  have hs : ∀ t, (fun ω => α * W1 t ω + β * W2 t ω) = α • W1 t + β • W2 t := fun t => rfl
                  rw [hs, hs, covariance_add_left ((hl1 s).const_smul α) ((hl2 s).const_smul β)
                      (((hl1 t).const_smul α).add ((hl2 t).const_smul β)),
                    covariance_add_right ((hl1 s).const_smul α) ((hl1 t).const_smul α) ((hl2 t).const_smul β),
                    covariance_add_right ((hl2 s).const_smul β) ((hl1 t).const_smul α) ((hl2 t).const_smul β)]
                  simp only [covariance_smul_left, covariance_smul_right, e12, e21, h1.covariance_eval,
                    h2.covariance_eval, min_eq_left hst]
                  linear_combination (s : ℝ) * hab
              -- transfer along a measure preserving map
              have trans : ∀ (Ω' : Type) (_ : MeasurableSpace Ω') (P : Measure Ω') (f : Ω' → Ω₀),
                  MeasurePreserving f P P₀ → IsStandardBM P (fun t ω => B t (f ω)) := by
                intro Ω' _ P f hf
                refine ⟨⟨⟨fun I => (hB.hasLaw I).comp hf.hasLaw⟩, ?_⟩, fun t => (hBm t).comp hf.measurable,
                  fun ω => hBc (f ω)⟩
                exact Eventually.of_forall fun ω => hBc (f ω)
              have hpath : Measurable (fun ω (t : ℝ≥0) => B t ω) := measurable_pi_iff.2 hBm
              set P' : Measure (Ω₀ × Ω₀ × ℝ) := P₀.prod (P₀.prod ν) with hP'
              have mp1 : MeasurePreserving (fun ω : Ω₀ × Ω₀ × ℝ => ω.1) P' P₀ := measurePreserving_fst
              have mp2 : MeasurePreserving (fun ω : Ω₀ × Ω₀ × ℝ => ω.2.1) P' P₀ :=
                measurePreserving_fst.comp (measurePreserving_snd (μ := P₀) (ν := P₀.prod ν))
              have mp3 : MeasurePreserving (fun ω : Ω₀ × Ω₀ × ℝ => ω.2.2) P' ν :=
                measurePreserving_snd.comp (measurePreserving_snd (μ := P₀) (ν := P₀.prod ν))
              have mp4 : MeasurePreserving (fun ω : Ω₀ × Ω₀ × ℝ => (ω.2.2, (ω.1, ω.2.1))) P'
                  (ν.prod (P₀.prod P₀)) :=
                Measure.measurePreserving_swap.comp (measurePreserving_prodAssoc P₀ P₀ ν).symm
              have mp5 : MeasurePreserving (fun ω : Ω₀ × Ω₀ × ℝ => (ω.1, ω.2.1)) P' (P₀.prod P₀) :=
                measurePreserving_snd.comp mp4
              have hX12 : IndepFun (fun ω : Ω₀ × Ω₀ × ℝ => ω.2.2)
                  (fun ω : Ω₀ × Ω₀ × ℝ => (ω.1, ω.2.1)) P' := by
                rw [indepFun_iff_map_prod_eq_prod_map_map mp3.measurable.aemeasurable
                  mp5.measurable.aemeasurable, mp3.map_eq, mp5.map_eq, mp4.map_eq]
              have hB1 := trans _ _ P' _ mp1
              have hB2 := trans _ _ P' _ mp2
              have hI1 : IndepFun (fun (ω : Ω₀ × Ω₀ × ℝ) (t : ℝ≥0) => B t ω.1)
                  (fun ω : Ω₀ × Ω₀ × ℝ => ((fun t : ℝ≥0 => B t ω.2.1), ω.2.2)) P' :=
                indepFun_prod (X := fun ω (t : ℝ≥0) => B t ω)
                  (Y := fun ω : Ω₀ × ℝ => ((fun t : ℝ≥0 => B t ω.1), ω.2)) hpath
                  ((hpath.comp measurable_fst).prodMk measurable_snd)
              have hI2 : IndepFun (fun (ω : Ω₀ × Ω₀ × ℝ) (t : ℝ≥0) => B t ω.2.1)
                  (fun ω : Ω₀ × Ω₀ × ℝ => ω.2.2) P' :=
                (hX12.comp (φ := fun x : ℝ => x) (ψ := fun p : Ω₀ × Ω₀ => fun t : ℝ≥0 => B t p.2)
                  measurable_id (hpath.comp measurable_snd)).symm
              have hI12 : IndepFun (fun (ω : Ω₀ × Ω₀ × ℝ) (t : ℝ≥0) => B t ω.1)
                  (fun (ω : Ω₀ × Ω₀ × ℝ) (t : ℝ≥0) => B t ω.2.1) P' :=
                hI1.comp (φ := fun x => x) (ψ := Prod.fst) measurable_id measurable_fst
              have hc1 : 0 < 1 + c2 := by linarith
              have hm0 : μ.toNNReal ≠ 0 := by simpa using hμ
              have hmc : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
              have hsm : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
              have hsc : Real.sqrt (1 + c2) ≠ 0 := (Real.sqrt_pos.2 hc1).ne'
              have hsc2 : Real.sqrt (1 + c2) ^ 2 = 1 + c2 := Real.sq_sqrt hc1.le
              have hcc2 : Real.sqrt c2 ^ 2 = c2 := Real.sq_sqrt hc2
              have hm1 := hB1.1.toIsPreBrownianReal.smul hm0
              have hm2 := hB2.1.toIsPreBrownianReal.smul hm0
              have hmap : Measurable (fun (f : ℝ≥0 → ℝ) (t : ℝ≥0) =>
                  (Real.sqrt (μ.toNNReal : ℝ))⁻¹ * f (μ.toNNReal * t)) :=
                measurable_pi_iff.2 fun t => (measurable_pi_apply _).const_mul _
              have hb := key _ _ P' _ _ (Real.sqrt c2 / Real.sqrt (1 + c2)) (-1 / Real.sqrt (1 + c2)) hm1 hm2
                (hI12.comp hmap hmap) (by rw [div_pow, div_pow, hsc2, hcc2]; field_simp; ring)
              have hbm : ∀ t : ℝ≥0, Measurable (fun p : Ω₀ × Ω₀ =>
                  Real.sqrt c2 / Real.sqrt (1 + c2) *
                    ((Real.sqrt (μ.toNNReal : ℝ))⁻¹ * B (μ.toNNReal * t) p.1) +
                  -1 / Real.sqrt (1 + c2) *
                    ((Real.sqrt (μ.toNNReal : ℝ))⁻¹ * B (μ.toNNReal * t) p.2)) := fun t =>
                (((hBm _).comp measurable_fst).const_mul _ |>.const_mul _).add
                  (((hBm _).comp measurable_snd).const_mul _ |>.const_mul _)
              have hbc : ∀ ω : Ω₀ × Ω₀ × ℝ, Continuous (fun t : ℝ≥0 =>
                  Real.sqrt c2 / Real.sqrt (1 + c2) *
                    ((Real.sqrt (μ.toNNReal : ℝ))⁻¹ * B (μ.toNNReal * t) ω.1) +
                  -1 / Real.sqrt (1 + c2) *
                    ((Real.sqrt (μ.toNNReal : ℝ))⁻¹ * B (μ.toNNReal * t) ω.2.1)) := by
                intro ω
                have h1 := (hBc ω.1).comp (continuous_const_mul μ.toNNReal)
                have h2 := (hBc ω.2.1).comp (continuous_const_mul μ.toNNReal)
                exact ((h1.const_mul _).const_mul _).add ((h2.const_mul _).const_mul _)
              refine ⟨Ω₀ × Ω₀ × ℝ, inferInstance, P', fun t ω => B t ω.1, fun t ω => B t ω.2.1, _,
                fun ω => ω.2.2, inferInstance, hB1, hB2,
                ⟨⟨hb, Eventually.of_forall hbc⟩, fun t => (hbm t).comp mp5.measurable, hbc⟩,
                fun ω => hB0 _, fun ω => hB0 _, fun ω => by simp [hB0], mp3.measurable, mp3.map_eq,
                hX12.comp (φ := fun x : ℝ => x) measurable_id (measurable_pi_iff.2 hbm), ?_, hI1, hI2⟩
              intro ω t
              simp only [hmc]
              rw [Real.sqrt_mul hμ.le]
              field_simp
              try ring
          have P3 {Ω : Type u_1} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (ξ : ℕ → ℕ → Ω → ℝ) (σ2 : ℝ)
              (hm : ∀ n j, 1 ≤ n → Measurable (ξ n j)) (hi : ∀ n, 1 ≤ n → iIndepFun (ξ n) P)
              (hid : ∀ n j, 1 ≤ n → IdentDistrib (ξ n j) (ξ n 0) P P)
              (hL3 : ∀ n, 1 ≤ n → MemLp (ξ n 0) 3 P) (hmean : ∀ n, 1 ≤ n → ∫ ω, ξ n 0 ω ∂P = 0)
              (hvar : Tendsto (fun n => variance (ξ n 0) P) atTop (𝓝 σ2))
              (hthird : ∃ K : ℝ, ∀ n, 1 ≤ n → ∫ ω, |ξ n 0 ω| ^ 3 ∂P ≤ K)
              :
          ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ θ : ℝ, Tendsto (fun n : ℕ => ∫ ω, Complex.exp (Complex.I * θ *
                (((∑ j ∈ Finset.Ico ⌊n * s⌋₊ ⌊n * t⌋₊, ξ n j ω) / Real.sqrt n : ℝ) : ℂ)) ∂P) atTop
                (𝓝 (Complex.exp (-((t - s) * σ2 * θ ^ 2 / 2 : ℝ))))
          := by
            clear h0 hsys P1 P2a P2b
            as_aux_lemma =>
              have hexp : ∀ y : ℝ, ‖Complex.exp (y * Complex.I) - (1 + y * Complex.I - y^2/2)‖ ≤ 4 * |y|^3 := by
                intro y
                rcases le_or_gt |y| 1 with h | h
                · have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp (y * Complex.I) 3
                  have e : ∑ m ∈ Finset.range 3, ((y:ℂ) * Complex.I)^m / (m.factorial : ℂ)
                      = 1 + y * Complex.I - y^2/2 := by
                    simp [Finset.sum_range_succ, mul_pow, Nat.factorial]; ring
                  rw [e] at h1
                  have n1 : ‖(y:ℂ) * Complex.I‖ = |y| := by simp
                  rw [n1] at h1
                  refine h1.trans ?_
                  have : Real.exp |y| ≤ 4 := (Real.exp_le_exp.2 h).trans (by linarith [Real.exp_one_lt_d9])
                  nlinarith [pow_nonneg (abs_nonneg y) 3]
                · have a1 : ‖Complex.exp (y * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I y
                  have a2 : ‖(1 + y * Complex.I - y^2/2 : ℂ)‖ ≤ 1 + |y| + |y|^2/2 := by
                    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_) <;> simp
                  refine (norm_sub_le _ _).trans ?_
                  rw [a1]
                  have b1 : |y|^2 ≤ |y|^3 := pow_le_pow_right₀ h.le (by norm_num)
                  have b2 : |y| ≤ |y|^2 := by nlinarith
                  linarith
              have hpow : ∀ (a : ℕ → ℂ) (k : ℕ → ℕ) (c : ℂ), Tendsto a atTop (𝓝 0) →
                  Tendsto (fun n => (k n : ℂ) * a n) atTop (𝓝 c) →
                  Tendsto (fun n => (1 + a n) ^ (k n)) atTop (𝓝 (Complex.exp c)) := by
                intro a k c ha hk
                have hO := Complex.log_sub_self_isBigO.comp_tendsto ha
                have h1 : Tendsto (fun n => (k n : ℂ) * (Complex.log (1 + a n) - a n)) atTop (𝓝 0) := by
                  have h2 : (fun n => (k n : ℂ) * (Complex.log (1 + a n) - a n)) =O[atTop]
                      (fun n => (k n : ℂ) * (a n)^2) := (Asymptotics.isBigO_refl _ _).mul hO
                  refine h2.trans_tendsto ?_
                  have := hk.mul ha
                  rw [mul_zero] at this
                  refine this.congr fun n => by ring
                have h3 : Tendsto (fun n => (k n : ℂ) * Complex.log (1 + a n)) atTop (𝓝 c) := by
                  have := h1.add hk
                  rw [zero_add] at this
                  refine this.congr fun n => by ring
                refine ((Complex.continuous_exp.tendsto _).comp h3).congr' ?_
                filter_upwards [ha.eventually_ne (show (0:ℂ) ≠ -1 by simp)] with n hn
                have hne : 1 + a n ≠ 0 := by
                  intro h
                  apply hn
                  linear_combination h
                simp only [Function.comp]
                rw [Complex.exp_nat_mul, Complex.exp_log hne]
              have hbound : ∃ K : ℝ, ∀ n, 1 ≤ n → ∀ x : ℝ,
                  ‖charFun (P.map (ξ n 0)) x - (1 - x^2 * variance (ξ n 0) P / 2 : ℝ)‖ ≤ 4 * |x|^3 * K := by
                obtain ⟨K, hK⟩ := hthird
                refine ⟨K, fun n hn x => ?_⟩
                have hL := hL3 n hn
                have i1 : Integrable (ξ n 0) P := hL.integrable (by norm_num)
                have i2 : Integrable (fun ω => ξ n 0 ω ^ 2) P :=
                  (hL.mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 3)).integrable_sq
                have i3 : Integrable (fun ω => |ξ n 0 ω| ^ 3) P := by
                  have := hL.integrable_norm_pow (p := 3) (by norm_num)
                  simpa using this
                have hv : variance (ξ n 0) P = ∫ ω, ξ n 0 ω ^ 2 ∂P :=
                  variance_of_integral_eq_zero (hm n 0 hn).aemeasurable (hmean n hn)
                have e1 : charFun (P.map (ξ n 0)) x = ∫ ω, Complex.exp (((x * ξ n 0 ω : ℝ) : ℂ) * Complex.I) ∂P := by
                  rw [charFun_apply_real, integral_map (hm n 0 hn).aemeasurable (by fun_prop)]
                  simp
                have ie : Integrable (fun ω => Complex.exp (((x * ξ n 0 ω : ℝ) : ℂ) * Complex.I)) P := by
                  refine Integrable.of_bound (C := 1) ?_ ?_
                  · have := hm n 0 hn
                    exact Measurable.aestronglyMeasurable (by fun_prop)
                  · exact Eventually.of_forall fun ω => (Complex.norm_exp_ofReal_mul_I _).le
                have j1 : Integrable (fun ω => ((x * ξ n 0 ω : ℝ) : ℂ) * Complex.I) P :=
                  ((i1.const_mul x).ofReal (𝕜 := ℂ)).mul_const _
                have j2 : Integrable (fun ω => (((x * ξ n 0 ω)^2/2 : ℝ) : ℂ)) P := by
                  refine Integrable.ofReal (𝕜 := ℂ) ?_
                  have := (i2.const_mul (x^2)).div_const 2
                  refine this.congr (Eventually.of_forall fun ω => ?_)
                  show x^2 * ξ n 0 ω ^ 2 / 2 = (x * ξ n 0 ω)^2/2
                  ring
                have j0 : Integrable (fun ω : Ω => (1:ℂ)) P := integrable_const _
                have j01 : Integrable (fun ω => 1 + ((x * ξ n 0 ω : ℝ) : ℂ) * Complex.I) P := j0.add j1
                have j012 : Integrable (fun ω => 1 + ((x * ξ n 0 ω : ℝ) : ℂ) * Complex.I
                  - (((x * ξ n 0 ω)^2/2 : ℝ) : ℂ)) P := j01.sub j2
                have e2 : ((1 - x^2 * variance (ξ n 0) P / 2 : ℝ) : ℂ) =
                    ∫ ω, (1 + ((x * ξ n 0 ω : ℝ) : ℂ) * Complex.I - (((x * ξ n 0 ω)^2/2 : ℝ) : ℂ)) ∂P := by
                  rw [integral_sub j01 j2, integral_add j0 j1, integral_mul_const, integral_complex_ofReal,
                    integral_complex_ofReal, integral_const_mul, hmean n hn, hv]
                  have : ∫ ω, (x * ξ n 0 ω)^2/2 ∂P = x^2 * (∫ ω, ξ n 0 ω ^ 2 ∂P) / 2 := by
                    rw [integral_div]
                    simp_rw [mul_pow]
                    rw [integral_const_mul]
                  rw [this]
                  simp
                rw [e1, e2, ← integral_sub ie j012]
                calc _ ≤ ∫ ω, 4 * |x|^3 * |ξ n 0 ω|^3 ∂P := by
                      refine norm_integral_le_of_norm_le (i3.const_mul _) (Eventually.of_forall fun ω => ?_)
                      have := hexp (x * ξ n 0 ω)
                      rw [abs_mul, mul_pow] at this
                      push_cast at this ⊢
                      linarith
                  _ = 4 * |x|^3 * ∫ ω, |ξ n 0 ω|^3 ∂P := integral_const_mul _ _
                  _ ≤ _ := mul_le_mul_of_nonneg_left (hK n hn) (by positivity)
              intro s t hs hst θ
              have hcf : ∀ n : ℕ, 1 ≤ n → ∫ ω, Complex.exp (Complex.I * θ *
                  (((∑ j ∈ Finset.Ico ⌊n * s⌋₊ ⌊n * t⌋₊, ξ n j ω) / Real.sqrt n : ℝ) : ℂ)) ∂P
                  = (charFun (P.map (ξ n 0)) ((Real.sqrt n)⁻¹ * θ)) ^ (⌊n * t⌋₊ - ⌊n * s⌋₊) := by
                intro n hn
                have mX : ∀ j, AEMeasurable (ξ n j) P := fun j => (hm n j hn).aemeasurable
                have h1 := ((hi n hn).restrict (Finset.Ico ⌊n * s⌋₊ ⌊n * t⌋₊)).charFun_map_fun_finsetSum_eq_prod
                  (fun j _ => mX j)
                have h2 := congrFun h1 ((Real.sqrt n)⁻¹ * θ)
                rw [Finset.prod_apply] at h2
                have h3 : ∀ j, P.map (ξ n j) = P.map (ξ n 0) := fun j => (hid n j hn).map_eq
                simp only [h3, Finset.prod_const, Nat.card_Ico] at h2
                rw [← h2, charFun_apply_real, integral_map
                  (Finset.aemeasurable_fun_sum _ fun _ _ => mX _) (by fun_prop)]
                congr 1
                ext ω
                congr 1
                push_cast
                ring
              have hna : Tendsto (fun n : ℕ => (n : ℂ) * (charFun (P.map (ξ n 0)) ((Real.sqrt n)⁻¹ * θ) - 1))
                  atTop (𝓝 ((-(σ2 * θ^2 / 2) : ℝ) : ℂ)) := by
                obtain ⟨K, hK⟩ := hbound
                have hs0 : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
                  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
                have t1 : Tendsto (fun n : ℕ => ((-(variance (ξ n 0) P * θ^2 / 2) : ℝ) : ℂ)) atTop
                    (𝓝 ((-(σ2 * θ^2 / 2) : ℝ) : ℂ)) :=
                  (Complex.continuous_ofReal.tendsto _).comp (((hvar.mul_const _).div_const _).neg)
                have t2 : Tendsto (fun n : ℕ => (n : ℂ) * (charFun (P.map (ξ n 0)) ((Real.sqrt n)⁻¹ * θ) - 1)
                    - ((-(variance (ξ n 0) P * θ^2 / 2) : ℝ) : ℂ)) atTop (𝓝 0) := by
                  refine squeeze_zero_norm' (a := fun n : ℕ => (Real.sqrt n)⁻¹ * (4 * |θ|^3 * K)) ?_ ?_
                  · filter_upwards [eventually_ge_atTop 1] with n hn
                    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
                    have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
                    have hsp : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
                    have hxx : (n : ℝ) * ((Real.sqrt n)⁻¹ * θ)^2 = θ^2 := by
                      rw [mul_pow, inv_pow, hsq]; field_simp
                    have e : (n : ℂ) * (charFun (P.map (ξ n 0)) ((Real.sqrt n)⁻¹ * θ) - 1)
                        - ((-(variance (ξ n 0) P * θ^2 / 2) : ℝ) : ℂ)
                        = ((n:ℝ) : ℂ) * (charFun (P.map (ξ n 0)) ((Real.sqrt n)⁻¹ * θ)
                          - (1 - ((Real.sqrt n)⁻¹ * θ)^2 * variance (ξ n 0) P / 2 : ℝ)) := by
                      rw [← hxx]
                      push_cast
                      ring
                    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hn0.le]
                    refine (mul_le_mul_of_nonneg_left (hK n hn _) hn0.le).trans (le_of_eq ?_)
                    rw [abs_mul, abs_of_pos (inv_pos.2 hsp)]
                    generalize Real.sqrt n = r at *
                    rw [← hsq]
                    field_simp
                  · simpa using hs0.mul_const (4 * |θ|^3 * K)
                have := t2.add t1
                rw [zero_add] at this
                refine this.congr fun n => by ring
              have hinv : Tendsto (fun n : ℕ => ((n : ℂ))⁻¹) atTop (𝓝 0) := by
                have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_nhds_zero_nat
                refine (by simpa using this : Tendsto _ _ _).congr fun n => by simp
              have ha0 : Tendsto (fun n : ℕ => charFun (P.map (ξ n 0)) ((Real.sqrt n)⁻¹ * θ) - 1)
                  atTop (𝓝 0) := by
                have := hinv.mul hna
                rw [zero_mul] at this
                refine this.congr' ?_
                filter_upwards [eventually_ge_atTop 1] with n hn
                have : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
                field_simp
              have hkn : Tendsto (fun n : ℕ => (((⌊n * t⌋₊ - ⌊n * s⌋₊ : ℕ) : ℝ) / n)) atTop (𝓝 (t - s)) := by
                have f : ∀ u : ℝ, 0 ≤ u → Tendsto (fun n : ℕ => ((⌊n * u⌋₊ : ℝ) / n)) atTop (𝓝 u) := by
                  intro u hu
                  have := (tendsto_nat_floor_mul_div_atTop (R := ℝ) hu).comp tendsto_natCast_atTop_atTop
                  refine this.congr fun n => ?_
                  simp [mul_comm]
                refine ((f t (hs.trans hst)).sub (f s hs)).congr fun n => ?_
                have : ⌊n * s⌋₊ ≤ ⌊n * t⌋₊ :=
                  Nat.floor_le_floor (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n))
                rw [Nat.cast_sub this, sub_div]
              have hka : Tendsto (fun n : ℕ => ((⌊n * t⌋₊ - ⌊n * s⌋₊ : ℕ) : ℂ) *
                  (charFun (P.map (ξ n 0)) ((Real.sqrt n)⁻¹ * θ) - 1)) atTop
                  (𝓝 ((-((t - s) * σ2 * θ ^ 2 / 2) : ℝ) : ℂ)) := by
                have := ((Complex.continuous_ofReal.tendsto _).comp hkn).mul hna
                have e : ((t - s : ℝ) : ℂ) * ((-(σ2 * θ^2 / 2) : ℝ) : ℂ)
                    = ((-((t - s) * σ2 * θ ^ 2 / 2) : ℝ) : ℂ) := by push_cast; ring
                rw [e] at this
                refine this.congr' ?_
                filter_upwards [eventually_ge_atTop 1] with n hn
                have : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
                simp only [Function.comp, Complex.ofReal_div, Complex.ofReal_natCast]
                field_simp
              have hfin := hpow _ _ _ ha0 hka
              have hlim : Complex.exp (-((t - s) * σ2 * θ ^ 2 / 2 : ℝ))
                  = Complex.exp ((-((t - s) * σ2 * θ ^ 2 / 2) : ℝ) : ℂ) := by
                push_cast; rfl
              rw [hlim]
              refine hfin.congr' ?_
              filter_upwards [eventually_ge_atTop 1] with n hn
              rw [hcf n hn, add_sub_cancel]
          have P4 {Ω : Type u_1} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (ξ : ℕ → ℕ → Ω → ℝ) (σ2 : ℝ)
              (hm : ∀ n j, 1 ≤ n → Measurable (ξ n j)) (hi : ∀ n, 1 ≤ n → iIndepFun (ξ n) P)
              (hid : ∀ n j, 1 ≤ n → IdentDistrib (ξ n j) (ξ n 0) P P)
              (hL3 : ∀ n, 1 ≤ n → MemLp (ξ n 0) 3 P) (hmean : ∀ n, 1 ≤ n → ∫ ω, ξ n 0 ω ∂P = 0)
              (hvar : Tendsto (fun n => variance (ξ n 0) P) atTop (𝓝 σ2))
              (hthird : ∃ K : ℝ, ∀ n, 1 ≤ n → ∫ ω, |ξ n 0 ω| ^ 3 ∂P ≤ K)
              (hclt : 
          ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ θ : ℝ, Tendsto (fun n : ℕ => ∫ ω, Complex.exp (Complex.I * θ *
                (((∑ j ∈ Finset.Ico ⌊n * s⌋₊ ⌊n * t⌋₊, ξ n j ω) / Real.sqrt n : ℝ) : ℂ)) ∂P) atTop
                (𝓝 (Complex.exp (-((t - s) * σ2 * θ ^ 2 / 2 : ℝ))))
              ) :
          ∀ (T : ℕ) (ε δ : ℝ), 0 < ε → 0 < δ → ∃ m0 : ℕ, 1 ≤ m0 ∧ ∀ m : ℕ, m0 ≤ m → ∀ᶠ n : ℕ in atTop,
                P {ω | ∃ l < T * m, ∃ k : ℕ, ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊ ≤ k ∧
                  k ≤ ⌊(n : ℝ) * (((l + 1 : ℕ) : ℝ) / m)⌋₊ ∧
                  ε < |(∑ j ∈ Finset.Ico ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊ k, ξ n j ω) / Real.sqrt n|} ≤ ENNReal.ofReal δ
          := by
            clear h0 hsys P1 P2a P2b P3
            as_aux_lemma =>
              have hOtt : ∀ (X : ℕ → Ω → ℝ) (_ : ∀ j, Measurable (X j)) (_ : iIndepFun X P) (a b : ℕ) (x : ℝ)
                  (_ : ∀ k, a ≤ k → k ≤ b → (1/2 : ℝ≥0∞) ≤ P {ω | |∑ j ∈ Finset.Ico k b, X j ω| < x / 2}),
                  P {ω | ∃ k, a ≤ k ∧ k ≤ b ∧ x < |∑ j ∈ Finset.Ico a k, X j ω|} ≤
                    2 * P {ω | x / 2 ≤ |∑ j ∈ Finset.Ico a b, X j ω|} := by
                intro X hX hind a b x hG
                set E : ℕ → Set Ω := fun k => {ω | x < |∑ j ∈ Finset.Ico a k, X j ω| ∧
                  ∀ i ∈ Finset.Ico a k, |∑ j ∈ Finset.Ico a i, X j ω| ≤ x} with hE
                set G : ℕ → Set Ω := fun k => {ω | |∑ j ∈ Finset.Ico k b, X j ω| < x / 2} with hGd
                have hSm : ∀ c d, Measurable (fun ω => ∑ j ∈ Finset.Ico c d, X j ω) := fun c d =>
                  Finset.measurable_sum _ (fun j _ => hX j)
                have hGm : ∀ k, MeasurableSet (G k) := fun k =>
                  measurableSet_lt (hSm k b).abs measurable_const
                have hEm : ∀ k, MeasurableSet (E k) := by
                  intro k
                  refine (measurableSet_lt measurable_const (hSm a k).abs).inter ?_
                  have : {ω | ∀ i ∈ Finset.Ico a k, |∑ j ∈ Finset.Ico a i, X j ω| ≤ x} =
                    ⋂ i ∈ Finset.Ico a k, {ω | |∑ j ∈ Finset.Ico a i, X j ω| ≤ x} := by
                    ext ω; simp
                  change MeasurableSet {ω | ∀ i ∈ Finset.Ico a k, |∑ j ∈ Finset.Ico a i, X j ω| ≤ x}
                  rw [this]
                  exact Finset.measurableSet_biInter _ (fun i _ => measurableSet_le (hSm a i).abs measurable_const)
                have hdisj : ∀ k k', k ≠ k' → a ≤ k → a ≤ k' → Disjoint (E k) (E k') := by
                  have key : ∀ k k', k < k' → a ≤ k → Disjoint (E k) (E k') := by
                    intro k k' hlt hak
                    rw [Set.disjoint_left]
                    rintro ω ⟨h1, _⟩ ⟨_, h2⟩
                    have := h2 k (Finset.mem_Ico.2 ⟨hak, hlt⟩)
                    linarith
                  intro k k' hne h1 h2
                  rcases lt_or_gt_of_ne hne with h | h
                  · exact key k k' h h1
                  · exact (key k' k h h2).symm
                have hmul : ∀ k, a ≤ k → k ≤ b → P (E k ∩ G k) = P (E k) * P (G k) := by
                  intro k hak hkb
                  have hI := hind.indepFun_finset (Finset.Ico a k) (Finset.Ico k b)
                    (Finset.Ico_disjoint_Ico_consecutive a k b) hX
                  let Φ : (Finset.Ico a k → ℝ) → (ℕ → ℝ) := fun y j => ∑ i : Finset.Ico a k, if (i : ℕ) < j then y i else 0
                  let Ψ : (Finset.Ico k b → ℝ) → ℝ := fun y => ∑ i, y i
                  have hΦ : Measurable Φ := by
                    refine measurable_pi_lambda _ (fun j => ?_)
                    refine Finset.measurable_sum _ (fun i _ => ?_)
                    by_cases h : (i : ℕ) < j
                    · simp only [h, if_true]; exact measurable_pi_apply i
                    · simp only [h, if_false]; exact measurable_const
                  have hΨ : Measurable Ψ := Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
                  have hI2 := hI.comp hΦ hΨ
                  have hΦe : ∀ ω j, j ≤ k → Φ (fun i => X i ω) j = ∑ i ∈ Finset.Ico a j, X i ω := by
                    intro ω j hj
                    have : Φ (fun i => X i ω) j = ∑ i ∈ Finset.Ico a k, if i < j then X i ω else 0 :=
                      Finset.sum_coe_sort (Finset.Ico a k) (fun i => if i < j then X i ω else 0)
                    rw [this, ← Finset.sum_filter]
                    refine Finset.sum_congr ?_ (fun _ _ => rfl)
                    ext i; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
                  have hΨe : ∀ ω, Ψ (fun i => X i ω) = ∑ i ∈ Finset.Ico k b, X i ω := fun ω =>
                    Finset.sum_coe_sort (Finset.Ico k b) (fun i => X i ω)
                  have hs : MeasurableSet {u : ℕ → ℝ | x < |u k| ∧ ∀ i ∈ Finset.Ico a k, |u i| ≤ x} := by
                    refine (measurableSet_lt measurable_const (measurable_pi_apply k).abs).inter ?_
                    have : {u : ℕ → ℝ | ∀ i ∈ Finset.Ico a k, |u i| ≤ x} =
                      ⋂ i ∈ Finset.Ico a k, {u : ℕ → ℝ | |u i| ≤ x} := by
                      ext ω; simp
                    change MeasurableSet {u : ℕ → ℝ | ∀ i ∈ Finset.Ico a k, |u i| ≤ x}
                    rw [this]
                    exact Finset.measurableSet_biInter _ (fun i _ =>
                      measurableSet_le (measurable_pi_apply i).abs measurable_const)
                  have ht : MeasurableSet {u : ℝ | |u| < x / 2} :=
                    measurableSet_lt measurable_id.abs measurable_const
                  have := hI2.measure_inter_preimage_eq_mul _ _ hs ht
                  have e1 : (Φ ∘ fun ω (i : Finset.Ico a k) => X i ω) ⁻¹'
                      {u : ℕ → ℝ | x < |u k| ∧ ∀ i ∈ Finset.Ico a k, |u i| ≤ x} = E k := by
                    ext ω
                    simp only [Set.mem_preimage, Function.comp, Set.mem_ofPred_eq, hE]
                    rw [hΦe ω k le_rfl]
                    refine and_congr Iff.rfl (forall₂_congr fun i hi => ?_)
                    rw [hΦe ω i (Finset.mem_Ico.1 hi).2.le]
                  have e2 : (Ψ ∘ fun ω (i : Finset.Ico k b) => X i ω) ⁻¹' {u : ℝ | |u| < x / 2} = G k := by
                    ext ω
                    simp only [Set.mem_preimage, Function.comp, Set.mem_ofPred_eq, hGd]
                    rw [hΨe ω]
                  rw [e1, e2] at this
                  exact this
                have hle : ∀ k ∈ Finset.Icc a b, P (E k) ≤ 2 * P (E k ∩ G k) := by
                  intro k hk
                  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
                  rw [hmul k h1 h2]
                  calc P (E k) = 2 * (P (E k) * (1/2)) := by
                        rw [mul_comm (P (E k)), ← mul_assoc, one_div, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
                    _ ≤ _ := by gcongr; exact hG k h1 h2
                have hcov : {ω | ∃ k, a ≤ k ∧ k ≤ b ∧ x < |∑ j ∈ Finset.Ico a k, X j ω|} ⊆
                    ⋃ k ∈ Finset.Icc a b, E k := by
                  rintro ω ⟨k, h1, h2, h3⟩
                  classical
                  have hex : ∃ k, a ≤ k ∧ k ≤ b ∧ x < |∑ j ∈ Finset.Ico a k, X j ω| := ⟨k, h1, h2, h3⟩
                  obtain ⟨f1, f2, f3⟩ := Nat.find_spec hex
                  refine Set.mem_iUnion₂.2 ⟨Nat.find hex, Finset.mem_Icc.2 ⟨f1, f2⟩, f3, ?_⟩
                  intro i hi
                  obtain ⟨g1, g2⟩ := Finset.mem_Ico.1 hi
                  have := Nat.find_min hex g2
                  by_contra hc
                  exact this ⟨g1, by omega, not_le.1 hc⟩
                have hsub : (⋃ k ∈ Finset.Icc a b, E k ∩ G k) ⊆ {ω | x / 2 ≤ |∑ j ∈ Finset.Ico a b, X j ω|} := by
                  intro ω hω
                  obtain ⟨k, hk, ⟨h1, _⟩, h2⟩ := Set.mem_iUnion₂.1 hω
                  obtain ⟨g1, g2⟩ := Finset.mem_Icc.1 hk
                  have hsum := Finset.sum_Ico_consecutive (fun j => X j ω) g1 g2
                  have h2' : |∑ j ∈ Finset.Ico k b, X j ω| < x / 2 := h2
                  have := abs_sub_abs_le_abs_sub (∑ j ∈ Finset.Ico a k, X j ω) (-∑ j ∈ Finset.Ico k b, X j ω)
                  rw [abs_neg, sub_neg_eq_add, hsum] at this
                  change x / 2 ≤ _
                  linarith
                calc _ ≤ P (⋃ k ∈ Finset.Icc a b, E k) := measure_mono hcov
                  _ ≤ ∑ k ∈ Finset.Icc a b, P (E k) := measure_biUnion_finset_le _ _
                  _ ≤ ∑ k ∈ Finset.Icc a b, 2 * P (E k ∩ G k) := Finset.sum_le_sum hle
                  _ = 2 * P (⋃ k ∈ Finset.Icc a b, E k ∩ G k) := by
                      rw [← Finset.mul_sum, measure_biUnion_finset]
                      · intro k hk k' hk' hne
                        exact (hdisj k k' hne (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk').1).mono
                          Set.inter_subset_left Set.inter_subset_left
                      · exact fun k _ => (hEm k).inter (hGm k)
                  _ ≤ _ := by gcongr
              have hσ : 0 ≤ σ2 := ge_of_tendsto' hvar (fun n => variance_nonneg _ _)
              have hBlock : ∀ (l m : ℕ), 1 ≤ m → ∀ r : ℝ, 0 < r → ∀ᶠ n : ℕ in atTop,
                  P {ω | r ≤ |(∑ j ∈ Finset.Ico ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊ ⌊(n : ℝ) * (((l + 1 : ℕ) : ℝ) / m)⌋₊, ξ n j ω) / Real.sqrt n|}
                    ≤ ENNReal.ofReal (2 * Real.exp (-(r ^ 2 * m / (2 * (σ2 + 1)))) + 1 / (m : ℝ) ^ 2) := by
                intro l m hm1 r hr
                have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
                set Y : ℕ → Ω → ℝ := fun n ω => (∑ j ∈ Finset.Ico ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊ ⌊(n : ℝ) * (((l + 1 : ℕ) : ℝ) / m)⌋₊, ξ n j ω) / Real.sqrt n with hY
                have hYm : ∀ n, Measurable (Y n) := by
                  intro n
                  rcases Nat.eq_zero_or_pos n with h | h
                  · subst h
                    have : Y 0 = fun _ => 0 := by funext ω; simp [hY]
                    rw [this]; exact measurable_const
                  · exact (Finset.measurable_sum _ (fun j _ => hm n j h)).div_const _
                let v : ℝ≥0 := (σ2 / m).toNNReal
                have hv : (v : ℝ) = σ2 / m := Real.coe_toNNReal _ (by positivity)
                let μ : ℕ → ProbabilityMeasure ℝ := fun n => ⟨P.map (Y n), Measure.isProbabilityMeasure_map (hYm n).aemeasurable⟩
                let μ₀ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v, inferInstance⟩
                have hconv : Tendsto μ atTop (𝓝 μ₀) := by
                  refine ProbabilityMeasure.tendsto_of_tendsto_charFun (fun t => ?_)
                  have h := hclt ((l : ℝ) / m) (((l + 1 : ℕ) : ℝ) / m) (by positivity)
                    (by gcongr; exact Nat.le_succ l) t
                  have e0 : charFun (μ₀ : Measure ℝ) t = Complex.exp (-((((l + 1 : ℕ) : ℝ) / m - (l : ℝ) / m) * σ2 * t ^ 2 / 2 : ℝ)) := by
                    change charFun (gaussianReal 0 v) t = _
                    rw [charFun_gaussianReal]
                    congr 1
                    have hv' : ((v : ℝ) : ℂ) = ((σ2 / m : ℝ) : ℂ) := by rw [hv]
                    have : (((v : ℝ≥0) : ℝ) : ℂ) = (σ2 : ℂ) / m := by rw [hv']; push_cast; rfl
                    rw [this]
                    push_cast
                    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hmR.ne'
                    field_simp
                    ring
                  rw [e0]
                  refine h.congr (fun n => ?_)
                  change _ = charFun (P.map (Y n)) t
                  rw [charFun_apply_real, integral_map (hYm n).aemeasurable (by fun_prop)]
                  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
                  simp only [hY]
                  congr 1
                  ring
                have hF : IsClosed {x : ℝ | r ≤ |x|} := isClosed_le continuous_const continuous_abs
                have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hconv hF
                have hc0 : (0 : ℝ) < σ2 + 1 := by linarith
                let c : ℝ≥0 := ((σ2 + 1) / m).toNNReal
                have hc : (c : ℝ) = (σ2 + 1) / m := Real.coe_toNNReal _ (by positivity)
                have hsub : HasSubgaussianMGF (id : ℝ → ℝ) c (gaussianReal 0 v) := by
                  refine ⟨fun t => integrable_exp_mul_gaussianReal t, fun t => ?_⟩
                  rw [mgf_gaussianReal (μ := 0) (v := v) (by simp)]
                  apply Real.exp_le_exp.2
                  rw [hv, hc, zero_mul, zero_add]
                  gcongr
                  linarith
                have hexp : Real.exp (-r ^ 2 / (2 * c)) = Real.exp (-(r ^ 2 * m / (2 * (σ2 + 1)))) := by
                  rw [hc]; congr 1; field_simp
                have h1 := hsub.measure_ge_le hr.le
                have h2 := hsub.neg.measure_ge_le hr.le
                rw [hexp] at h1 h2
                have hg : (gaussianReal 0 v).real {x : ℝ | r ≤ |x|} ≤ 2 * Real.exp (-(r ^ 2 * m / (2 * (σ2 + 1)))) := by
                  have : {x : ℝ | r ≤ |x|} ⊆ {x : ℝ | r ≤ id x} ∪ {x : ℝ | r ≤ (-id) x} := by
                    intro x hx
                    rcases le_abs.1 (show r ≤ |x| from hx) with h | h
                    · exact Or.inl h
                    · exact Or.inr h
                  calc _ ≤ (gaussianReal 0 v).real ({x : ℝ | r ≤ id x} ∪ {x : ℝ | r ≤ (-id) x}) := measureReal_mono this
                    _ ≤ _ := measureReal_union_le _ _
                    _ ≤ _ := by linarith
                have hlt : (μ₀ : Measure ℝ) {x : ℝ | r ≤ |x|} < ENNReal.ofReal (2 * Real.exp (-(r ^ 2 * m / (2 * (σ2 + 1)))) + 1 / (m : ℝ) ^ 2) := by
                  change (gaussianReal 0 v) {x : ℝ | r ≤ |x|} < _
                  rw [← ofReal_measureReal (by simp)]
                  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
                  have : (0 : ℝ) < 1 / (m : ℝ) ^ 2 := by positivity
                  linarith
                have hev := eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim hlt)
                filter_upwards [hev] with n hn
                refine le_trans (le_of_eq ?_) hn.le
                change _ = (P.map (Y n)) _
                rw [Measure.map_apply (hYm n) hF.measurableSet]
                rfl
              have hCheb : ∀ n, 1 ≤ n → ∀ (c d : ℕ) (x : ℝ), 0 < x → variance (ξ n 0) P * ((d - c : ℕ) : ℝ) / x ^ 2 ≤ 1 / 2 →
                  (1/2 : ℝ≥0∞) ≤ P {ω | |∑ j ∈ Finset.Ico c d, ξ n j ω| < x} := by
                intro n hn c d x hx hb
                have hL2 : ∀ j, MemLp (ξ n j) 2 P := fun j =>
                  ((hid n j hn).symm.memLp_snd (hL3 n hn)).mono_exponent (by norm_num)
                have hmean0 : ∀ j, ∫ ω, ξ n j ω ∂P = 0 := fun j => (hid n j hn).integral_eq.trans (hmean n hn)
                have hS2 : MemLp (∑ j ∈ Finset.Ico c d, ξ n j) 2 P := memLp_finsetSum' _ (fun j _ => hL2 j)
                have hvarS : variance (∑ j ∈ Finset.Ico c d, ξ n j) P = variance (ξ n 0) P * ((d - c : ℕ) : ℝ) := by
                  rw [IndepFun.variance_sum (fun j _ => hL2 j) (fun i _ j _ hij => (hi n hn).indepFun hij),
                    Finset.sum_congr rfl (fun j _ => (hid n j hn).variance_eq)]
                  simp [mul_comm]
                have hES : ∫ ω, (∑ j ∈ Finset.Ico c d, ξ n j) ω ∂P = 0 := by
                  simp only [Finset.sum_apply]
                  rw [integral_finsetSum _ (fun j _ => (hL2 j).integrable (by norm_num))]
                  exact Finset.sum_eq_zero (fun j _ => hmean0 j)
                have hch := meas_ge_le_variance_div_sq hS2 hx
                rw [hES, hvarS] at hch
                have hmS : Measurable (fun ω => ∑ j ∈ Finset.Ico c d, ξ n j ω) :=
                  Finset.measurable_sum _ (fun j _ => hm n j hn)
                have hAm : MeasurableSet {ω | |∑ j ∈ Finset.Ico c d, ξ n j ω| < x} :=
                  measurableSet_lt hmS.abs measurable_const
                have hcompl : {ω | |∑ j ∈ Finset.Ico c d, ξ n j ω| < x}ᶜ = {ω | x ≤ |(∑ j ∈ Finset.Ico c d, ξ n j) ω - 0|} := by
                  ext ω; simp
                have h1 : P {ω | |∑ j ∈ Finset.Ico c d, ξ n j ω| < x}ᶜ ≤ 1/2 := by
                  rw [hcompl]
                  refine hch.trans ((ENNReal.ofReal_le_ofReal hb).trans ?_)
                  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
                have h2 := prob_add_prob_compl (μ := P) hAm
                by_contra hc
                rw [not_le] at hc
                have : P {ω | |∑ j ∈ Finset.Ico c d, ξ n j ω| < x} + P {ω | |∑ j ∈ Finset.Ico c d, ξ n j ω| < x}ᶜ < 1/2 + 1/2 :=
                  ENNReal.add_lt_add_of_lt_of_le (by finiteness) hc h1
                rw [h2, ENNReal.add_halves] at this
                exact lt_irrefl _ this
              intro T ε δ hε hδ
              set V : ℝ := σ2 + 1 with hV
              have hV0 : 0 < V := by linarith
              have hVev : ∀ᶠ n in atTop, variance (ξ n 0) P < V := hvar.eventually_lt_const (by linarith)
              set κ : ℝ := (ε / 2) ^ 2 / (2 * V) with hκ
              have hκ0 : 0 < κ := by positivity
              have htail : Tendsto (fun m : ℕ => (T : ℝ) * m * (2 * (2 * Real.exp (-((ε / 2) ^ 2 * m / (2 * V))) + 1 / (m : ℝ) ^ 2))) atTop (𝓝 0) := by
                have h1 : Tendsto (fun m : ℕ => κ * (m : ℝ)) atTop atTop :=
                  tendsto_natCast_atTop_atTop.const_mul_atTop hκ0
                have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h1
                have h3 : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
                have h4 := (h2.const_mul ((T : ℝ) * 4 / κ)).add (h3.const_mul ((T : ℝ) * 2))
                simp only [mul_zero, add_zero] at h4
                refine h4.congr' ?_
                filter_upwards [eventually_ge_atTop 1] with m hm1
                have hmR : (m : ℝ) ≠ 0 := by positivity
                have e : (ε / 2) ^ 2 * m / (2 * V) = κ * m := by rw [hκ]; ring
                rw [e]
                simp only [Function.comp, pow_one]
                field_simp
                ring
              have hm_ev : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ 16 * V / ε ^ 2 ≤ (m : ℝ) ∧
                  (T : ℝ) * m * (2 * (2 * Real.exp (-((ε / 2) ^ 2 * m / (2 * V))) + 1 / (m : ℝ) ^ 2)) ≤ δ := by
                filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop (16 * V / ε ^ 2),
                  htail.eventually_lt_const hδ] with m h1 h2 h3
                exact ⟨h1, h2, h3.le⟩
              obtain ⟨M, hM⟩ := eventually_atTop.1 hm_ev
              refine ⟨max M 1, le_max_right _ _, fun m hmM => ?_⟩
              obtain ⟨hm1, hmV, hmδ⟩ := hM m (le_trans (le_max_left _ _) hmM)
              have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
              have hall : ∀ᶠ n : ℕ in atTop, ∀ l ∈ Finset.range (T * m),
                  P {ω | (ε / 2) ≤ |(∑ j ∈ Finset.Ico ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊ ⌊(n : ℝ) * (((l + 1 : ℕ) : ℝ) / m)⌋₊, ξ n j ω) / Real.sqrt n|}
                    ≤ ENNReal.ofReal (2 * Real.exp (-((ε / 2) ^ 2 * m / (2 * V))) + 1 / (m : ℝ) ^ 2) :=
                (Filter.eventually_all_finset _).2 (fun l _ => hBlock l m hm1 (ε / 2) (by positivity))
              filter_upwards [hall, hVev, eventually_ge_atTop m] with n hn hnV hnm
              have hn1 : 1 ≤ n := hm1.trans hnm
              have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
              have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hnR
              have hmn : (m : ℝ) ≤ n := by exact_mod_cast hnm
              have hone : ∀ l ∈ Finset.range (T * m), P {ω | ∃ k : ℕ, ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊ ≤ k ∧
                    k ≤ ⌊(n : ℝ) * (((l + 1 : ℕ) : ℝ) / m)⌋₊ ∧
                    ε < |(∑ j ∈ Finset.Ico ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊ k, ξ n j ω) / Real.sqrt n|} ≤
                  ENNReal.ofReal (2 * (2 * Real.exp (-((ε / 2) ^ 2 * m / (2 * V))) + 1 / (m : ℝ) ^ 2)) := by
                intro l hl
                have hb := hn l hl
                set a := ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊ with ha
                set b := ⌊(n : ℝ) * (((l + 1 : ℕ) : ℝ) / m)⌋₊ with hbd
                have hab : a ≤ b := by
                  apply Nat.floor_le_floor
                  gcongr
                  exact Nat.le_succ l
                have hlen : ((b - a : ℕ) : ℝ) ≤ n / m + 1 := by
                  rw [Nat.cast_sub hab]
                  have h1 : (b : ℝ) ≤ (n : ℝ) * (((l + 1 : ℕ) : ℝ) / m) := Nat.floor_le (by positivity)
                  have h2 : (n : ℝ) * ((l : ℝ) / m) < a + 1 := Nat.lt_floor_add_one _
                  have h3 : (n : ℝ) * (((l + 1 : ℕ) : ℝ) / m) = (n : ℝ) * ((l : ℝ) / m) + n / m := by
                    push_cast; ring
                  linarith
                have hO := hOtt (ξ n) (fun j => hm n j hn1) (hi n hn1) a b (ε * Real.sqrt n) (by
                  intro k hak hkb
                  refine hCheb n hn1 k b (ε * Real.sqrt n / 2) (by positivity) ?_
                  have h1 : ((b - k : ℕ) : ℝ) ≤ n / m + 1 := le_trans (by exact_mod_cast Nat.sub_le_sub_left hak b) hlen
                  have h2 : (n : ℝ) / m + 1 ≤ 2 * n / m := by
                    have : (1 : ℝ) ≤ n / m := (one_le_div hmR).2 hmn
                    have e : 2 * (n : ℝ) / m = n / m + n / m := by ring
                    linarith
                  have h3 : variance (ξ n 0) P * ((b - k : ℕ) : ℝ) ≤ V * (2 * n / m) :=
                    mul_le_mul hnV.le (h1.trans h2) (by positivity) hV0.le
                  have h4 : (ε * Real.sqrt n / 2) ^ 2 = ε ^ 2 * n / 4 := by
                    rw [div_pow, mul_pow, Real.sq_sqrt hnR.le]; ring
                  rw [h4, div_le_iff₀ (by positivity)]
                  refine h3.trans ?_
                  have h5 : 16 * V ≤ m * ε ^ 2 := (div_le_iff₀ (by positivity)).1 hmV
                  rw [mul_div_assoc', div_le_iff₀ hmR]
                  nlinarith [mul_le_mul_of_nonneg_left h5 hnR.le])
                have hset1 : {ω | ∃ k : ℕ, a ≤ k ∧ k ≤ b ∧ ε < |(∑ j ∈ Finset.Ico a k, ξ n j ω) / Real.sqrt n|} =
                    {ω | ∃ k, a ≤ k ∧ k ≤ b ∧ ε * Real.sqrt n < |∑ j ∈ Finset.Ico a k, ξ n j ω|} := by
                  ext ω
                  refine exists_congr fun k => and_congr_right fun _ => and_congr_right fun _ => ?_
                  rw [abs_div, abs_of_pos hs, lt_div_iff₀ hs]
                have hset2 : {ω | ε * Real.sqrt n / 2 ≤ |∑ j ∈ Finset.Ico a b, ξ n j ω|} =
                    {ω | ε / 2 ≤ |(∑ j ∈ Finset.Ico a b, ξ n j ω) / Real.sqrt n|} := by
                  ext ω
                  change ε * Real.sqrt n / 2 ≤ |∑ j ∈ Finset.Ico a b, ξ n j ω| ↔ ε / 2 ≤ |(∑ j ∈ Finset.Ico a b, ξ n j ω) / Real.sqrt n|
                  rw [abs_div, abs_of_pos hs, le_div_iff₀ hs, div_mul_eq_mul_div]
                rw [hset1]
                refine hO.trans ?_
                rw [hset2, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
                gcongr
              have hcov : {ω | ∃ l < T * m, ∃ k : ℕ, ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊ ≤ k ∧
                    k ≤ ⌊(n : ℝ) * (((l + 1 : ℕ) : ℝ) / m)⌋₊ ∧
                    ε < |(∑ j ∈ Finset.Ico ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊ k, ξ n j ω) / Real.sqrt n|} ⊆
                  ⋃ l ∈ Finset.range (T * m), {ω | ∃ k : ℕ, ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊ ≤ k ∧
                    k ≤ ⌊(n : ℝ) * (((l + 1 : ℕ) : ℝ) / m)⌋₊ ∧
                    ε < |(∑ j ∈ Finset.Ico ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊ k, ξ n j ω) / Real.sqrt n|} := by
                rintro ω ⟨l, hl, h⟩
                exact Set.mem_iUnion₂.2 ⟨l, Finset.mem_range.2 hl, h⟩
              refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hone).trans ?_))
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (by positivity)]
              apply ENNReal.ofReal_le_ofReal
              push_cast
              exact hmδ
          have P5a {Ω : Type u_1} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
              (ξ η : ℕ → ℕ → Ω → ℝ) (q : ℕ → Ω → ℝ) (c2 : ℝ) (hc2 : 0 ≤ c2)
              (hmξ : ∀ n j, 1 ≤ n → Measurable (ξ n j)) (hiξ : ∀ n, 1 ≤ n → iIndepFun (ξ n) P)
              (hmη : ∀ n j, 1 ≤ n → Measurable (η n j)) (hiη : ∀ n, 1 ≤ n → iIndepFun (η n) P)
              (hq : ∀ n, 1 ≤ n → Measurable (q n))
              (hI1 : ∀ n, 1 ≤ n → IndepFun (fun ω j => ξ n j ω) (fun ω => ((fun j => η n j ω), q n ω)) P)
              (hI2 : ∀ n, 1 ≤ n → IndepFun (fun ω j => η n j ω) (q n) P)
              {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
              (B1 B2 : ℝ≥0 → Ω' → ℝ) (X0 : Ω' → ℝ)
              (hB1 : IsStandardBM P' B1) (hB2 : IsStandardBM P' B2) (hB10 : ∀ ω, B1 0 ω = 0)
              (hB20 : ∀ ω, B2 0 ω = 0) (hX0 : Measurable X0)
              (hJ1 : IndepFun (fun ω (t : ℝ≥0) => B1 t ω) (fun ω => ((fun t : ℝ≥0 => B2 t ω), X0 ω)) P')
              (hJ2 : IndepFun (fun ω (t : ℝ≥0) => B2 t ω) X0 P')
              (hq0 : ∀ g : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ => ∫ ω, g (q n ω) ∂P) atTop (𝓝 (∫ ω, g (X0 ω) ∂P')))
              (hcltξ : 
          ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ θ : ℝ, Tendsto (fun n : ℕ => ∫ ω, Complex.exp (Complex.I * θ *
                (((∑ j ∈ Finset.Ico ⌊n * s⌋₊ ⌊n * t⌋₊, ξ n j ω) / Real.sqrt n : ℝ) : ℂ)) ∂P) atTop
                (𝓝 (Complex.exp (-((t - s) * c2 * θ ^ 2 / 2 : ℝ))))
          )
              (hcltη : 
          ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ θ : ℝ, Tendsto (fun n : ℕ => ∫ ω, Complex.exp (Complex.I * θ *
                (((∑ j ∈ Finset.Ico ⌊n * s⌋₊ ⌊n * t⌋₊, η n j ω) / Real.sqrt n : ℝ) : ℂ)) ∂P) atTop
                (𝓝 (Complex.exp (-((t - s) * 1 * θ ^ 2 / 2 : ℝ))))
          ) :
          ∀ (m N : ℕ), 1 ≤ m → ∀ g : ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) →ᵇ ℝ,
                Tendsto (fun n : ℕ => ∫ ω, g
                  ((fun l : Fin N => (∑ j ∈ Finset.Ico ⌊(n : ℝ) * (((l : ℕ) : ℝ) / m)⌋₊ ⌊(n : ℝ) * (((l + 1 : ℕ) : ℝ) / m)⌋₊, ξ n j ω) / Real.sqrt n),
                   (fun l : Fin N => (∑ j ∈ Finset.Ico ⌊(n : ℝ) * (((l : ℕ) : ℝ) / m)⌋₊ ⌊(n : ℝ) * (((l + 1 : ℕ) : ℝ) / m)⌋₊, η n j ω) / Real.sqrt n),
                   q n ω) ∂P) atTop
                (𝓝 (∫ ω, g
                  ((fun l : Fin N => Real.sqrt c2 * (B1 (((l + 1 : ℕ) : ℝ≥0) / m) ω - B1 (((l : ℕ) : ℝ≥0) / m) ω)),
                   (fun l : Fin N => B2 (((l + 1 : ℕ) : ℝ≥0) / m) ω - B2 (((l : ℕ) : ℝ≥0) / m) ω),
                   X0 ω) ∂P'))
          := by
            clear h0 hsys P1 P2a P2b P3 P4
            as_aux_lemma =>
              classical
              lift c2 to ℝ≥0 using hc2
              intro m N hm g
              have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
              -- Levy step
              have lev : ∀ (Y : ℕ → Ω → ℝ) (hY : ∀ n, Measurable (Y n)) (v : ℝ≥0),
                  (∀ θ : ℝ, Tendsto (fun n => ∫ ω, Complex.exp (Complex.I * θ * ((Y n ω : ℝ) : ℂ)) ∂P) atTop
                    (𝓝 (Complex.exp (-((v : ℝ) * θ ^ 2 / 2 : ℝ))))) →
                  Tendsto (β := ProbabilityMeasure ℝ) (fun n => (⟨P.map (Y n), Measure.isProbabilityMeasure_map (hY n).aemeasurable⟩ :
                    ProbabilityMeasure ℝ)) atTop (@nhds (ProbabilityMeasure ℝ) _ (⟨gaussianReal 0 v, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
                intro Y hY v h
                apply ProbabilityMeasure.tendsto_of_tendsto_charFun
                intro θ
                have e1 : charFun (gaussianReal 0 v) θ = Complex.exp (-((v : ℝ) * θ ^ 2 / 2 : ℝ)) := by
                  rw [charFun_gaussianReal]; congr 1; push_cast; ring
                have e2 : ∀ n, charFun (P.map (Y n)) θ
                    = ∫ ω, Complex.exp (Complex.I * θ * ((Y n ω : ℝ) : ℂ)) ∂P := by
                  intro n
                  rw [charFun_apply_real, integral_map (hY n).aemeasurable
                    (by apply Continuous.aestronglyMeasurable; fun_prop)]
                  congr 1; ext ω; congr 1; ring
                change Tendsto (fun n => charFun (P.map (Y n)) θ) atTop (𝓝 (charFun (gaussianReal 0 v) θ))
                rw [e1]; simp_rw [e2]; exact h θ
              -- laws
              have plaw : ∀ (X Y : Fin N → Ω → ℝ) (Z : Ω → ℝ), (∀ l, Measurable (X l)) →
                  (∀ l, Measurable (Y l)) → Measurable Z → iIndepFun X P → iIndepFun Y P →
                  IndepFun (fun ω l => X l ω) (fun ω => ((fun l => Y l ω), Z ω)) P →
                  IndepFun (fun ω l => Y l ω) Z P →
                  P.map (fun ω => ((fun l => X l ω), (fun l => Y l ω), Z ω)) =
                    (Measure.pi (fun l => P.map (X l))).prod
                      ((Measure.pi (fun l => P.map (Y l))).prod (P.map Z)) := by
                intro X Y Z hX hY hZ iX iY h1 h2
                have mX : Measurable (fun ω l => X l ω) := measurable_pi_lambda _ hX
                have mY : Measurable (fun ω l => Y l ω) := measurable_pi_lambda _ hY
                rw [(indepFun_iff_map_prod_eq_prod_map_map mX.aemeasurable
                  (mY.prodMk hZ).aemeasurable).1 h1, (indepFun_iff_map_prod_eq_prod_map_map mY.aemeasurable
                  hZ.aemeasurable).1 h2, (iIndepFun_iff_map_fun_eq_pi_map (fun l => (hX l).aemeasurable)).1 iX,
                  (iIndepFun_iff_map_fun_eq_pi_map (fun l => (hY l).aemeasurable)).1 iY]
              have plaw' : ∀ (X Y : Fin N → Ω' → ℝ) (Z : Ω' → ℝ), (∀ l, Measurable (X l)) →
                  (∀ l, Measurable (Y l)) → Measurable Z → iIndepFun X P' → iIndepFun Y P' →
                  IndepFun (fun ω l => X l ω) (fun ω => ((fun l => Y l ω), Z ω)) P' →
                  IndepFun (fun ω l => Y l ω) Z P' →
                  P'.map (fun ω => ((fun l => X l ω), (fun l => Y l ω), Z ω)) =
                    (Measure.pi (fun l => P'.map (X l))).prod
                      ((Measure.pi (fun l => P'.map (Y l))).prod (P'.map Z)) := by
                intro X Y Z hX hY hZ iX iY h1 h2
                have mX : Measurable (fun ω l => X l ω) := measurable_pi_lambda _ hX
                have mY : Measurable (fun ω l => Y l ω) := measurable_pi_lambda _ hY
                rw [(indepFun_iff_map_prod_eq_prod_map_map mX.aemeasurable
                  (mY.prodMk hZ).aemeasurable).1 h1, (indepFun_iff_map_prod_eq_prod_map_map mY.aemeasurable
                  hZ.aemeasurable).1 h2, (iIndepFun_iff_map_fun_eq_pi_map (fun l => (hX l).aemeasurable)).1 iX,
                  (iIndepFun_iff_map_fun_eq_pi_map (fun l => (hY l).aemeasurable)).1 iY]
              -- block functional
              obtain ⟨S, hS⟩ : ∃ S : ℕ → Fin N → Finset ℕ, S = fun (n : ℕ) (l : Fin N) =>
                Finset.Ico ⌊(n : ℝ) * (((l : ℕ) : ℝ) / m)⌋₊ ⌊(n : ℝ) * (((l + 1 : ℕ) : ℝ) / m)⌋₊ := ⟨_, rfl⟩
              obtain ⟨F, hF⟩ : ∃ F : ℕ → Fin N → (ℕ → ℝ) → ℝ, F = fun n l x =>
                (∑ j ∈ S n l, x j) / Real.sqrt n := ⟨_, rfl⟩
              have hFm : ∀ n l, Measurable (F n l) := by
                intro n l; rw [hF]; fun_prop
              have hdisj : ∀ n, Pairwise (Function.onFun Disjoint (S n)) := by
                intro n i j hij
                have mono : ∀ a b : ℕ, a ≤ b → ⌊(n : ℝ) * ((a : ℝ) / m)⌋₊ ≤ ⌊(n : ℝ) * ((b : ℝ) / m)⌋₊ := by
                  intro a b hab
                  apply Nat.floor_mono
                  gcongr
                have key : ∀ i j : Fin N, i < j → Disjoint (S n i) (S n j) := by
                  intro i j hij
                  rw [Finset.disjoint_left]
                  intro x hx hy
                  rw [hS] at hx hy
                  simp only [Finset.mem_Ico] at hx hy
                  have := mono ((i : ℕ) + 1) (j : ℕ) (by have := Fin.lt_def.1 hij; omega)
                  omega
                rcases lt_or_gt_of_ne hij with h | h
                · exact key i j h
                · exact (key j i h).symm
              have blk : ∀ (n : ℕ) (x : ℕ → Ω → ℝ), (∀ j, Measurable (x j)) → iIndepFun x P →
                  iIndepFun (fun l ω => F n l (fun j => x j ω)) P := by
                intro n x hx hix
                have hV : iIndepFun (fun (l : Fin N) ω (j : S n l) => x j ω) P := by
                  have hinj : Function.Injective (fun p : (l : Fin N) × S n l => (p.2 : ℕ)) := by
                    rintro ⟨l, j, hj⟩ ⟨l', j', hj'⟩ h
                    simp only at h
                    subst h
                    have : l = l' := by
                      by_contra hne
                      exact Finset.disjoint_left.1 (hdisj n hne) hj hj'
                    subst this
                    rfl
                  have h1 := hix.precomp hinj
                  have : ∀ j, IsProbabilityMeasure (P.map (x j)) :=
                    fun j => Measure.isProbabilityMeasure_map (hx j).aemeasurable
                  have hc : (MeasurableEquiv.piCurry (fun (l : Fin N) (_ : S n l) => ℝ)) ∘
                      (fun ω (p : (l : Fin N) × S n l) => x p.2 ω) = fun ω l (j : S n l) => x j ω := by
                    ext; simp [Sigma.curry]
                  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun l => by fun_prop), ← hc,
                    ← Measure.map_map (by fun_prop) (by fun_prop),
                    (iIndepFun_iff_map_fun_eq_infinitePi_map (fun p => by fun_prop)).1 h1,
                    Measure.infinitePi_map_piCurry (fun (l : Fin N) (j : S n l) => P.map (x j))]
                  congr 1
                  ext1 l
                  exact ((iIndepFun_iff_map_fun_eq_infinitePi_map (fun j : S n l => hx j)).1
                    (hix.precomp (g := fun j : S n l => (j : ℕ)) Subtype.val_injective)).symm
                have := hV.comp (fun l (y : S n l → ℝ) => (∑ j, y j) / Real.sqrt n) (fun l => by fun_prop)
                convert this using 3 with l ω
                rw [hF]
                simp only
                simp only [Function.comp]
                rw [← Finset.sum_coe_sort]
              -- marginals
              have marg : ∀ (x : ℕ → ℕ → Ω → ℝ) (c : ℝ≥0), (∀ n j, 1 ≤ n → Measurable (x n j)) →
                  (∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ θ : ℝ, Tendsto (fun n : ℕ => ∫ ω, Complex.exp (Complex.I * θ *
                  (((∑ j ∈ Finset.Ico ⌊n * s⌋₊ ⌊n * t⌋₊, x n j ω) / Real.sqrt n : ℝ) : ℂ)) ∂P) atTop
                  (𝓝 (Complex.exp (-((t - s) * c * θ ^ 2 / 2 : ℝ))))) →
                  ∀ (l : Fin N) (hY : ∀ n, Measurable (fun ω => F (n+1) l (fun j => x (n+1) j ω))),
                  Tendsto (β := ProbabilityMeasure ℝ) (fun n => (⟨P.map (fun ω => F (n+1) l (fun j => x (n+1) j ω)),
                    Measure.isProbabilityMeasure_map (hY n).aemeasurable⟩ :
                    ProbabilityMeasure ℝ)) atTop (@nhds (ProbabilityMeasure ℝ) _ (⟨gaussianReal 0 (c / m), inferInstance⟩ : ProbabilityMeasure ℝ)) := by
                intro x c hx h l hY
                apply lev _ hY
                intro θ
                have := (h ((l : ℕ) / m) (((l + 1 : ℕ) : ℝ) / m) (by positivity) (by gcongr; simp) θ)
                have := (tendsto_add_atTop_iff_nat 1).2 this
                have e : (((l + 1 : ℕ) : ℝ) / m - ((l : ℕ) : ℝ) / m) * c * θ ^ 2 / 2
                  = ((c / m : ℝ≥0) : ℝ) * θ ^ 2 / 2 := by
                  push_cast; field_simp; ring
                rw [e] at this
                rw [hF, hS]
                exact this
              have mF : ∀ (x : ℕ → ℕ → Ω → ℝ), (∀ n j, 1 ≤ n → Measurable (x n j)) → ∀ l n,
                  Measurable (fun ω => F (n+1) l (fun j => x (n+1) j ω)) := by
                intro x hx l n
                exact (hFm _ _).comp (measurable_pi_lambda _ (fun j => hx (n+1) j (by omega)))
              have Tξ := fun l => marg ξ c2 hmξ hcltξ l (mF ξ hmξ l)
              have Tη := fun l => marg η 1 hmη (by simpa using hcltη) l (mF η hmη l)
              have Tq : Tendsto (β := ProbabilityMeasure ℝ) (fun n => (⟨P.map (q (n+1)),
                  Measure.isProbabilityMeasure_map (hq (n+1) (by omega)).aemeasurable⟩ : ProbabilityMeasure ℝ))
                  atTop (@nhds (ProbabilityMeasure ℝ) _ (⟨P'.map X0, Measure.isProbabilityMeasure_map hX0.aemeasurable⟩ : ProbabilityMeasure ℝ)) := by
                refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 ?_
                intro f
                have h1 := (tendsto_add_atTop_iff_nat 1).2 (hq0 f)
                change Tendsto (fun n => ∫ x, f x ∂(P.map (q (n+1)))) atTop (𝓝 (∫ x, f x ∂(P'.map X0)))
                rw [integral_map hX0.aemeasurable f.continuous.aestronglyMeasurable]
                refine h1.congr fun n => ?_
                rw [integral_map (hq (n+1) (by omega)).aemeasurable f.continuous.aestronglyMeasurable]
              have Tpξ := (ProbabilityMeasure.continuous_pi.tendsto _).comp (tendsto_pi_nhds.2 Tξ)
              have Tpη := (ProbabilityMeasure.continuous_pi.tendsto _).comp (tendsto_pi_nhds.2 Tη)
              have T1 := (ProbabilityMeasure.continuous_prod.tendsto _).comp (Tpη.prodMk_nhds Tq)
              have T2 := (ProbabilityMeasure.continuous_prod.tendsto _).comp (Tpξ.prodMk_nhds T1)
              have T3 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 T2 g
              -- pre-limit law
              have L1 : ∀ n, P.map (fun ω => ((fun l => F (n+1) l (fun j => ξ (n+1) j ω)),
                  (fun l => F (n+1) l (fun j => η (n+1) j ω)), q (n+1) ω)) =
                  (Measure.pi (fun l => P.map (fun ω => F (n+1) l (fun j => ξ (n+1) j ω)))).prod
                  ((Measure.pi (fun l => P.map (fun ω => F (n+1) l (fun j => η (n+1) j ω)))).prod
                    (P.map (q (n+1)))) := by
                intro n
                have h1 : 1 ≤ n + 1 := by omega
                have mG : Measurable (fun (x : ℕ → ℝ) (l : Fin N) => F (n+1) l x) :=
                  measurable_pi_lambda _ (fun l => hFm (n+1) l)
                refine plaw (fun l ω => F (n+1) l (fun j => ξ (n+1) j ω))
                  (fun l ω => F (n+1) l (fun j => η (n+1) j ω)) (q (n+1)) (fun l => mF ξ hmξ l n)
                  (fun l => mF η hmη l n) (hq _ h1) (blk _ _ (fun j => hmξ _ j h1) (hiξ _ h1))
                  (blk _ _ (fun j => hmη _ j h1) (hiη _ h1)) ?_ ?_
                · exact (hI1 _ h1).comp (ψ := fun p : (ℕ → ℝ) × ℝ => ((fun l => F (n+1) l p.1), p.2)) mG
                    ((mG.comp measurable_fst).prodMk measurable_snd)
                · exact (hI2 _ h1).comp mG measurable_id
              -- limit law
              have BMi : ∀ (B : ℝ≥0 → Ω' → ℝ) (c : ℝ), IsStandardBM P' B → iIndepFun (fun (l : Fin N) ω =>
                  c * (B (((l + 1 : ℕ) : ℝ≥0) / m) ω - B (((l : ℕ) : ℝ≥0) / m) ω)) P' := by
                intro B c hB
                have h := hB.1.toIsPreBrownianReal.hasIndepIncrements.nat (t := fun i : ℕ => (i : ℝ≥0) / m)
                  (fun a b hab => by dsimp only; gcongr)
                have h2 := h.precomp (g := fun l : Fin N => (l : ℕ)) Fin.val_injective
                exact h2.comp (fun _ x => c * x) (fun _ => by fun_prop)
              have BMl : ∀ (B : ℝ≥0 → Ω' → ℝ) (c : ℝ≥0), IsStandardBM P' B → ∀ l : Fin N, P'.map (fun ω =>
                  Real.sqrt c * (B (((l + 1 : ℕ) : ℝ≥0) / m) ω - B (((l : ℕ) : ℝ≥0) / m) ω))
                  = gaussianReal 0 (c / m) := by
                intro B c hB l
                have h := hB.1.toIsPreBrownianReal.hasLaw_sub (((l + 1 : ℕ) : ℝ≥0) / m) (((l : ℕ) : ℝ≥0) / m)
                have e := h.map_eq
                have h3 := gaussianReal_map_const_mul (μ := 0)
                  (v := nndist (((l + 1 : ℕ) : ℝ≥0) / m : ℝ≥0).1 (((l : ℕ) : ℝ≥0) / m : ℝ≥0).1) (Real.sqrt c)
                rw [← e, Measure.map_map (by fun_prop) ((hB.2.1 _).sub (hB.2.1 _))] at h3
                refine Eq.trans h3 ?_
                congr 1
                · simp
                · ext
                  have : ((((l + 1 : ℕ) : ℝ≥0) / m : ℝ≥0) : ℝ) - ((((l : ℕ) : ℝ≥0) / m : ℝ≥0) : ℝ) = 1 / m := by
                    push_cast; field_simp; ring
                  simp only [NNReal.val_eq_coe, NNReal.coe_mul, coe_nndist, Real.dist_eq, this]
                  rw [abs_of_nonneg (by positivity)]
                  simp [Real.sq_sqrt]
                  field_simp
              have L2 : P'.map (fun ω => ((fun l : Fin N => Real.sqrt c2 * (B1 (((l + 1 : ℕ) : ℝ≥0) / m) ω - B1 (((l : ℕ) : ℝ≥0) / m) ω)),
                     (fun l : Fin N => B2 (((l + 1 : ℕ) : ℝ≥0) / m) ω - B2 (((l : ℕ) : ℝ≥0) / m) ω),
                     X0 ω)) = (Measure.pi (fun _ : Fin N => gaussianReal 0 (c2 / m))).prod
                  ((Measure.pi (fun _ : Fin N => gaussianReal 0 ((1 : ℝ≥0) / m))).prod (P'.map X0)) := by
                have e1 := BMl B1 c2 hB1
                have e2 := BMl B2 1 hB2
                have i1 := BMi B1 (Real.sqrt c2) hB1
                have i2 := BMi B2 1 hB2
                simp only [NNReal.coe_one, Real.sqrt_one, one_mul] at e1 e2 i2
                have m1 : Measurable (fun (b : ℝ≥0 → ℝ) (l : Fin N) =>
                  Real.sqrt c2 * (b (((l + 1 : ℕ) : ℝ≥0) / m) - b (((l : ℕ) : ℝ≥0) / m))) := by fun_prop
                have m2 : Measurable (fun (b : ℝ≥0 → ℝ) (l : Fin N) =>
                  (b (((l + 1 : ℕ) : ℝ≥0) / m) - b (((l : ℕ) : ℝ≥0) / m))) := by fun_prop
                have hb1 := hB1.2.1
                have hb2 := hB2.2.1
                have := plaw' (fun l ω => Real.sqrt c2 * (B1 (((l + 1 : ℕ) : ℝ≥0) / m) ω - B1 (((l : ℕ) : ℝ≥0) / m) ω))
                  (fun l ω => B2 (((l + 1 : ℕ) : ℝ≥0) / m) ω - B2 (((l : ℕ) : ℝ≥0) / m) ω) X0
                  (fun l => by fun_prop) (fun l => by fun_prop) hX0 i1 i2
                  (hJ1.comp (ψ := fun p : (ℝ≥0 → ℝ) × ℝ => ((fun l : Fin N =>
                    (p.1 (((l + 1 : ℕ) : ℝ≥0) / m) - p.1 (((l : ℕ) : ℝ≥0) / m))), p.2)) m1
                    ((m2.comp measurable_fst).prodMk measurable_snd))
                  (hJ2.comp m2 measurable_id)
                rw [this]
                simp_rw [e1, e2]
              rw [← tendsto_add_atTop_iff_nat 1]
              have hb1 := hB1.2.1
              have hb2 := hB2.2.1
              have mL : Measurable (fun ω => ((fun l : Fin N => Real.sqrt c2 * (B1 (((l + 1 : ℕ) : ℝ≥0) / m) ω - B1 (((l : ℕ) : ℝ≥0) / m) ω)),
                     (fun l : Fin N => B2 (((l + 1 : ℕ) : ℝ≥0) / m) ω - B2 (((l : ℕ) : ℝ≥0) / m) ω),
                     X0 ω)) := by fun_prop
              have mR : ∀ n, Measurable (fun ω => ((fun l => F (n+1) l (fun j => ξ (n+1) j ω)),
                  (fun l => F (n+1) l (fun j => η (n+1) j ω)), q (n+1) ω)) := fun n =>
                (measurable_pi_lambda _ (fun l => mF ξ hmξ l n)).prodMk
                  ((measurable_pi_lambda _ (fun l => mF η hmη l n)).prodMk (hq _ (by omega)))
              have E2 := integral_map (μ := P') mL.aemeasurable
                (f := g) g.continuous.aestronglyMeasurable
              rw [L2] at E2
              rw [← E2]
              refine Tendsto.congr (fun n => ?_) T3
              have E1 := integral_map (μ := P) (mR n).aemeasurable
                (f := g) g.continuous.aestronglyMeasurable
              rw [L1 n] at E1
              refine Eq.trans E1 ?_
              rw [hF, hS]
          have P5b {Ω : Type u_1} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
              (ξ η : ℕ → ℕ → Ω → ℝ) (q : ℕ → Ω → ℝ) (c2 : ℝ) (hc2 : 0 ≤ c2)
              (hmξ : ∀ n j, 1 ≤ n → Measurable (ξ n j)) (hmη : ∀ n j, 1 ≤ n → Measurable (η n j))
              (hq : ∀ n, 1 ≤ n → Measurable (q n))
              {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
              (B1 B2 : ℝ≥0 → Ω' → ℝ) (X0 : Ω' → ℝ)
              (hB1 : IsStandardBM P' B1) (hB2 : IsStandardBM P' B2) (hB10 : ∀ ω, B1 0 ω = 0)
              (hB20 : ∀ ω, B2 0 ω = 0) (hX0 : Measurable X0)
              (hfdd : 
          ∀ (m N : ℕ), 1 ≤ m → ∀ g : ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) →ᵇ ℝ,
                Tendsto (fun n : ℕ => ∫ ω, g
                  ((fun l : Fin N => (∑ j ∈ Finset.Ico ⌊(n : ℝ) * (((l : ℕ) : ℝ) / m)⌋₊ ⌊(n : ℝ) * (((l + 1 : ℕ) : ℝ) / m)⌋₊, ξ n j ω) / Real.sqrt n),
                   (fun l : Fin N => (∑ j ∈ Finset.Ico ⌊(n : ℝ) * (((l : ℕ) : ℝ) / m)⌋₊ ⌊(n : ℝ) * (((l + 1 : ℕ) : ℝ) / m)⌋₊, η n j ω) / Real.sqrt n),
                   q n ω) ∂P) atTop
                (𝓝 (∫ ω, g
                  ((fun l : Fin N => Real.sqrt c2 * (B1 (((l + 1 : ℕ) : ℝ≥0) / m) ω - B1 (((l : ℕ) : ℝ≥0) / m) ω)),
                   (fun l : Fin N => B2 (((l + 1 : ℕ) : ℝ≥0) / m) ω - B2 (((l : ℕ) : ℝ≥0) / m) ω),
                   X0 ω) ∂P'))
          )
              (hoscξ : 
          ∀ (T : ℕ) (ε δ : ℝ), 0 < ε → 0 < δ → ∃ m0 : ℕ, 1 ≤ m0 ∧ ∀ m : ℕ, m0 ≤ m → ∀ᶠ n : ℕ in atTop,
                P {ω | ∃ l < T * m, ∃ k : ℕ, ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊ ≤ k ∧
                  k ≤ ⌊(n : ℝ) * (((l + 1 : ℕ) : ℝ) / m)⌋₊ ∧
                  ε < |(∑ j ∈ Finset.Ico ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊ k, ξ n j ω) / Real.sqrt n|} ≤ ENNReal.ofReal δ
          )
              (hoscη : 
          ∀ (T : ℕ) (ε δ : ℝ), 0 < ε → 0 < δ → ∃ m0 : ℕ, 1 ≤ m0 ∧ ∀ m : ℕ, m0 ≤ m → ∀ᶠ n : ℕ in atTop,
                P {ω | ∃ l < T * m, ∃ k : ℕ, ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊ ≤ k ∧
                  k ≤ ⌊(n : ℝ) * (((l + 1 : ℕ) : ℝ) / m)⌋₊ ∧
                  ε < |(∑ j ∈ Finset.Ico ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊ k, η n j ω) / Real.sqrt n|} ≤ ENNReal.ofReal δ
          ) :
          ∀ ε : ℝ, 0 < ε → ∃ (M : ℕ) (A : Fin M → Set Ω'), (∀ i, MeasurableSet (A i)) ∧
                (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ ENNReal.ofReal (1 - ε) ≤ ∑ i, P' (A i) ∧
                ∀ᶠ n in atTop, ∃ B : Fin M → Set ((ℕ → ℝ) × (ℕ → ℝ) × ℝ), (∀ i, MeasurableSet (B i)) ∧
                  (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
                  (∀ i, ENNReal.ofReal (1 - ε) * P' (A i) ≤
                    P {ω | ((fun j => ξ n j ω), (fun j => η n j ω), q n ω) ∈ B i}) ∧
                  ∀ i, ∀ y ∈ B i, ∀ x ∈ A i, |y.2.2 - X0 x| ≤ ε ∧ ∀ k : ℕ, (k : ℝ) ≤ n / ε →
                    |(∑ j ∈ Finset.range k, y.1 j) / Real.sqrt n - Real.sqrt c2 * B1 ((k : ℝ≥0) / n) x| ≤ ε ∧
                    |(∑ j ∈ Finset.range k, y.2.1 j) / Real.sqrt n - B2 ((k : ℝ≥0) / n) x| ≤ ε
          := by
            clear h0 hsys P1 P2a P2b P3 P4 P5a
            as_aux_lemma =>
              have A1 (T : ℕ) {Ω' : Type} [MeasurableSpace Ω'] [MeasurableSpace C(Set.Icc (0:ℝ≥0) T, ℝ)] [BorelSpace C(Set.Icc (0:ℝ≥0) T, ℝ)]
                 (b : Ω' → C(Set.Icc (0:ℝ≥0) T, ℝ)) (hb : ∀ t, Measurable fun ω => b ω t) : Measurable b := by
                have hball : ∀ (g : C(Set.Icc (0:ℝ≥0) T, ℝ)) (r : ℝ), MeasurableSet (b ⁻¹' Metric.closedBall g r) := by
                  intro g r
                  rcases lt_or_ge r 0 with hr | hr
                  · rw [Metric.closedBall_eq_empty.2 hr]; simp
                  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (0:ℝ≥0) T)
                  have : b ⁻¹' Metric.closedBall g r = ⋂ t ∈ D, {ω | dist (b ω t) (g t) ≤ r} := by
                    ext ω
                    simp only [Set.mem_preimage, Metric.mem_closedBall, Set.mem_iInter, Set.mem_ofPred_eq]
                    rw [ContinuousMap.dist_le hr]
                    constructor
                    · intro h t _; exact h t
                    · intro h t
                      have hcl : IsClosed {t | dist (b ω t) (g t) ≤ r} :=
                        isClosed_le (by fun_prop) continuous_const
                      have h1 : D ⊆ {t | dist (b ω t) (g t) ≤ r} := fun t ht => h t ht
                      have h2 := closure_minimal h1 hcl
                      rw [hDd.closure_eq] at h2
                      exact h2 (Set.mem_univ t)
                  rw [this]
                  refine MeasurableSet.biInter hDc fun t _ => ?_
                  exact measurableSet_le ((hb t).dist measurable_const) measurable_const
                refine measurable_of_isOpen fun s hs => ?_
                have : b ⁻¹' s = ⋃ (n : ℕ) (k : ℕ) (_ : Metric.closedBall (TopologicalSpace.denseSeq C(Set.Icc (0:ℝ≥0) T, ℝ) n) (1/((k:ℝ)+1)) ⊆ s), b ⁻¹' Metric.closedBall (TopologicalSpace.denseSeq C(Set.Icc (0:ℝ≥0) T, ℝ) n) (1/((k:ℝ)+1)) := by
                  ext ω
                  simp only [Set.mem_iUnion, Set.mem_preimage, exists_prop]
                  constructor
                  · intro h
                    obtain ⟨e, he, hes⟩ := Metric.isOpen_iff.1 hs _ h
                    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos he)
                    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq C(Set.Icc (0:ℝ≥0) T, ℝ)).exists_dist_lt (b ω) (ε := 1/((k:ℝ)+1)) (by positivity)
                    refine ⟨n, k, ?_, hn.le⟩
                    intro x hx
                    apply hes
                    rw [Metric.mem_closedBall] at hx
                    rw [Metric.mem_ball]
                    have := dist_triangle x (TopologicalSpace.denseSeq C(Set.Icc (0:ℝ≥0) T, ℝ) n) (b ω)
                    rw [dist_comm] at hn
                    linarith
                  · rintro ⟨n, k, h1, h2⟩; exact h1 h2
                rw [this]
                exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hball _ _

              -- portmanteau
              have A2 (N : ℕ) {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
                 (V : ℕ → Ω → (Fin N → ℝ) × (Fin N → ℝ) × ℝ) (V' : Ω' → (Fin N → ℝ) × (Fin N → ℝ) × ℝ)
                 (hV : ∀ n, 1 ≤ n → Measurable (V n)) (hV' : Measurable V')
                 (h : ∀ g : ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) →ᵇ ℝ, Tendsto (fun n => ∫ ω, g (V n ω) ∂P) atTop (𝓝 (∫ ω, g (V' ω) ∂P')))
                 (F : Set ((Fin N → ℝ) × (Fin N → ℝ) × ℝ)) (hF : IsOpen F) (c : ℝ≥0∞) (hc : c < P' (V' ⁻¹' F)) :
                 ∀ᶠ n in atTop, c < P (V n ⁻¹' F) := by
                let μs : ℕ → ProbabilityMeasure ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) := fun n =>
                  ⟨P.map (V (n+1)), Measure.isProbabilityMeasure_map (hV (n+1) (by omega)).aemeasurable⟩
                let μ : ProbabilityMeasure ((Fin N → ℝ) × (Fin N → ℝ) × ℝ) :=
                  ⟨P'.map V', Measure.isProbabilityMeasure_map hV'.aemeasurable⟩
                have hlim : Tendsto μs atTop (𝓝 μ) := by
                  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
                  intro g
                  have h1 := (tendsto_add_atTop_iff_nat 1).2 (h g)
                  have e1 : ∀ n, ∫ x, g x ∂(μs n : Measure _) = ∫ ω, g (V (n+1) ω) ∂P := fun n =>
                    integral_map (hV (n+1) (by omega)).aemeasurable g.continuous.aestronglyMeasurable
                  have e2 : ∫ x, g x ∂(μ : Measure _) = ∫ ω, g (V' ω) ∂P' :=
                    integral_map hV'.aemeasurable g.continuous.aestronglyMeasurable
                  simp only [e1, e2]
                  exact h1
                have h2 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hF
                have e3 : (μ : Measure _) F = P' (V' ⁻¹' F) := Measure.map_apply hV' hF.measurableSet
                rw [e3] at h2
                have h3 := eventually_lt_of_lt_liminf (hc.trans_le h2)
                obtain ⟨a, ha⟩ := eventually_atTop.1 h3
                filter_upwards [eventually_ge_atTop (a+1)] with n hn'
                obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
                have hn := ha n (by omega)
                have e4 : (μs n : Measure _) F = P (V (n+1) ⁻¹' F) := Measure.map_apply (hV _ (by omega)) hF.measurableSet
                rwa [e4] at hn

              -- cells
              have A3 {X Ω' : Type} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
                 [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (Φ : Ω' → X) (hΦ : Measurable Φ) (e ε : ℝ) (he : 0 < e) (hε : 0 < ε) [Nonempty X] :
                 ∃ (M : ℕ) (K : Fin M → Set X), (∀ i, IsCompact (K i)) ∧ (∀ i j, i ≠ j → Disjoint (K i) (K j)) ∧
                   ENNReal.ofReal (1 - ε) ≤ ∑ i, P' (Φ ⁻¹' K i) ∧ (∀ i, ∀ x ∈ K i, ∀ y ∈ K i, dist x y < 2 * e) ∧
                   ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ e ∧ ∀ i j, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, ρ ≤ dist x y := by
                let ν := P'.map Φ
                have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hΦ.aemeasurable
                let D : ℕ → Set X := disjointed fun n => Metric.ball (TopologicalSpace.denseSeq X n) e
                have hDm : ∀ n, MeasurableSet (D n) := fun n => MeasurableSet.disjointed (fun n => Metric.isOpen_ball.measurableSet) n
                have hDdis : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed _
                have hDu : ⋃ n, D n = Set.univ := by
                  rw [iUnion_disjointed]
                  refine Set.eq_univ_of_forall fun x => ?_
                  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt x he
                  exact Set.mem_iUnion.2 ⟨n, hn⟩
                have hsum : ∑' n, ν (D n) = 1 := by
                  rw [← measure_iUnion hDdis hDm, hDu, measure_univ]
                have hlt : ENNReal.ofReal (1 - ε/2) < 1 := by
                  rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith)
                have ht := ENNReal.tendsto_nat_tsum (fun n => ν (D n))
                rw [hsum] at ht
                obtain ⟨M, hM⟩ := (ht.eventually (lt_mem_nhds hlt)).exists
                have hK : ∀ i : Fin M, ∃ K, K ⊆ D i ∧ IsCompact K ∧ ν (D i) < ν K + ENNReal.ofReal (ε/2/(M+1)) := fun i =>
                  (hDm i).exists_isCompact_lt_add (measure_ne_top _ _) (by simp; positivity)
                choose K hKs hKc hKm using hK
                have hKdis : ∀ i j, i ≠ j → Disjoint (K i) (K j) := fun i j hij =>
                  (hDdis (fun h => hij (Fin.ext h))).mono (hKs i) (hKs j)
                refine ⟨M, K, hKc, hKdis, ?_, ?_, ?_⟩
                · have e1 : ∀ i, P' (Φ ⁻¹' K i) = ν (K i) := fun i => (Measure.map_apply hΦ (hKc i).measurableSet).symm
                  simp only [e1]
                  have h1 : ∑ i : Fin M, ν (D i) ≤ ∑ i, ν (K i) + ENNReal.ofReal (ε/2) := by
                    calc ∑ i : Fin M, ν (D i) ≤ ∑ i : Fin M, (ν (K i) + ENNReal.ofReal (ε/2/(M+1))) := Finset.sum_le_sum fun i _ => (hKm i).le
                      _ = ∑ i, ν (K i) + M * ENNReal.ofReal (ε/2/(M+1)) := by simp [Finset.sum_add_distrib]
                      _ ≤ _ := by
                        gcongr
                        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
                        apply ENNReal.ofReal_le_ofReal
                        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
                        nlinarith
                  rw [Fin.sum_univ_eq_sum_range (fun i => ν (D i)) M] at h1
                  have h2 := hM.le.trans h1
                  have h3 : ENNReal.ofReal (1 - ε) = ENNReal.ofReal (1 - ε/2) - ENNReal.ofReal (ε/2) := by
                    rw [← ENNReal.ofReal_sub _ (by positivity)]; congr 1; ring
                  rw [h3]
                  exact tsub_le_iff_right.2 h2
                · intro i x hx y hy
                  have hb : ∀ z ∈ K i, dist z (TopologicalSpace.denseSeq X i) < e := fun z hz => disjointed_le (fun n => Metric.ball (TopologicalSpace.denseSeq X n) e) i (hKs i hz)
                  have := dist_triangle_right x y (TopologicalSpace.denseSeq X i)
                  linarith [hb x hx, hb y hy]
                · have h1 : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, ρ ≤ dist x y := by
                    rw [eventually_all]; intro i
                    rw [eventually_all]; intro j
                    by_cases hij : i = j
                    · simp [hij]
                    obtain ⟨δ, hδ, hd⟩ := (hKdis i j hij).exists_thickenings (hKc i) (hKc j).isClosed
                    filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ _ x hx y hy
                    by_contra hcon
                    push Not at hcon
                    refine Set.disjoint_left.1 hd (Metric.self_subset_thickening hδ _ hx) ?_
                    exact Metric.mem_thickening_iff.2 ⟨y, hy, hcon.trans hρ.2⟩
                  obtain ⟨ρ, h, h'⟩ := (h1.and (Ioc_mem_nhdsGT he)).exists
                  exact ⟨ρ, h'.1, h'.2, h⟩

              have A4 (T : ℕ) (K : Set (C(Set.Icc (0:ℝ≥0) T, ℝ) × C(Set.Icc (0:ℝ≥0) T, ℝ) × ℝ)) (hK : IsCompact K) (r : ℝ) (hr : 0 < r) :
                 ∃ δ : ℝ, 0 < δ ∧ ∀ f ∈ K, ∀ s t, dist s t < δ → |f.1 s - f.1 t| < r ∧ |f.2.1 s - f.2.1 t| < r := by
                have hc : IsCompact (K ×ˢ (Set.univ : Set (Set.Icc (0:ℝ≥0) T))) := hK.prod isCompact_univ
                have h1 : Continuous (fun p : (C(Set.Icc (0:ℝ≥0) T, ℝ) × C(Set.Icc (0:ℝ≥0) T, ℝ) × ℝ) × Set.Icc (0:ℝ≥0) T => p.1.1 p.2) := by fun_prop
                have h2 : Continuous (fun p : (C(Set.Icc (0:ℝ≥0) T, ℝ) × C(Set.Icc (0:ℝ≥0) T, ℝ) × ℝ) × Set.Icc (0:ℝ≥0) T => p.1.2.1 p.2) := by fun_prop
                obtain ⟨d1, hd1, H1⟩ := Metric.uniformContinuousOn_iff.1 (hc.uniformContinuousOn_of_continuous h1.continuousOn) r hr
                obtain ⟨d2, hd2, H2⟩ := Metric.uniformContinuousOn_iff.1 (hc.uniformContinuousOn_of_continuous h2.continuousOn) r hr
                refine ⟨min d1 d2, lt_min hd1 hd2, fun f hf s t hst => ⟨?_, ?_⟩⟩
                · have := H1 (f, s) ⟨hf, trivial⟩ (f, t) ⟨hf, trivial⟩ (by simp [Prod.dist_eq]; exact hst.trans_le (min_le_left _ _))
                  simpa [Real.dist_eq] using this
                · have := H2 (f, s) ⟨hf, trivial⟩ (f, t) ⟨hf, trivial⟩ (by simp [Prod.dist_eq]; exact hst.trans_le (min_le_right _ _))
                  simpa [Real.dist_eq] using this

              have A5 (N l : ℕ) (hl : l ≤ N) (a : ℕ → ℝ) : (∑ j : Fin N, if (j:ℕ) < l then a j else 0) = ∑ j ∈ Finset.range l, a j := by
                rw [Fin.sum_univ_eq_sum_range (fun j => if j < l then a j else 0) N, ← Finset.sum_filter]
                congr 1
                ext j; simp; omega

              have A6 (n m : ℕ) (y : ℕ → ℝ) (l : ℕ) :
                 ∑ j ∈ Finset.range l, ((∑ j ∈ Finset.Ico ⌊(n : ℝ) * (((j : ℕ) : ℝ) / m)⌋₊ ⌊(n : ℝ) * (((j + 1 : ℕ) : ℝ) / m)⌋₊, y j) / Real.sqrt n)
                 = (∑ j ∈ Finset.range ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊, y j) / Real.sqrt n := by
                induction l with
                | zero => simp
                | succ l ih =>
                  rw [Finset.sum_range_succ, ih, ← add_div]
                  congr 1
                  exact Finset.sum_range_add_sum_Ico _ (Nat.floor_mono (by gcongr; omega))

              have A7 (n m k : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) : ∃ l : ℕ, ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊ ≤ k ∧
                      k ≤ ⌊(n : ℝ) * (((l + 1 : ℕ) : ℝ) / m)⌋₊ ∧ (l : ℝ) / m ≤ (k:ℝ) / n ∧ (k:ℝ)/n < (l:ℝ)/m + 1/m := by
                have hn0 : (0:ℝ) < n := by exact_mod_cast hn
                have hm0 : (0:ℝ) < m := by exact_mod_cast hm
                have h1 : (⌊(k:ℝ)/n * m⌋₊ : ℝ) / m ≤ (k:ℝ) / n := by
                  rw [div_le_iff₀ hm0]; exact Nat.floor_le (by positivity)
                have h2 : (k:ℝ)/n < (⌊(k:ℝ)/n * m⌋₊ : ℝ) / m + 1/m := by
                  rw [← add_div, lt_div_iff₀ hm0]; exact Nat.lt_floor_add_one _
                refine ⟨⌊(k:ℝ)/n * m⌋₊, ?_, ?_, h1, h2⟩
                · apply Nat.floor_le_of_le
                  calc (n:ℝ) * _ ≤ n * ((k:ℝ)/n) := by gcongr
                    _ = k := by field_simp
                · apply Nat.le_floor
                  calc (k:ℝ) = n * ((k:ℝ)/n) := by field_simp
                    _ ≤ _ := by
                      refine mul_le_mul_of_nonneg_left ?_ hn0.le
                      push_cast; rw [add_div]; exact h2.le

              have A8 (a n m : ℕ) (r : ℝ) : MeasurableSet {y : ℕ → ℝ | ∃ l < a, ∃ k : ℕ, ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊ ≤ k ∧
                      k ≤ ⌊(n : ℝ) * (((l + 1 : ℕ) : ℝ) / m)⌋₊ ∧
                      r < |(∑ j ∈ Finset.Ico ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊ k, y j) / Real.sqrt n|} := by
                refine measurableSet_setOfPred.2 (Measurable.exists fun l => measurable_const.and (Measurable.exists fun k => measurable_const.and (measurable_const.and ?_)))
                refine measurableSet_setOfPred.1 (measurableSet_lt measurable_const ?_)
                have : Measurable fun y : ℕ → ℝ => (∑ j ∈ Finset.Ico ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊ k, y j) / Real.sqrt n :=
                  (Finset.measurable_sum _ fun j _ => measurable_pi_apply j).div_const _
                exact this.abs

              have A9 (ε : ℝ) (M : ℕ) (a : Fin M → ℝ) (hε : 0 < ε) : ∃ d : ℝ, 0 < d ∧ ∀ i, 0 < a i → 3 * d ≤ ε * a i := by
                have h : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i, 0 < a i → 3 * d ≤ ε * a i := by
                  rw [eventually_all]; intro i
                  by_cases h : 0 < a i
                  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < ε * a i / 3 by positivity)] with d hd _
                    linarith [hd.2]
                  · exact Eventually.of_forall fun d h' => absurd h' h
                obtain ⟨d, hd, hd'⟩ := (h.and self_mem_nhdsWithin).exists
                exact ⟨d, hd', hd⟩
              intro ε hε
              let T : ℕ := ⌈1/ε⌉₊ + 1
              have hT : 1/ε < (T:ℝ) := by
                have := Nat.le_ceil (1/ε)
                simp only [T]; push_cast; linarith
              clear_value T
              let _ : MeasurableSpace C(Set.Icc (0:ℝ≥0) T, ℝ) := borel _
              have : BorelSpace C(Set.Icc (0:ℝ≥0) T, ℝ) := ⟨rfl⟩
              obtain ⟨b1, hb1⟩ : ∃ b : Ω' → C(Set.Icc (0:ℝ≥0) T, ℝ), ∀ ω t, b ω t = Real.sqrt c2 * B1 t ω :=
                ⟨fun ω => ⟨fun t => Real.sqrt c2 * B1 t ω, by
                  have := hB1.2.2 ω
                  fun_prop⟩, fun _ _ => rfl⟩
              obtain ⟨b2, hb2⟩ : ∃ b : Ω' → C(Set.Icc (0:ℝ≥0) T, ℝ), ∀ ω t, b ω t = B2 t ω :=
                ⟨fun ω => ⟨fun t => B2 t ω, by
                  have := hB2.2.2 ω
                  fun_prop⟩, fun _ _ => rfl⟩
              have hmb1 : Measurable b1 := A1 T b1 fun t => by
                simp only [hb1]; exact (hB1.2.1 t).const_mul _
              have hmb2 : Measurable b2 := A1 T b2 fun t => by
                simp only [hb2]; exact hB2.2.1 t
              have hΦ : Measurable (fun ω => (b1 ω, b2 ω, X0 ω)) := hmb1.prodMk (hmb2.prodMk hX0)
              obtain ⟨M, K, hKc, hKd, hKs, hKdiam, ρ, hρ, hρe, hsep⟩ :=
                A3 P' (fun ω => (b1 ω, b2 ω, X0 ω)) hΦ (ε/16) ε (by positivity) hε
              obtain ⟨δ, hδ, hequi⟩ := A4 T (⋃ i, K i) (isCompact_iUnion hKc) (ρ/8) (by positivity)
              obtain ⟨d, hd, hd3⟩ := A9 ε M (fun i => (P' ((fun ω => (b1 ω, b2 ω, X0 ω)) ⁻¹' K i)).toReal) hε
              obtain ⟨m1, hm1, H1⟩ := hoscξ T (ρ/8) d (by positivity) hd
              obtain ⟨m2, hm2, H2⟩ := hoscη T (ρ/8) d (by positivity) hd
              obtain ⟨m3, hm3⟩ := exists_nat_one_div_lt hδ
              obtain ⟨m, hmm1, hmm2, hmm3⟩ : ∃ m, m1 ≤ m ∧ m2 ≤ m ∧ m3 + 1 ≤ m :=
                ⟨max (max m1 m2) (m3+1), by simp, by simp, by simp⟩
              have hm : 1 ≤ m := hm1.trans hmm1
              have hm0 : (0:ℝ) < m := by exact_mod_cast hm
              have hmδ : 1/(m:ℝ) < δ := by
                refine lt_of_le_of_lt ?_ hm3
                apply one_div_le_one_div_of_le (by positivity)
                exact_mod_cast hmm3
              replace H1 := H1 m hmm1
              replace H2 := H2 m hmm2
              obtain ⟨N, hN⟩ : ∃ N, N = T * m := ⟨_, rfl⟩
              obtain ⟨S, hS⟩ : ∃ S : ℕ → (Fin N → ℝ) → ℝ, ∀ l v, S l v = ∑ j : Fin N, if (j:ℕ) < l then v j else 0 :=
                ⟨_, fun _ _ => rfl⟩
              have hScont : ∀ l, Continuous (S l) := by
                intro l
                have : S l = fun v => ∑ j : Fin N, if (j:ℕ) < l then v j else 0 := funext fun v => hS l v
                rw [this]
                refine continuous_finsetSum _ fun j _ => ?_
                split_ifs <;> fun_prop
              obtain ⟨gp, hgp⟩ : ∃ gp : ℕ → Set.Icc (0:ℝ≥0) T, ∀ l, l ≤ N → ((gp l : ℝ≥0) = (l:ℝ≥0)/m) := by
                refine ⟨fun l => Set.projIcc 0 (T:ℝ≥0) bot_le ((l:ℝ≥0)/m), fun l hl => ?_⟩
                have hmem : (l:ℝ≥0)/m ∈ Set.Icc (0:ℝ≥0) T := by
                  refine ⟨bot_le, ?_⟩
                  rw [div_le_iff₀ (by exact_mod_cast hm)]
                  rw [hN] at hl
                  exact_mod_cast hl
                simp only [Set.projIcc_of_mem _ hmem]
              -- the open sets
              obtain ⟨F, hF⟩ : ∃ F : Fin M → Set ((Fin N → ℝ) × (Fin N → ℝ) × ℝ), ∀ i, F i =
                  ⋃ f ∈ K i, ({v | |v.2.2 - f.2.2| < ρ/8} ∩ ⋂ l ∈ Finset.range (N+1), ({v | |S l v.1 - f.1 (gp l)| < ρ/8} ∩ {v | |S l v.2.1 - f.2.1 (gp l)| < ρ/8})) :=
                ⟨_, fun _ => rfl⟩
              have hFmem : ∀ i v, v ∈ F i ↔ ∃ f ∈ K i, |v.2.2 - f.2.2| < ρ/8 ∧ ∀ l ≤ N, |S l v.1 - f.1 (gp l)| < ρ/8 ∧ |S l v.2.1 - f.2.1 (gp l)| < ρ/8 := by
                intro i v
                rw [hF]
                simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff, exists_prop]
              have hFopen : ∀ i, IsOpen (F i) := by
                intro i
                rw [hF]
                refine isOpen_biUnion fun f _ => IsOpen.inter ?_ (isOpen_biInter_finset fun l _ => IsOpen.inter ?_ ?_)
                · exact isOpen_lt (by fun_prop) continuous_const
                · have := hScont l
                  exact isOpen_lt (by fun_prop) continuous_const
                · have := hScont l
                  exact isOpen_lt (by fun_prop) continuous_const
              -- the limit vector
              obtain ⟨V', hV'⟩ : ∃ V' : Ω' → (Fin N → ℝ) × (Fin N → ℝ) × ℝ, ∀ ω, V' ω =
                    ((fun l : Fin N => Real.sqrt c2 * (B1 (((l + 1 : ℕ) : ℝ≥0) / m) ω - B1 (((l : ℕ) : ℝ≥0) / m) ω)),
                     (fun l : Fin N => B2 (((l + 1 : ℕ) : ℝ≥0) / m) ω - B2 (((l : ℕ) : ℝ≥0) / m) ω),
                     X0 ω) := ⟨_, fun _ => rfl⟩
              have hV'm : Measurable V' := by
                rw [funext hV']
                refine Measurable.prodMk (measurable_pi_lambda _ fun l => ?_) (Measurable.prodMk (measurable_pi_lambda _ fun l => ?_) hX0)
                · exact ((hB1.2.1 _).sub (hB1.2.1 _)).const_mul _
                · exact (hB2.2.1 _).sub (hB2.2.1 _)
              have hsub : ∀ i, (fun ω => (b1 ω, b2 ω, X0 ω)) ⁻¹' K i ⊆ V' ⁻¹' F i := by
                intro i ω hω
                rw [Set.mem_preimage, hFmem]
                refine ⟨_, hω, ?_, fun l hl => ⟨?_, ?_⟩⟩
                · rw [hV']; simp; positivity
                · rw [hV', hS]
                  simp only
                  rw [A5 N l hl (fun l => Real.sqrt c2 * (B1 (((l + 1 : ℕ) : ℝ≥0) / m) ω - B1 (((l : ℕ) : ℝ≥0) / m) ω)), ← Finset.mul_sum,
                    Finset.sum_range_sub (fun l : ℕ => B1 ((l : ℝ≥0) / m) ω), hb1, hgp l hl]
                  simp [hB10]; positivity
                · rw [hV', hS]
                  simp only
                  rw [A5 N l hl (fun l => (B2 (((l + 1 : ℕ) : ℝ≥0) / m) ω - B2 (((l : ℕ) : ℝ≥0) / m) ω)), 
                    Finset.sum_range_sub (fun l : ℕ => B2 ((l : ℝ≥0) / m) ω), hb2, hgp l hl]
                  simp [hB20]; positivity
              -- the prelimit vector, as a function on path space
              obtain ⟨W, hW⟩ : ∃ W : ℕ → ((ℕ → ℝ) × (ℕ → ℝ) × ℝ) → (Fin N → ℝ) × (Fin N → ℝ) × ℝ, ∀ n y, W n y =
                    ((fun l : Fin N => (∑ j ∈ Finset.Ico ⌊(n : ℝ) * (((l : ℕ) : ℝ) / m)⌋₊ ⌊(n : ℝ) * (((l + 1 : ℕ) : ℝ) / m)⌋₊, y.1 j) / Real.sqrt n),
                     (fun l : Fin N => (∑ j ∈ Finset.Ico ⌊(n : ℝ) * (((l : ℕ) : ℝ) / m)⌋₊ ⌊(n : ℝ) * (((l + 1 : ℕ) : ℝ) / m)⌋₊, y.2.1 j) / Real.sqrt n),
                     y.2.2) := ⟨_, fun _ _ => rfl⟩
              have hWm : ∀ n, Measurable (W n) := by
                intro n
                rw [funext (hW n)]
                refine Measurable.prodMk (measurable_pi_lambda _ fun l => ?_) (Measurable.prodMk (measurable_pi_lambda _ fun l => ?_) measurable_snd.snd)
                · exact (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp measurable_fst).div_const _
                · exact (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp measurable_snd.fst).div_const _
              have hY : ∀ n, 1 ≤ n → Measurable (fun ω => (((fun j => ξ n j ω), (fun j => η n j ω), q n ω) : (ℕ → ℝ) × (ℕ → ℝ) × ℝ)) := by
                intro n hn
                exact Measurable.prodMk (measurable_pi_lambda _ fun j => hmξ n j hn) (Measurable.prodMk (measurable_pi_lambda _ fun j => hmη n j hn) (hq n hn))
              have hport : ∀ i, 0 < (P' ((fun ω => (b1 ω, b2 ω, X0 ω)) ⁻¹' K i)).toReal → ∀ᶠ n in atTop,
                  ENNReal.ofReal ((P' ((fun ω => (b1 ω, b2 ω, X0 ω)) ⁻¹' K i)).toReal - d) <
                  P ((fun ω => W n ((fun j => ξ n j ω), (fun j => η n j ω), q n ω)) ⁻¹' F i) := by
                intro i hi
                refine A2 N P' (fun n ω => W n ((fun j => ξ n j ω), (fun j => η n j ω), q n ω)) V' (fun n hn => (hWm n).comp (hY n hn)) hV'm ?_ (F i) (hFopen i) _ ?_
                · intro g
                  have := hfdd m N hm g
                  simp only [hW, hV']
                  exact this
                · refine lt_of_lt_of_le ?_ (measure_mono (hsub i))
                  refine lt_of_lt_of_eq ((ENNReal.ofReal_lt_ofReal_iff hi).2 (by linarith)) (ENNReal.ofReal_toReal (measure_ne_top _ _))
              obtain ⟨O, hO⟩ : ∃ O : ℕ → Set (ℕ → ℝ), ∀ n, O n = {y : ℕ → ℝ | ∃ l < T * m, ∃ k : ℕ, ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊ ≤ k ∧
                    k ≤ ⌊(n : ℝ) * (((l + 1 : ℕ) : ℝ) / m)⌋₊ ∧
                    ρ/8 < |(∑ j ∈ Finset.Ico ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊ k, y j) / Real.sqrt n|} := ⟨_, fun _ => rfl⟩
              have hOm : ∀ n, MeasurableSet (O n) := by
                intro n; rw [hO]; exact A8 _ _ _ _
              refine ⟨M, fun i => (fun ω => (b1 ω, b2 ω, X0 ω)) ⁻¹' K i, fun i => hΦ (hKc i).measurableSet,
                fun i j hij => (hKd i j hij).preimage _, hKs, ?_⟩
              have hport' : ∀ᶠ n in atTop, ∀ i, 0 < (P' ((fun ω => (b1 ω, b2 ω, X0 ω)) ⁻¹' K i)).toReal →
                  ENNReal.ofReal ((P' ((fun ω => (b1 ω, b2 ω, X0 ω)) ⁻¹' K i)).toReal - d) <
                  P ((fun ω => W n ((fun j => ξ n j ω), (fun j => η n j ω), q n ω)) ⁻¹' F i) := by
                rw [eventually_all]; intro i
                by_cases hi : 0 < (P' ((fun ω => (b1 ω, b2 ω, X0 ω)) ⁻¹' K i)).toReal
                · filter_upwards [hport i hi] with n hn _ using hn
                · exact Eventually.of_forall fun n h => absurd h hi
              filter_upwards [hport', H1, H2, eventually_ge_atTop 1] with n hp h1 h2 hn
              have hn0 : (0:ℝ) < n := by exact_mod_cast hn
              -- grid sums
              have hWS1 : ∀ y l, l ≤ N → S l (W n y).1 = (∑ j ∈ Finset.range ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊, y.1 j) / Real.sqrt n := by
                intro y l hl
                rw [hW, hS]
                simp only
                rw [A5 N l hl (fun l => (∑ j ∈ Finset.Ico ⌊(n : ℝ) * (((l : ℕ) : ℝ) / m)⌋₊ ⌊(n : ℝ) * (((l + 1 : ℕ) : ℝ) / m)⌋₊, y.1 j) / Real.sqrt n)]
                exact A6 n m y.1 l
              have hWS2 : ∀ y l, l ≤ N → S l (W n y).2.1 = (∑ j ∈ Finset.range ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊, y.2.1 j) / Real.sqrt n := by
                intro y l hl
                rw [hW, hS]
                simp only
                rw [A5 N l hl (fun l => (∑ j ∈ Finset.Ico ⌊(n : ℝ) * (((l : ℕ) : ℝ) / m)⌋₊ ⌊(n : ℝ) * (((l + 1 : ℕ) : ℝ) / m)⌋₊, y.2.1 j) / Real.sqrt n)]
                exact A6 n m y.2.1 l
              have hgrid : ∀ t : Set.Icc (0:ℝ≥0) T, ∃ l ≤ N, dist t (gp l) < δ := by
                intro t
                refine ⟨⌊(t:ℝ) * m⌋₊, ?_, ?_⟩
                · rw [hN]
                  apply Nat.floor_le_of_le
                  have h := t.2.2
                  rw [← NNReal.coe_le_coe] at h
                  push_cast at h ⊢
                  gcongr
                · have hle : ⌊(t:ℝ) * m⌋₊ ≤ N := by
                    rw [hN]
                    apply Nat.floor_le_of_le
                    have h := t.2.2
                    rw [← NNReal.coe_le_coe] at h
                    push_cast at h ⊢
                    gcongr
                  rw [Subtype.dist_eq, hgp _ hle, NNReal.dist_eq]
                  push_cast
                  have e1 : (⌊(t:ℝ) * m⌋₊ : ℝ) / m ≤ t := by
                    rw [div_le_iff₀ hm0]; exact Nat.floor_le (by positivity)
                  have e2 : (t:ℝ) < (⌊(t:ℝ) * m⌋₊ : ℝ) / m + 1/m := by
                    rw [← add_div, lt_div_iff₀ hm0]; exact Nat.lt_floor_add_one _
                  rw [abs_lt]; constructor <;> linarith
              refine ⟨fun i => (W n ⁻¹' F i ∩ Prod.fst ⁻¹' (O n)ᶜ) ∩ (fun y => y.2.1) ⁻¹' (O n)ᶜ, ?_, ?_, ?_, ?_⟩
              · intro i
                exact ((hWm n (hFopen i).measurableSet).inter (measurable_fst (hOm n).compl)).inter (measurable_snd.fst (hOm n).compl)
              · intro i j hij
                rw [Set.disjoint_left]
                intro y hyi hyj
                obtain ⟨f, hf, hf0, hfl⟩ := (hFmem i _).1 hyi.1.1
                obtain ⟨g, hg, hg0, hgl⟩ := (hFmem j _).1 hyj.1.1
                have hfg := hsep i j hij f hf g hg
                have hle : dist f g ≤ ρ/2 := by
                  rw [Prod.dist_eq, Prod.dist_eq]
                  refine max_le ?_ (max_le ?_ ?_)
                  · rw [ContinuousMap.dist_le (by positivity)]
                    intro t
                    obtain ⟨l, hl, htl⟩ := hgrid t
                    have e1 := (hequi f (Set.mem_iUnion.2 ⟨i, hf⟩) _ _ htl).1
                    have e2 := (hequi g (Set.mem_iUnion.2 ⟨j, hg⟩) _ _ htl).1
                    have e3 := (hfl l hl).1
                    have e4 := (hgl l hl).1
                    rw [abs_lt] at e1 e2 e3 e4
                    rw [Real.dist_eq, abs_le]; constructor <;> linarith
                  · rw [ContinuousMap.dist_le (by positivity)]
                    intro t
                    obtain ⟨l, hl, htl⟩ := hgrid t
                    have e1 := (hequi f (Set.mem_iUnion.2 ⟨i, hf⟩) _ _ htl).2
                    have e2 := (hequi g (Set.mem_iUnion.2 ⟨j, hg⟩) _ _ htl).2
                    have e3 := (hfl l hl).2
                    have e4 := (hgl l hl).2
                    rw [abs_lt] at e1 e2 e3 e4
                    rw [Real.dist_eq, abs_le]; constructor <;> linarith
                  · rw [abs_lt] at hf0 hg0
                    rw [Real.dist_eq, abs_le]; constructor <;> linarith
                linarith
              · intro i
                by_cases hi : 0 < (P' ((fun ω => (b1 ω, b2 ω, X0 ω)) ⁻¹' K i)).toReal
                · have hpi := hp i hi
                  have hd3i := hd3 i hi
                  rw [← ENNReal.ofReal_toReal (measure_ne_top P' ((fun ω => (b1 ω, b2 ω, X0 ω)) ⁻¹' K i)), ← ENNReal.ofReal_mul' hi.le]
                  have hcov : ((fun ω => W n ((fun j => ξ n j ω), (fun j => η n j ω), q n ω)) ⁻¹' F i) ⊆
                      ({ω | (((fun j => ξ n j ω), (fun j => η n j ω), q n ω) : (ℕ → ℝ) × (ℕ → ℝ) × ℝ) ∈ (W n ⁻¹' F i ∩ Prod.fst ⁻¹' (O n)ᶜ) ∩ (fun y => y.2.1) ⁻¹' (O n)ᶜ} ∪
                      {ω | (fun j => ξ n j ω) ∈ O n}) ∪ {ω | (fun j => η n j ω) ∈ O n} := by
                    intro ω hω
                    by_cases h1 : (fun j => ξ n j ω) ∈ O n
                    · exact Or.inl (Or.inr h1)
                    by_cases h2 : (fun j => η n j ω) ∈ O n
                    · exact Or.inr h2
                    exact Or.inl (Or.inl ⟨⟨hω, h1⟩, h2⟩)
                  have hP1 : P {ω | (fun j => ξ n j ω) ∈ O n} ≤ ENNReal.ofReal d := by rw [hO]; exact h1
                  have hP2 : P {ω | (fun j => η n j ω) ∈ O n} ≤ ENNReal.ofReal d := by rw [hO]; exact h2
                  have hb := hpi.le.trans ((measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add le_rfl hP1)) hP2)))
                  rw [add_assoc, ← ENNReal.ofReal_add hd.le hd.le] at hb
                  refine le_trans ?_ (tsub_le_iff_right.2 hb)
                  rw [← ENNReal.ofReal_sub _ (by positivity)]
                  apply ENNReal.ofReal_le_ofReal
                  linarith
                · have h0 : P' ((fun ω => (b1 ω, b2 ω, X0 ω)) ⁻¹' K i) = 0 := by
                    have := le_antisymm (not_lt.1 hi) ENNReal.toReal_nonneg
                    rcases (ENNReal.toReal_eq_zero_iff _).1 this with h | h
                    · exact h
                    · exact absurd h (measure_ne_top _ _)
                  simp [h0]
              · rintro i y ⟨⟨hy1, hy2⟩, hy3⟩ x hx
                obtain ⟨f, hf, hf0, hfl⟩ := (hFmem i _).1 hy1
                have hfx := hKdiam i f hf _ hx
                rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at hfx
                obtain ⟨hx1, hx2, hx3⟩ := hfx
                simp only at hx1 hx2 hx3
                refine ⟨?_, fun k hk => ?_⟩
                · rw [Real.dist_eq] at hx3
                  have : (W n y).2.2 = y.2.2 := by rw [hW]
                  rw [this] at hf0
                  rw [abs_lt] at hx3 hf0
                  rw [abs_le]; constructor <;> linarith
                obtain ⟨l, hl1, hl2, hl3, hl4⟩ := A7 n m k hn hm
                have hkT : (k:ℝ)/n < T := by
                  refine lt_of_le_of_lt ?_ hT
                  rw [div_le_iff₀ hn0]; calc (k:ℝ) ≤ n/ε := hk
                    _ = 1/ε * n := by ring
                have hlT : l < T * m := by
                  have : (l:ℝ)/m < T := lt_of_le_of_lt hl3 hkT
                  rw [div_lt_iff₀ hm0] at this
                  exact_mod_cast this
                have hlN : l ≤ N := hN ▸ hlT.le
                have hmem : (k:ℝ≥0)/n ∈ Set.Icc (0:ℝ≥0) T := by
                  refine ⟨bot_le, ?_⟩
                  rw [← NNReal.coe_le_coe]; push_cast; exact hkT.le
                have hdist : dist (⟨_, hmem⟩ : Set.Icc (0:ℝ≥0) T) (gp l) < δ := by
                  rw [Subtype.dist_eq, hgp l hlN, NNReal.dist_eq]
                  push_cast
                  rw [abs_lt]; constructor <;> linarith
                have e0 := hequi f (Set.mem_iUnion.2 ⟨i, hf⟩) _ _ hdist
                have e1 := hfl l hlN
                rw [hWS1 y l hlN, hWS2 y l hlN] at e1
                have e2 : |(∑ j ∈ Finset.Ico ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊ k, y.1 j) / Real.sqrt n| ≤ ρ/8 := by
                  by_contra hcon
                  push Not at hcon
                  apply hy2
                  show _ ∈ O n
                  rw [hO]
                  exact ⟨l, hlT, k, hl1, hl2, hcon⟩
                have e3 : |(∑ j ∈ Finset.Ico ⌊(n : ℝ) * ((l : ℝ) / m)⌋₊ k, y.2.1 j) / Real.sqrt n| ≤ ρ/8 := by
                  by_contra hcon
                  push Not at hcon
                  apply hy3
                  show _ ∈ O n
                  rw [hO]
                  exact ⟨l, hlT, k, hl1, hl2, hcon⟩
                have e4 := lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := f.1) (g := b1 x) ⟨_, hmem⟩) hx1
                have e5 := lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := f.2.1) (g := b2 x) ⟨_, hmem⟩) hx2
                rw [hb1, Real.dist_eq] at e4
                rw [hb2, Real.dist_eq] at e5
                simp only at e4 e5
                rw [← Finset.sum_range_add_sum_Ico _ hl1, ← Finset.sum_range_add_sum_Ico _ hl1, add_div, add_div]
                obtain ⟨e0a, e0b⟩ := e0
                obtain ⟨e1a, e1b⟩ := e1
                rw [abs_lt] at e0a e0b e1a e1b e4 e5
                rw [abs_le] at e2 e3
                constructor
                · rw [abs_le]; constructor <;> linarith
                · rw [abs_le]; constructor <;> linarith
          have P6a (μ β : ℝ) (hμ : 0 < μ) (lam : ℕ → ℝ) (hlam : ∀ n : ℕ, 1 ≤ n → 0 < lam n ∧ lam n < n * μ)
              (hβlim : Tendsto (fun n : ℕ => (1 - lam n / (n * μ)) * Real.sqrt n) atTop (𝓝 β))
              (u : ℕ → ℕ → ℝ) (hu : ∀ n j, 1 ≤ n → 1 ≤ j → 0 ≤ u n j)
              (hfin : ∀ n, 1 ≤ n → ∀ t : ℝ, 0 ≤ t → renewalCount (partialSum (u n)) t ≠ ⊤)
              (w : ℝ≥0 → ℝ) (hw : Continuous w) (hw0 : w 0 = 0)
              (hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k : ℝ) ≤ n / ε →
                |(∑ j ∈ Finset.range k, (1 - lam n * u n (j + 1))) / Real.sqrt n - w ((k : ℝ≥0) / n)| ≤ ε) :
              ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ T →
                |(((renewalCount (partialSum (u n)) t).toNat : ℝ) - lam n * t) / Real.sqrt n
                  - w (μ * t).toNNReal| ≤ ε := by
            clear h0 hsys P1 P2a P2b P3 P4 P5a P5b
            as_aux_lemma =>
              intro T hT ε hε
              have hW' : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k : ℝ) ≤ n / ε →
                  |(∑ j ∈ Finset.range k, (1 - lam n * u n (j + 1))) / Real.sqrt n
                    - w ((k : ℝ) / n).toNNReal| ≤ ε := by
                intro e he
                filter_upwards [hconv e he] with n hn k hk
                have h1 := hn k hk
                have h2 : ((k : ℝ) / n).toNNReal = (k : ℝ≥0) / n := by
                  rw [Real.toNNReal_div' (Nat.cast_nonneg n), Real.toNNReal_natCast, Real.toNNReal_natCast]
                rw [h2]
                exact h1
              obtain ⟨S, hS⟩ : ∃ S : ℕ → ℕ → ℝ, ∀ n k,
                  S n k = ∑ j ∈ Finset.range k, (1 - lam n * u n (j + 1)) := ⟨_, fun _ _ => rfl⟩
              obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ, ∀ x, v x = w x.toNNReal := ⟨_, fun _ => rfl⟩
              have hvc : Continuous v := by
                have : v = fun x => w x.toNNReal := funext hv
                rw [this]
                exact hw.comp continuous_real_toNNReal
              simp only [← hS, ← hv] at hW' ⊢
              have hP : ∀ n k, partialSum (u n) k = ∑ j ∈ Finset.range k, u n (j + 1) := by
                intro n k
                unfold partialSum
                induction k with
                | zero => simp
                | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
              have hsum : ∀ n k, lam n * partialSum (u n) k = k - S n k := by
                intro n k
                rw [hP, hS, Finset.sum_sub_distrib, Finset.mul_sum]
                simp
              have hmono : ∀ n, 1 ≤ n → ∀ i j, i ≤ j → partialSum (u n) i ≤ partialSum (u n) j := by
                intro n hn i j hij
                rw [hP, hP]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
                  (fun x _ _ => hu n (x + 1) hn (by omega))
              have hK : ∀ n, 1 ≤ n → ∀ t : ℝ, 0 ≤ t →
                  partialSum (u n) (renewalCount (partialSum (u n)) t).toNat ≤ t ∧
                  t < partialSum (u n) ((renewalCount (partialSum (u n)) t).toNat + 1) := by
                intro n hn t ht
                have hf := hfin n hn t ht
                obtain ⟨K, hKe⟩ := ENat.ne_top_iff_exists.mp hf
                have hle : ∀ m : ℕ, partialSum (u n) m ≤ t → m ≤ K := by
                  intro m hm
                  have : (m : ℕ∞) ≤ renewalCount (partialSum (u n)) t := by
                    unfold renewalCount
                    exact le_iSup₂_of_le m hm le_rfl
                  rw [← hKe] at this
                  exact_mod_cast this
                rw [← hKe, ENat.toNat_natCast]
                constructor
                · by_contra hc
                  have hub : renewalCount (partialSum (u n)) t ≤ ((K - 1 : ℕ) : ℕ∞) := by
                    unfold renewalCount
                    refine iSup₂_le fun m hm => ?_
                    have h1 := hle m hm
                    have h2 : m ≠ K := fun h => hc (h ▸ hm)
                    have h3 : m ≤ K - 1 := by omega
                    exact_mod_cast h3
                  rw [← hKe] at hub
                  have h4 : K ≤ K - 1 := by exact_mod_cast hub
                  have h5 : K = 0 := by omega
                  apply hc
                  rw [h5, hP]
                  simpa using ht
                · by_contra hc
                  have := hle (K + 1) (not_lt.mp hc)
                  omega
              have hlim : Tendsto (fun n : ℕ => lam n / n) atTop (𝓝 μ) := by
                have h1 : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
                  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
                have h2 := ((hβlim.mul h1).const_sub 1).const_mul μ
                simp only [mul_zero, sub_zero, mul_one] at h2
                refine h2.congr' ?_
                filter_upwards [eventually_ge_atTop 1] with n hn
                have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
                have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
                field_simp
                ring
              obtain ⟨M, hM⟩ : ∃ M : ℝ, M = μ * T + 3 := ⟨_, rfl⟩
              have hμT : 0 ≤ μ * T := by positivity
              have hM0 : 0 < M := by linarith
              obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x ∈ Set.Icc 0 M, |v x| ≤ C := by
                obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn
                  hvc.continuousOn
                exact ⟨C, fun x hx => by simpa using hC x hx⟩
              have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 ⟨le_rfl, hM0.le⟩)
              obtain ⟨δ, hδ, huc⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Icc 0 M, ∀ y ∈ Set.Icc 0 M, |x - y| < δ →
                  |v x - v y| < ε / 4 := by
                have h := (isCompact_Icc (a := (0 : ℝ)) (b := M)).uniformContinuousOn_of_continuous
                  hvc.continuousOn
                obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp h (ε / 4) (by positivity)
                exact ⟨δ, hδ, fun x hx y hy hxy => h x hx y hy hxy⟩
              obtain ⟨e, he0, heε, he1, heM⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ ε / 4 ∧ e ≤ 1 ∧ e ≤ 1 / M :=
                ⟨min (min (ε / 4) 1) (1 / M), by positivity,
                  (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
                  min_le_right _ _⟩
              have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
                Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
              obtain ⟨d, hd0, hd1, hdδ⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ d ≤ δ / 4 :=
                ⟨min 1 (δ / 4), by positivity, min_le_left _ _, min_le_right _ _⟩
              have hd' : 0 < d / (T + 1) := by positivity
              filter_upwards [hW' e he0, eventually_ge_atTop 1, hsqrt.eventually_ge_atTop ((C + 4) / d),
                hsqrt.eventually_ge_atTop (4 / ε), hsqrt.eventually_ge_atTop 1,
                Metric.tendsto_nhds.mp hlim _ hd'] with n hWn hn hs1 hs2 hs3 hl t ht htT
              obtain ⟨hl0, hlμ⟩ := hlam n hn
              obtain ⟨hk1, hk2⟩ := hK n hn t ht
              generalize (renewalCount (partialSum (u n)) t).toNat = K at hk1 hk2 ⊢
              have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
              obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt n := ⟨_, rfl⟩
              have hss : s * s = n := by rw [hs]; exact Real.mul_self_sqrt hn0.le
              rw [← hs] at hs1 hs2 hs3 hWn ⊢
              have hspos : 0 < s := by linarith
              have hs1' : (C + 4) ≤ d * s := by
                rw [div_le_iff₀ hd0] at hs1; linarith
              have hbig : (C + 4) * s ≤ d * n := by
                have := mul_le_mul_of_nonneg_right hs1' hspos.le
                rw [mul_assoc, hss] at this; exact this
              have hWk : ∀ k : ℕ, (k : ℝ) ≤ M * n → |S n k / s - v ((k : ℝ) / n)| ≤ e := by
                intro k hk
                apply hWn k
                rw [le_div_iff₀ he0]
                have : M * e ≤ 1 := by
                  rw [le_div_iff₀ hM0] at heM; linarith
                have h1 := mul_le_mul_of_nonneg_right hk he0.le
                have h2 := mul_le_mul_of_nonneg_left this hn0.le
                linarith
              have hkn : ∀ k : ℕ, (k : ℝ) ≤ M * n → (k : ℝ) / n ∈ Set.Icc 0 M := by
                intro k hk
                exact ⟨by positivity, by rw [div_le_iff₀ hn0]; exact hk⟩
              have hSb : ∀ k : ℕ, (k : ℝ) ≤ M * n → |S n k| ≤ (C + 1) * s := by
                intro k hk
                have h1 := hWk k hk
                have h2 := hC _ (hkn k hk)
                have h3 : |S n k / s| ≤ C + 1 := by
                  rw [abs_le] at h1 h2 ⊢
                  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
                rwa [abs_div, abs_of_pos hspos, div_le_iff₀ hspos] at h3
              have hlt : lam n * t ≤ μ * T * n := by
                have : lam n * t ≤ (n * μ) * T := mul_le_mul hlμ.le htT ht (by positivity)
                linarith
              have hKM : ((K + 1 : ℕ) : ℝ) ≤ M * n := by
                have hk0 : ((⌊(μ * T + 2) * n⌋₊ : ℕ) : ℝ) ≤ (μ * T + 2) * n := Nat.floor_le (by positivity)
                have hk0' := Nat.lt_floor_add_one ((μ * T + 2) * (n : ℝ))
                generalize ⌊(μ * T + 2) * (n : ℝ)⌋₊ = k0 at hk0 hk0'
                have hk0M : (k0 : ℝ) ≤ M * n := by rw [hM]; linarith
                have hlt' : K < k0 := by
                  by_contra hc
                  have h1 := (hmono n hn k0 K (not_lt.mp hc)).trans hk1
                  have h2 := mul_le_mul_of_nonneg_left h1 hl0.le
                  rw [hsum] at h2
                  have h3 := (abs_le.mp (hSb k0 hk0M)).2
                  have h4 := mul_le_mul_of_nonneg_right hd1 hn0.le
                  linarith
                have : ((K + 1 : ℕ) : ℝ) ≤ k0 := by exact_mod_cast hlt'
                linarith
              have hKM' : (K : ℝ) ≤ M * n := by push_cast at hKM; linarith
              have hup : (K : ℝ) - lam n * t ≤ S n K := by
                have := mul_le_mul_of_nonneg_left hk1 hl0.le
                rw [hsum] at this; linarith
              have hlo : S n (K + 1) - 1 ≤ (K : ℝ) - lam n * t := by
                have := mul_le_mul_of_nonneg_left hk2.le hl0.le
                rw [hsum] at this; push_cast at this; linarith
              have hb1 := abs_le.mp (hSb K hKM')
              have hb2 := abs_le.mp (hSb (K + 1) hKM)
              have hlam2 : |lam n * t - μ * t * n| ≤ d * n := by
                rw [Real.dist_eq] at hl
                have h1 : lam n * t - μ * t * n = (lam n / n - μ) * (t * n) := by field_simp
                rw [h1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t * (n : ℝ))]
                have h2 : |lam n / n - μ| * (t * n) ≤ d / (T + 1) * ((T + 1) * n) :=
                  mul_le_mul hl.le (mul_le_mul_of_nonneg_right (by linarith) hn0.le) (by positivity)
                    (by positivity)
                have h3 : d / (T + 1) * ((T + 1) * n) = d * n := by field_simp
                linarith
              have hlam3 := abs_le.mp hlam2
              have hdn : d * n ≤ δ / 4 * n := mul_le_mul_of_nonneg_right hdδ hn0.le
              have hμt : μ * t ∈ Set.Icc 0 M := by
                refine ⟨by positivity, ?_⟩
                have := mul_le_mul_of_nonneg_left htT hμ.le
                linarith
              have hδn : 0 < δ * n := by positivity
              have hc1 : |v ((K : ℝ) / n) - v (μ * t)| < ε / 4 := by
                apply huc _ (hkn K hKM') _ hμt
                have h1 : (K : ℝ) / n - μ * t = (K - μ * t * n) / n := by field_simp
                rw [h1, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0, abs_lt]
                constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2, hlam3.1, hlam3.2]
              have hc2 : |v (((K + 1 : ℕ) : ℝ) / n) - v (μ * t)| < ε / 4 := by
                apply huc _ (hkn (K + 1) hKM) _ hμt
                have h1 : ((K + 1 : ℕ) : ℝ) / n - μ * t = (((K + 1 : ℕ) : ℝ) - μ * t * n) / n := by field_simp
                rw [h1, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0, abs_lt]
                push_cast
                constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2, hlam3.1, hlam3.2]
              have hd1 := abs_le.mp (hWk K hKM')
              have hd2 := abs_le.mp (hWk (K + 1) hKM)
              rw [abs_lt] at hc1 hc2
              have hinv : 1 / s ≤ ε / 4 := by
                rw [div_le_iff₀ hspos]
                rw [div_le_iff₀ hε] at hs2
                linarith
              have hu1 : ((K : ℝ) - lam n * t) / s ≤ S n K / s := div_le_div_of_nonneg_right hup hspos.le
              have hl1 : S n (K + 1) / s - 1 / s ≤ ((K : ℝ) - lam n * t) / s := by
                rw [← sub_div]; exact div_le_div_of_nonneg_right hlo hspos.le
              rw [abs_le]
              constructor <;> linarith [hd1.1, hd1.2, hd2.1, hd2.2, hc1.1, hc1.2, hc2.1, hc2.2]
          have P6b (μ β : ℝ) (hμ : 0 < μ) (lam : ℕ → ℝ) (hlam : ∀ n : ℕ, 1 ≤ n → 0 < lam n ∧ lam n < n * μ)
              (hβlim : Tendsto (fun n : ℕ => (1 - lam n / (n * μ)) * Real.sqrt n) atTop (𝓝 β))
              (a : ℕ → ℝ → ℝ) (s : ℕ → ℝ → ℝ) (q0 : ℕ → ℝ) (Q : ℕ → ℝ → ℕ)
              (hs0 : ∀ n, 1 ≤ n → s n 0 = 0) (hsm : ∀ n, 1 ≤ n → MonotoneOn (s n) (Set.Ici 0))
              (hcad : ∀ n, 1 ≤ n → IsCadlag (fun t => (Q n t : ℝ)))
              (hint : ∀ n, 1 ≤ n → ∀ t : ℝ, 0 ≤ t →
                IntervalIntegrable (fun r => min ((Q n r : ℝ)) (n : ℝ)) volume 0 t)
              (heqn : ∀ n, 1 ≤ n → ∀ t : ℝ, 0 ≤ t → (Q n t : ℝ) = q0 n + 1 + a n t
                - s n (μ * ∫ r in (0 : ℝ)..t, min ((Q n r : ℝ)) (n : ℝ)))
              (w1 w2 : ℝ≥0 → ℝ) (hw1 : Continuous w1) (hw2 : Continuous w2) (hw10 : w1 0 = 0) (hw20 : w2 0 = 0)
              (ha : ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ T →
                |(a n t - lam n * t) / Real.sqrt n - w1 (μ * t).toNNReal| ≤ ε)
              (hsconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k : ℝ) ≤ n / ε →
                |(s n k - k) / Real.sqrt n - w2 ((k : ℝ≥0) / n)| ≤ ε)
              (x0 : ℝ) (hz : Tendsto (fun n : ℕ => ((Q n 0 : ℝ) - n) / Real.sqrt n) atTop (𝓝 x0))
              (Y : ℝ → ℝ) (hY : ContinuousOn Y (Set.Ici 0))
              (hYeq : ∀ t : ℝ, 0 ≤ t → Y t = x0 - μ * (∫ r in (0 : ℝ)..t, (β + min (Y r) 0))
                + w1 (μ * t).toNNReal - w2 (μ * t).toNNReal) :
              ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ T →
                |((Q n t : ℝ) - n) / Real.sqrt n - Y t| ≤ ε := by
            clear h0 hsys P1 P2a P2b P3 P4 P5a P5b P6a
            as_aux_lemma =>
              have G : ∀ (T e : ℝ) (f : ℝ → ℝ), 0 ≤ T → 0 ≤ e → IntervalIntegrable f volume 0 T →
                  (∀ t ∈ Set.Icc 0 T, 0 ≤ f t) →
                  (∀ t ∈ Set.Icc 0 T, f t ≤ e + μ * ∫ r in (0:ℝ)..t, f r) →
                  ∀ t ∈ Set.Icc 0 T, e + μ * (∫ r in (0:ℝ)..t, f r) ≤ e * Real.exp (μ * t) := by
                intro T e f hT he hfi hf0 hf
                set J : ℝ → ℝ := fun t => e + μ * ∫ r in (0:ℝ)..t, f r with hJ
                have hJc : ContinuousOn J (Set.Icc 0 T) := by
                  have h1 : ContinuousOn (fun t => ∫ r in (0:ℝ)..t, f r) (Set.uIcc 0 T) :=
                    intervalIntegral.continuousOn_primitive_interval
                      (by rw [Set.uIcc_of_le hT]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hfi)
                  rw [Set.uIcc_of_le hT] at h1
                  exact continuousOn_const.add (continuousOn_const.mul h1)
                set J' : ℝ → ℝ := Set.IccExtend hT (Set.domRestrict (Set.Icc 0 T) J) with hJ'
                have hJ'c : Continuous J' := (continuousOn_iff_continuous_domRestrict.1 hJc).Icc_extend'
                have hJJ : ∀ t ∈ Set.Icc 0 T, J' t = J t := fun t ht => by
                  rw [hJ', Set.IccExtend_of_mem hT _ ht]; rfl
                have hsub : ∀ t ∈ Set.Icc 0 T, IntervalIntegrable f volume 0 t := fun t ht =>
                  hfi.mono_set (by
                    rw [Set.uIcc_of_le hT, Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc le_rfl ht.2)
                have hJ0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ J t := fun t ht => (hf0 t ht).trans (hf t ht)
                set K : ℝ → ℝ := fun t => ∫ r in (0:ℝ)..t, J' r with hK
                have hKd : ∀ t, HasDerivAt K (J' t) t := fun t =>
                  intervalIntegral.integral_hasDerivAt_right (hJ'c.intervalIntegrable _ _)
                    (hJ'c.stronglyMeasurableAtFilter _ _) hJ'c.continuousAt
                have hK0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ K t := fun t ht =>
                  intervalIntegral.integral_nonneg ht.1 (fun u hu => by
                    have hu' : u ∈ Set.Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
                    rw [hJJ u hu']; exact hJ0 u hu')
                have hJK : ∀ t ∈ Set.Icc 0 T, J t ≤ e + μ * K t := fun t ht => by
                  have : (∫ r in (0:ℝ)..t, f r) ≤ ∫ r in (0:ℝ)..t, J' r :=
                    intervalIntegral.integral_mono_on ht.1 (hsub t ht) (hJ'c.intervalIntegrable _ _)
                      (fun u hu => by
                        have hu' : u ∈ Set.Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
                        rw [hJJ u hu']; exact hf u hu')
                  have := mul_le_mul_of_nonneg_left this hμ.le
                  simp only [hJ, hK]; linarith
                have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := K) (f' := J') (δ := 0) (K := μ)
                  (ε := e) (a := 0) (b := T) (fun t _ => (hKd t).continuousAt.continuousWithinAt)
                  (fun t _ => (hKd t).hasDerivWithinAt) (by simp [hK])
                  (fun t ht => by
                    have ht' : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.le⟩
                    rw [hJJ t ht', Real.norm_of_nonneg (hJ0 t ht'), Real.norm_of_nonneg (hK0 t ht')]
                    linarith [hJK t ht'])
                intro t ht
                have h1 := hgr t ht
                rw [Real.norm_of_nonneg (hK0 t ht), gronwallBound_of_K_ne_0 hμ.ne'] at h1
                have h2 := hJK t ht
                have h3 : μ * K t ≤ μ * (0 * Real.exp (μ * (t - 0)) + e / μ * (Real.exp (μ * (t - 0)) - 1)) :=
                  mul_le_mul_of_nonneg_left h1 hμ.le
                have h4 : μ * (0 * Real.exp (μ * (t - 0)) + e / μ * (Real.exp (μ * (t - 0)) - 1))
                    = e * Real.exp (μ * t) - e := by
                  rw [sub_zero]; field_simp; ring
                rw [h4] at h3
                have : J t ≤ e * Real.exp (μ * t) := by linarith
                exact this
              set W1 : ℝ → ℝ := fun x => w1 x.toNNReal with hW1
              set W2 : ℝ → ℝ := fun x => w2 x.toNNReal with hW2
              have hW1c : Continuous W1 := hw1.comp continuous_real_toNNReal
              have hW2c : Continuous W2 := hw2.comp continuous_real_toNNReal
              have UC : ∀ X ε : ℝ, 0 < ε → ∃ δ > 0, ∀ u ∈ Set.Icc 0 X, ∀ v ∈ Set.Icc 0 X,
                  |u - v| < δ → |W2 u - W2 v| ≤ ε := by
                intro X ε hε
                have h := (isCompact_Icc (a := (0:ℝ)) (b := X)).uniformContinuousOn_of_continuous
                  hW2c.continuousOn
                obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 h ε hε
                refine ⟨δ, hδ, fun u hu v hv huv => ?_⟩
                have := h u hu v hv (by rwa [Real.dist_eq])
                rw [Real.dist_eq] at this
                exact this.le
              have hsq : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
                Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
              have hsqs : ∀ C η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, C / Real.sqrt n < η := by
                intro C η hη
                exact (hsq.const_div_atTop C).eventually_lt_const hη
              have hns : ∀ C η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, C / (n:ℝ) < η := by
                intro C η hη
                exact ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop C).eventually_lt_const hη
              have hV : ∀ X : ℝ, 0 ≤ X → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, 0 ≤ x → x ≤ n * X →
                  |(s n x - x) / Real.sqrt n - W2 (x / n)| ≤ ε := by
                intro X hX ε hε
                obtain ⟨δ, hδ, hu⟩ := UC (X+1) (ε/3) (by linarith)
                set ε' := min (ε/3) (1/(X+1)) with hε'
                have hε'0 : 0 < ε' := lt_min (by linarith) (by positivity)
                filter_upwards [hsconv ε' hε'0, hsqs 1 (ε/3) (by linarith), hns 1 δ hδ, eventually_ge_atTop 1]
                  with n h1 h2 h3 hn x hx0 hx
                have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
                have hnp : (0:ℝ) < n := by linarith
                have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnp
                have key : ∀ k : ℕ, (k:ℝ) ≤ n * (X+1) → |(s n k - k) / Real.sqrt n - W2 ((k:ℝ)/n)| ≤ ε/3 := by
                  intro k hk
                  have hk' : (k:ℝ) ≤ n / ε' := by
                    rw [le_div_iff₀ hε'0]
                    calc (k:ℝ) * ε' ≤ (n * (X+1)) * (1/(X+1)) :=
                          mul_le_mul hk (min_le_right _ _) hε'0.le (by positivity)
                      _ = n := by field_simp
                  have h := h1 k hk'
                  have e1 : ((k:ℝ)/n).toNNReal = (k:ℝ≥0)/n := by
                    rw [Real.toNNReal_div (Nat.cast_nonneg k), Real.toNNReal_natCast, Real.toNNReal_natCast]
                  simp only [hW2, e1]
                  exact h.trans (min_le_left _ _)
                set k := ⌊x⌋₊ with hk
                have hk1 : (k:ℝ) ≤ x := Nat.floor_le hx0
                have hk2 : x < k + 1 := Nat.lt_floor_add_one x
                have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
                have kb := key k (by nlinarith)
                have kb' := key (k+1) (by push_cast; nlinarith)
                push_cast at kb'
                have m1 : s n k ≤ s n x := hsm n hn hk0 hx0 hk1
                have m2 : s n x ≤ s n (k+1) := hsm n hn hx0 (by simp only [Set.mem_Ici]; linarith) hk2.le
                have hxm : x / n ∈ Set.Icc 0 (X+1) := ⟨by positivity, by rw [div_le_iff₀ hnp]; nlinarith⟩
                have hkm : (k:ℝ) / n ∈ Set.Icc 0 (X+1) := ⟨by positivity, by rw [div_le_iff₀ hnp]; nlinarith⟩
                have hkm' : ((k:ℝ)+1) / n ∈ Set.Icc 0 (X+1) :=
                  ⟨by positivity, by rw [div_le_iff₀ hnp]; nlinarith⟩
                have u1 := hu _ hkm _ hxm (by
                  rw [← sub_div, abs_div, abs_of_pos hnp]
                  refine lt_of_le_of_lt ?_ h3
                  gcongr; rw [abs_le]; constructor <;> linarith)
                have u2 := hu _ hkm' _ hxm (by
                  rw [← sub_div, abs_div, abs_of_pos hnp]
                  refine lt_of_le_of_lt ?_ h3
                  gcongr; rw [abs_le]; constructor <;> linarith)
                have l1 : (s n k - k) / Real.sqrt n - 1 / Real.sqrt n ≤ (s n x - x) / Real.sqrt n := by
                  rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hsn.le
                have l2 : (s n x - x) / Real.sqrt n ≤ (s n (k+1) - (k+1)) / Real.sqrt n + 1 / Real.sqrt n := by
                  rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hsn.le
                rw [abs_le] at *
                constructor <;> linarith [kb.1, kb.2, kb'.1, kb'.2, u1.1, u1.2, u2.1, u2.2]
              have hc : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, |(lam n - n * μ) / Real.sqrt n + μ * β| ≤ η := by
                intro η hη
                have h := (hβlim.const_mul (-μ)).add_const (μ * β)
                have h0 : -μ * β + μ * β = 0 := by ring
                rw [h0] at h
                have h2 := h.abs
                rw [abs_zero] at h2
                filter_upwards [h2.eventually_lt_const hη, eventually_ge_atTop 1] with n h3 hn
                have hnp : (0:ℝ) < n := by exact_mod_cast hn
                have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnp
                have e1 : (lam n - n * μ) / Real.sqrt n = -μ * ((1 - lam n / (n * μ)) * Real.sqrt n) := by
                  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnp.le
                  rw [div_eq_iff hsn.ne']
                  have : -μ * ((1 - lam n / (n * μ)) * Real.sqrt n) * Real.sqrt n
                    = -μ * (1 - lam n / (n * μ)) * (Real.sqrt n * Real.sqrt n) := by ring
                  rw [this, hss]; field_simp; ring
                rw [e1]; exact h3.le
              intro T hT
              set Z : ℕ → ℝ → ℝ := fun n t => ((Q n t : ℝ) - n) / Real.sqrt n with hZ
              set m : ℕ → ℝ → ℝ := fun n t => min (Z n t) 0 with hm
              set D : ℕ → ℝ → ℝ := fun n t => μ * ∫ r in (0 : ℝ)..t, min ((Q n r : ℝ)) (n : ℝ) with hD
              have hmQ : ∀ n : ℕ, 1 ≤ n → ∀ r, min ((Q n r : ℝ)) (n : ℝ) = n + Real.sqrt n * m n r := by
                intro n hn r
                have hnp : (0:ℝ) < n := by exact_mod_cast hn
                have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnp
                simp only [hm, hZ]
                rw [mul_min_of_nonneg _ _ hsn.le, mul_div_cancel₀ _ hsn.ne', mul_zero, ← min_add_add_left]
                congr 1 <;> ring
              have hmi : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (m n) volume 0 t := by
                intro n hn t ht
                have hnp : (0:ℝ) < n := by exact_mod_cast hn
                have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnp
                have h := ((hint n hn t ht).sub (intervalIntegrable_const (c := (n:ℝ)))).div_const (Real.sqrt n)
                refine h.congr (fun r _ => ?_)
                simp only [hmQ n hn r]
                rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hsn.ne']
              have hDm : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 ≤ t →
                  D n t = μ * (n * t) + Real.sqrt n * (μ * ∫ r in (0:ℝ)..t, m n r) := by
                intro n hn t ht
                simp only [hD]
                rw [intervalIntegral.integral_congr (g := fun r => (n:ℝ) + Real.sqrt n * m n r)
                  (fun r _ => hmQ n hn r)]
                rw [intervalIntegral.integral_add intervalIntegrable_const ((hmi n hn t ht).const_mul _),
                  intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
                simp only [smul_eq_mul, sub_zero]; ring
              have hD0 : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 ≤ t → 0 ≤ D n t := by
                intro n hn t ht
                exact mul_nonneg hμ.le (intervalIntegral.integral_nonneg ht (fun u _ => by positivity))
              have hDT : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 ≤ t → t ≤ T → D n t ≤ n * (μ * T) := by
                intro n hn t ht htT
                have h1 : (∫ r in (0 : ℝ)..t, min ((Q n r : ℝ)) (n : ℝ)) ≤ ∫ r in (0 : ℝ)..t, (n:ℝ) :=
                  intervalIntegral.integral_mono_on ht (hint n hn t ht) intervalIntegrable_const
                    (fun u _ => min_le_right _ _)
                rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
                have h2 : t * n ≤ T * n := by gcongr
                calc D n t ≤ μ * (T * n) := mul_le_mul_of_nonneg_left (h1.trans h2) hμ.le
                  _ = _ := by ring
              have hDn : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 ≤ t → t ≤ T → D n t / n ∈ Set.Icc 0 (μ * T) := by
                intro n hn t ht htT
                have hnp : (0:ℝ) < n := by exact_mod_cast hn
                refine ⟨div_nonneg (hD0 n hn t ht) hnp.le, ?_⟩
                rw [div_le_iff₀ hnp]; linarith [hDT n hn t ht htT]
              have hR : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ T →
                  |Z n t - (x0 - μ * β * t + W1 (μ * t) - μ * (∫ r in (0:ℝ)..t, m n r) - W2 (D n t / n))| ≤ η := by
                intro η hη
                have hη5 : 0 < η / 5 := by linarith
                have hz' : ∀ᶠ n : ℕ in atTop, |Z n 0 - x0| < η/5 := by
                  have := (Metric.tendsto_nhds.1 hz) (η/5) hη5
                  simpa only [Real.dist_eq] using this
                filter_upwards [hz', ha T hT (η/5) hη5, hV (μ*T) (by positivity) (η/5) hη5,
                  hc (η/5/(T+1)) (by positivity), eventually_ge_atTop 1] with n h1 h2 h3 h4 hn t ht htT
                have hnp : (0:ℝ) < n := by exact_mod_cast hn
                have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnp
                have a0 := h2 0 le_rfl hT
                simp only [mul_zero, Real.toNNReal_zero, hw10, sub_zero] at a0
                have at' := h2 t ht htT
                have vt := h3 (D n t) (hD0 n hn t ht) (hDT n hn t ht htT)
                have ct : |((lam n - n * μ) / Real.sqrt n + μ * β) * t| ≤ η/5 := by
                  rw [abs_mul, abs_of_nonneg ht]
                  calc _ ≤ η/5/(T+1) * (T+1) := by gcongr; linarith
                    _ = η/5 := by field_simp
                have q0e := heqn n hn 0 le_rfl
                simp only [intervalIntegral.integral_same, mul_zero, hs0 n hn, sub_zero] at q0e
                have qt := heqn n hn t ht
                change (Q n t : ℝ) = q0 n + 1 + a n t - s n (D n t) at qt
                have hde := hDm n hn t ht
                have hid : Z n t = Z n 0 - a n 0 / Real.sqrt n + (a n t - lam n * t) / Real.sqrt n
                    + (lam n - n * μ) / Real.sqrt n * t - μ * (∫ r in (0:ℝ)..t, m n r)
                    - (s n (D n t) - D n t) / Real.sqrt n := by
                  simp only [hZ]
                  rw [qt, q0e]
                  have hII : μ * (∫ r in (0:ℝ)..t, m n r) = (D n t - μ * (n * t)) / Real.sqrt n := by
                    rw [hde]; field_simp; ring
                  rw [hII]
                  field_simp; ring
                have hfin : Z n t - (x0 - μ * β * t + W1 (μ * t) - μ * (∫ r in (0:ℝ)..t, m n r) - W2 (D n t / n))
                  = (Z n 0 - x0) - a n 0 / Real.sqrt n + ((a n t - lam n * t) / Real.sqrt n - W1 (μ * t))
                    + ((lam n - n * μ) / Real.sqrt n + μ * β) * t
                    - ((s n (D n t) - D n t) / Real.sqrt n - W2 (D n t / n)) := by
                  rw [hid]; ring
                rw [hfin]
                have at2 : |(a n t - lam n * t) / Real.sqrt n - W1 (μ * t)| ≤ η/5 := at'
                rw [abs_lt] at h1
                rw [abs_le] at a0 at2 ct vt ⊢
                constructor <;> linarith [h1.1, h1.2, a0.1, a0.2, at2.1, at2.2, ct.1, ct.2, vt.1, vt.2]
              have habsm : ∀ n t, |m n t| ≤ |Z n t| := by
                intro n t
                simp only [hm]
                rcases le_total (Z n t) 0 with h | h
                · rw [min_eq_left h]
                · rw [min_eq_right h, abs_zero]; exact abs_nonneg _
              have hC0 : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ t ∈ Set.Icc 0 T, ∀ u ∈ Set.Icc 0 (μ * T),
                  |x0 - μ * β * t + W1 (μ * t) - W2 u| ≤ C0 := by
                have hcont : Continuous (fun p : ℝ × ℝ => x0 - μ * β * p.1 + W1 (μ * p.1) - W2 p.2) := by
                  fun_prop
                obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := T)).prod
                  (isCompact_Icc (a := (0:ℝ)) (b := μ * T))).exists_bound_of_continuousOn hcont.continuousOn
                refine ⟨max C 0, le_max_right _ _, fun t ht u hu => ?_⟩
                exact (hC (t, u) ⟨ht, hu⟩).trans (le_max_left _ _)
              obtain ⟨C0, hC00, hC0⟩ := hC0
              have hB : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc 0 T, |m n t| ≤ (C0 + 1) * Real.exp (μ * T) := by
                filter_upwards [hR 1 one_pos, eventually_ge_atTop 1] with n h1 hn
                have hle : ∀ t ∈ Set.Icc 0 T, |m n t| ≤ (C0 + 1) + μ * ∫ r in (0:ℝ)..t, |m n r| := by
                  intro t ht
                  have h2 := h1 t ht.1 ht.2
                  have h3 := hC0 t ht _ (hDn n hn t ht.1 ht.2)
                  have h4 : |∫ r in (0:ℝ)..t, m n r| ≤ ∫ r in (0:ℝ)..t, |m n r| :=
                    intervalIntegral.abs_integral_le_integral_abs ht.1
                  have h5 : |μ * ∫ r in (0:ℝ)..t, m n r| ≤ μ * ∫ r in (0:ℝ)..t, |m n r| := by
                    rw [abs_mul, abs_of_pos hμ]; exact mul_le_mul_of_nonneg_left h4 hμ.le
                  refine (habsm n t).trans ?_
                  rw [abs_le] at h2 h3 h5 ⊢
                  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]
                intro t ht
                have hg := G T (C0+1) (fun r => |m n r|) hT (by linarith) (hmi n hn T hT).abs
                  (fun t _ => abs_nonneg _) hle t ht
                refine ((hle t ht).trans hg).trans ?_
                have : μ * t ≤ μ * T := mul_le_mul_of_nonneg_left ht.2 hμ.le
                gcongr
              intro ε hε
              have hE : 0 < Real.exp (μ * T) := Real.exp_pos _
              set η := ε / (2 * Real.exp (μ * T)) with hη
              have hη0 : 0 < η := by positivity
              obtain ⟨δ, hδ, hu⟩ := UC (μ * T) η hη0
              filter_upwards [hR η hη0, hB, hsqs (μ * (T * ((C0 + 1) * Real.exp (μ * T)))) δ hδ,
                eventually_ge_atTop 1] with n h1 h2 h3 hn
              have hnp : (0:ℝ) < n := by exact_mod_cast hn
              have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnp
              have hYi : ∀ t ∈ Set.Icc 0 T, IntervalIntegrable (fun r => min (Y r) 0) volume 0 t := by
                intro t ht
                apply ContinuousOn.intervalIntegrable
                rw [Set.uIcc_of_le ht.1]
                exact ContinuousOn.inf (hY.mono Set.Icc_subset_Ici_self) continuousOn_const
              have hle : ∀ t ∈ Set.Icc 0 T, |Z n t - Y t| ≤ 2 * η + μ * ∫ r in (0:ℝ)..t, |m n r - min (Y r) 0| := by
                intro t ht
                have hmT := hmi n hn t ht.1
                have hw : |D n t / n - μ * t| < δ := by
                  have e1 : D n t / n - μ * t = (μ * ∫ r in (0:ℝ)..t, m n r) / Real.sqrt n := by
                    rw [hDm n hn t ht.1]
                    have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnp.le
                    generalize (∫ r in (0:ℝ)..t, m n r) = A
                    rw [div_sub' hnp.ne', div_eq_div_iff hnp.ne' hsn.ne']
                    linear_combination (μ * A) * hss
                  rw [e1, abs_div, abs_of_pos hsn, abs_mul, abs_of_pos hμ]
                  refine lt_of_le_of_lt ?_ h3
                  have e2 : |∫ r in (0:ℝ)..t, m n r| ≤ T * ((C0 + 1) * Real.exp (μ * T)) := by
                    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := t)
                      (f := m n) (C := (C0 + 1) * Real.exp (μ * T)) (fun r hr => by
                        rw [Set.uIoc_of_le ht.1] at hr
                        exact h2 r ⟨hr.1.le, hr.2.trans ht.2⟩)
                    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at this
                    refine this.trans ?_
                    rw [mul_comm]
                    have := ht.2
                    gcongr
                  gcongr
                have hw2 := hu _ (hDn n hn t ht.1 ht.2) (μ * t)
                  ⟨mul_nonneg hμ.le ht.1, mul_le_mul_of_nonneg_left ht.2 hμ.le⟩ hw
                have h4 := h1 t ht.1 ht.2
                have hYt := hYeq t ht.1
                rw [intervalIntegral.integral_add intervalIntegrable_const (hYi t ht),
                  intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hYt
                change Y t = x0 - μ * (t * β + ∫ r in (0:ℝ)..t, min (Y r) 0) + W1 (μ * t) - W2 (μ * t) at hYt
                have h5 : |μ * ∫ r in (0:ℝ)..t, (m n r - min (Y r) 0)|
                    ≤ μ * ∫ r in (0:ℝ)..t, |m n r - min (Y r) 0| := by
                  rw [abs_mul, abs_of_pos hμ]
                  exact mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs ht.1) hμ.le
                rw [intervalIntegral.integral_sub hmT (hYi t ht)] at h5
                rw [abs_le] at h4 h5 hw2 ⊢
                constructor <;> nlinarith [h4.1, h4.2, h5.1, h5.2, hw2.1, hw2.2]
              intro t ht htT
              have hlip : ∀ t, |m n t - min (Y t) 0| ≤ |Z n t - Y t| := by
                intro t
                have := abs_min_sub_min_le_max (Z n t) 0 (Y t) 0
                simpa using this
              have hg := G T (2 * η) (fun r => |m n r - min (Y r) 0|) hT (by linarith)
                ((hmi n hn T hT).sub (hYi T ⟨hT, le_rfl⟩)).abs (fun t _ => abs_nonneg _)
                (fun t ht => (hlip t).trans (hle t ht)) t ⟨ht, htT⟩
              refine ((hle t ⟨ht, htT⟩).trans hg).trans ?_
              have hmt : μ * t ≤ μ * T := mul_le_mul_of_nonneg_left htT hμ.le
              calc 2 * η * Real.exp (μ * t) ≤ 2 * η * Real.exp (μ * T) := by gcongr
                _ = ε := by rw [hη]; field_simp
          have P7 (μ β : ℝ) (hμ : 0 < μ) {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω')
              [IsProbabilityMeasure P'] (b : ℝ≥0 → Ω' → ℝ) (hb : IsStandardBM P' b) (hb0 : ∀ ω, b 0 ω = 0)
              (X0 : Ω' → ℝ) (hX0 : Measurable X0) :
              ∃ q : Ω' → ℝ → ℝ, (∀ ω, q ω 0 = X0 ω) ∧ IsAdaptedToInitialAndBM b X0 q ∧
                (∀ ω, ContinuousOn (q ω) (Set.Ici 0)) ∧
                ∀ ω, ∀ t : ℝ, 0 ≤ t → q ω t = X0 ω + (∫ s in (0 : ℝ)..t, drift μ β 0 (q ω s)) +
                  Real.sqrt (2 * μ) * b t.toNNReal ω := by
            clear h0 hsys P1 P2a P2b P3 P4 P5a P5b P6a P6b
            as_aux_lemma =>
              classical
              obtain ⟨-, hbm, hbc⟩ := hb
              obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = drift μ β 0 := ⟨_, rfl⟩
              rw [← hF]
              have hFe : ∀ x, F x = -(μ * (β + min x 0)) := by
                intro x
                rw [hF]
                unfold drift
                split_ifs with h
                · rw [min_eq_left h]
                · rw [min_eq_right (le_of_lt (not_le.mp h))]; ring
              have hFl : ∀ x y, |F x - F y| ≤ μ * |x - y| := by
                intro x y
                rw [hFe, hFe]
                have h1 : -(μ * (β + min x 0)) - -(μ * (β + min y 0)) = -(μ * (min x 0 - min y 0)) := by ring
                rw [h1, abs_neg, abs_mul, abs_of_pos hμ]
                have h2 := abs_min_sub_min_le_max x 0 y 0
                have h3 : |min x 0 - min y 0| ≤ |x - y| := by simpa using h2
                gcongr
              have hFc : Continuous F := by
                have : F = fun x => -(μ * (β + min x 0)) := funext hFe
                rw [this]; fun_prop
              -- measurability of integrals
              have hmeas : ∀ {Ω : Type} [MeasurableSpace Ω] (H : Ω → ℝ → ℝ) (t : ℝ), 0 ≤ t →
                  (∀ ω, Continuous (H ω)) → (∀ s, 0 ≤ s → s ≤ t → Measurable (fun ω => H ω s)) →
                  Measurable (fun ω => ∫ s in (0 : ℝ)..t, H ω s) := by
                intro Ω _ H t ht hc hm
                have h1 : Measurable (Function.uncurry (fun (s : ℝ) (ω : Ω) => H ω (min (max s 0) t))) := by
                  apply measurable_uncurry_of_continuous_of_measurable
                  · intro ω
                    exact (hc ω).comp (by fun_prop)
                  · intro s
                    exact hm _ (le_min (le_max_right _ _) ht) (min_le_right _ _)
                have h2 : StronglyMeasurable (fun ω : Ω => ∫ s, (fun p : Ω × ℝ => H p.1 (min (max p.2 0) t)) (ω, s)
                    ∂(volume.restrict (Set.Ioc 0 t))) := by
                  exact StronglyMeasurable.integral_prod_right'
                    (f := fun p : Ω × ℝ => H p.1 (min (max p.2 0) t))
                    (h1.comp measurable_swap).stronglyMeasurable
                have h3 : (fun ω => ∫ s in (0 : ℝ)..t, H ω s) = (fun ω : Ω => ∫ s,
                    (fun p : Ω × ℝ => H p.1 (min (max p.2 0) t)) (ω, s) ∂(volume.restrict (Set.Ioc 0 t))) := by
                  funext ω
                  rw [intervalIntegral.integral_of_le ht]
                  apply setIntegral_congr_fun measurableSet_Ioc
                  intro s hs
                  simp only
                  rw [max_eq_left hs.1.le, min_eq_left hs.2]
                rw [h3]
                exact h2.measurable
              -- Picard iterates
              obtain ⟨P, hP0, hPs⟩ : ∃ P : (ℝ → ℝ) → ℕ → ℝ → ℝ, (∀ g, P g 0 = g) ∧
                  (∀ g k, P g (k + 1) = fun t => g t + ∫ s in (0 : ℝ)..t, F (P g k s)) :=
                ⟨fun g k => Nat.rec g (fun _ p => fun t => g t + ∫ s in (0 : ℝ)..t, F (p s)) k,
                  fun _ => rfl, fun _ _ => rfl⟩
              have hPc : ∀ g, Continuous g → ∀ k, Continuous (P g k) := by
                intro g hg k
                induction k with
                | zero => rw [hP0]; exact hg
                | succ k ih =>
                  rw [hPs]
                  exact hg.add (intervalIntegral.continuous_primitive
                    (fun a b => (hFc.comp ih).intervalIntegrable a b) 0)
              have hPi : ∀ g, Continuous g → ∀ k a c, IntervalIntegrable (fun s => F (P g k s)) volume a c :=
                fun g hg k a c => (hFc.comp (hPc g hg k)).intervalIntegrable a c
              have hadd : ∀ {Ω : Type} [MeasurableSpace Ω] (f g : Ω → ℝ), Measurable f → Measurable g →
                  Measurable (fun ω => f ω + g ω) := fun f g hf hg => hf.add hg
              have hbound : ∀ g, Continuous g → ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, 0 ≤ C ∧ ∀ k t, 0 ≤ t → t ≤ T →
                  |P g (k + 1) t - P g k t| ≤ C * ((μ * t) ^ k / (k.factorial : ℝ)) := by
                intro g hg T hT
                obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
                  (hFc.comp hg).continuousOn
                have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, hT⟩)
                refine ⟨M * T, by positivity, ?_⟩
                intro k
                induction k with
                | zero =>
                  intro t h0 h1
                  rw [hPs, hP0]
                  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := M)
                    (f := fun s => F (g s)) (by
                      intro s hs
                      rw [Set.uIoc_of_le h0] at hs
                      exact hM s ⟨hs.1.le, hs.2.trans h1⟩)
                  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg h0] at this
                  simp only [add_sub_cancel_left, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
                  exact this.trans (by gcongr)
                | succ k ih =>
                  intro t h0 h1
                  have e1 : P g (k + 1 + 1) t - P g (k + 1) t =
                      ∫ s in (0:ℝ)..t, (F (P g (k + 1) s) - F (P g k s)) := by
                    rw [intervalIntegral.integral_sub
                      (hPi g hg (k+1) _ _) (hPi g hg k _ _)]
                    rw [hPs g (k + 1)]
                    have : P g (k + 1) t = g t + ∫ s in (0 : ℝ)..t, F (P g k s) := by rw [hPs g k]
                    simp only [this]
                    ring
                  rw [e1]
                  have e2 : ‖∫ s in (0:ℝ)..t, (F (P g (k + 1) s) - F (P g k s))‖ ≤
                      ∫ s in (0:ℝ)..t, (M * T * μ ^ (k + 1) / (k.factorial : ℝ)) * s ^ k := by
                    apply intervalIntegral.norm_integral_le_of_norm_le h0
                    · refine Filter.Eventually.of_forall ?_
                      intro s hs
                      rw [Real.norm_eq_abs]
                      refine (hFl _ _).trans ?_
                      refine (mul_le_mul_of_nonneg_left (ih s hs.1.le (hs.2.trans h1)) hμ.le).trans ?_
                      apply le_of_eq
                      rw [mul_pow]; ring
                    · exact (by fun_prop : Continuous fun s : ℝ =>
                        (M * T * μ ^ (k + 1) / (k.factorial : ℝ)) * s ^ k).intervalIntegrable _ _
                  rw [Real.norm_eq_abs] at e2
                  refine e2.trans (le_of_eq ?_)
                  rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
                  push_cast
                  have : (k.factorial : ℝ) ≠ 0 := by positivity
                  have : (k : ℝ) + 1 ≠ 0 := by positivity
                  field_simp
                  ring
              have hunif : ∀ g, Continuous g → ∀ T : ℝ, 0 ≤ T → ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
                  (∀ t, 0 ≤ t → t ≤ T → ∃ l, Tendsto (fun k => P g k t) atTop (𝓝 l)) ∧
                  ∀ k t l, 0 ≤ t → t ≤ T → Tendsto (fun k => P g k t) atTop (𝓝 l) → |P g k t - l| ≤ e k := by
                intro g hg T hT
                obtain ⟨C, hC, hCb⟩ := hbound g hg T hT
                obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ, d = fun k => C * ((μ * T) ^ k / (k.factorial : ℝ)) := ⟨_, rfl⟩
                have hds : Summable d := by
                  rw [hd]; exact (Real.summable_pow_div_factorial (μ * T)).mul_left C
                have hdist : ∀ t, 0 ≤ t → t ≤ T → ∀ k, dist (P g k t) (P g (k + 1) t) ≤ d k := by
                  intro t h0 h1 k
                  rw [dist_comm, Real.dist_eq, hd]
                  refine (hCb k t h0 h1).trans ?_
                  simp only
                  gcongr
                refine ⟨fun k => ∑' m, d (k + m), ?_, ?_, ?_⟩
                · have := tendsto_sum_nat_add d
                  simpa only [add_comm] using this
                · intro t h0 h1
                  exact cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable d (hdist t h0 h1) hds)
                · intro k t l h0 h1 hl
                  rw [← Real.dist_eq]
                  exact dist_le_tsum_of_dist_le_of_tendsto d (hdist t h0 h1) hds hl k
              have picard : ∀ g, Continuous g → ∃ q : ℝ → ℝ, ContinuousOn q (Set.Ici 0) ∧
                  (∀ t, 0 ≤ t → Tendsto (fun k => P g k t) atTop (𝓝 (q t))) ∧
                  ∀ t, 0 ≤ t → q t = g t + ∫ s in (0 : ℝ)..t, F (q s) := by
                intro g hg
                have hex : ∀ t : ℝ, ∃ l, 0 ≤ t → Tendsto (fun k => P g k t) atTop (𝓝 l) := by
                  intro t
                  by_cases h : 0 ≤ t
                  · obtain ⟨e, -, h2, -⟩ := hunif g hg t h
                    obtain ⟨l, hl⟩ := h2 t h le_rfl
                    exact ⟨l, fun _ => hl⟩
                  · exact ⟨0, fun h' => absurd h' h⟩
                choose q hq using hex
                have hqc : ∀ T : ℝ, 0 ≤ T → ContinuousOn q (Set.Icc 0 T) := by
                  intro T hT
                  obtain ⟨e, he, -, hel⟩ := hunif g hg T hT
                  have hU : TendstoUniformlyOn (fun k => P g k) q atTop (Set.Icc 0 T) := by
                    rw [Metric.tendstoUniformlyOn_iff]
                    intro ε hε
                    filter_upwards [he.eventually (gt_mem_nhds hε)] with k hk t ht
                    rw [dist_comm, Real.dist_eq]
                    exact (hel k t _ ht.1 ht.2 (hq t ht.1)).trans_lt hk
                  exact hU.continuousOn (Filter.Eventually.frequently
                    (Filter.Eventually.of_forall fun k => (hPc g hg k).continuousOn))
                refine ⟨q, ?_, hq, ?_⟩
                · intro t ht
                  have h1 := hqc (t + 1) (by have : (0:ℝ) ≤ t := ht; linarith) t
                    ⟨ht, by linarith⟩
                  refine h1.mono_of_mem_nhdsWithin ?_
                  rw [← Set.Ici_inter_Iic]
                  exact Filter.inter_mem self_mem_nhdsWithin
                    (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith)))
                · intro t ht
                  obtain ⟨e, he, -, hel⟩ := hunif g hg t ht
                  have hi : Tendsto (fun k => ∫ s in (0:ℝ)..t, F (P g k s)) atTop
                      (𝓝 (∫ s in (0:ℝ)..t, F (q s))) := by
                    rw [tendsto_iff_dist_tendsto_zero]
                    have hz : Tendsto (fun k => μ * e k * t) atTop (𝓝 0) := by
                      have := (he.const_mul μ).mul_const t
                      simpa using this
                    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hz
                    have hqi : IntervalIntegrable (fun s => F (q s)) volume 0 t := by
                      apply ContinuousOn.intervalIntegrable
                      rw [Set.uIcc_of_le ht]
                      exact hFc.comp_continuousOn (hqc t ht)
                    rw [Real.dist_eq, ← intervalIntegral.integral_sub
                      (hPi g hg k _ _) hqi]
                    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
                      (C := μ * e k) (f := fun s => F (P g k s) - F (q s)) (by
                        intro s hs
                        rw [Set.uIoc_of_le ht] at hs
                        rw [Real.norm_eq_abs]
                        refine (hFl _ _).trans ?_
                        exact mul_le_mul_of_nonneg_left (hel k s _ hs.1.le hs.2 (hq s hs.1.le)) hμ.le)
                    rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at this
                  have h1 : Tendsto (fun k => P g (k + 1) t) atTop (𝓝 (q t)) :=
                    (hq t ht).comp (tendsto_add_atTop_nat 1)
                  have h2 : Tendsto (fun k => P g (k + 1) t) atTop
                      (𝓝 (g t + ∫ s in (0:ℝ)..t, F (q s))) := by
                    simp only [hPs]
                    exact hi.const_add _
                  exact tendsto_nhds_unique h1 h2
              obtain ⟨G, hG⟩ : ∃ G : Ω' → ℝ → ℝ,
                  G = fun ω t => X0 ω + Real.sqrt (2 * μ) * b t.toNNReal ω := ⟨_, rfl⟩
              have hGc : ∀ ω, Continuous (G ω) := by
                intro ω
                rw [hG]
                exact continuous_const.add (continuous_const.mul ((hbc ω).comp continuous_real_toNNReal))
              choose q hqc hql hqe using fun ω => picard (G ω) (hGc ω)
              have hadap : ∀ {m : MeasurableSpace Ω'} (t : ℝ), 0 ≤ t →
                  (∀ s, 0 ≤ s → s ≤ t → Measurable[m] (fun ω => G ω s)) →
                  ∀ k s, 0 ≤ s → s ≤ t → Measurable[m] (fun ω => P (G ω) k s) := by
                intro m t ht hGm k
                induction k with
                | zero => intro s h0 h1; simp only [hP0]; exact hGm s h0 h1
                | succ k ih =>
                  intro s h0 h1
                  simp only [hPs]
                  refine @hadd Ω' m _ _ (hGm s h0 h1) ?_
                  exact @hmeas Ω' m (fun ω r => F (P (G ω) k r)) s h0
                    (fun ω => hFc.comp (hPc _ (hGc ω) k))
                    (fun r h2 h3 => hFc.measurable.comp (ih r h2 (h3.trans h1)))
              refine ⟨q, ?_, ?_, hqc, ?_⟩
              · intro ω
                rw [hqe ω 0 le_rfl, hG]
                simp [hb0]
              · intro t
                refine @measurable_of_tendsto_metrizable Ω' ℝ
                  (MeasurableSpace.comap X0 inferInstance ⊔
                    MeasurableSpace.comap (fun ω (s : Set.Iic t) => b s ω) inferInstance) _ _ _ _
                  (fun k ω => P (G ω) k t) _ ?_ ?_
                · intro k
                  refine hadap (t : ℝ) t.2 ?_ k t t.2 le_rfl
                  intro s h0 h1
                  have hs : s.toNNReal ∈ Set.Iic t := by
                    rw [Set.mem_Iic, Real.toNNReal_le_iff_le_coe]; exact h1
                  rw [hG]
                  have m1 : Measurable[MeasurableSpace.comap X0 inferInstance ⊔
                    MeasurableSpace.comap (fun ω (s : Set.Iic t) => b s ω) inferInstance] X0 :=
                    Measurable.mono (comap_measurable X0) le_sup_left le_rfl
                  have m2 : Measurable[MeasurableSpace.comap X0 inferInstance ⊔
                    MeasurableSpace.comap (fun ω (s : Set.Iic t) => b s ω) inferInstance]
                      (fun ω => b s.toNNReal ω) :=
                    Measurable.mono ((measurable_pi_apply (⟨s.toNNReal, hs⟩ : Set.Iic t)).comp
                      (comap_measurable (fun ω (s : Set.Iic t) => b s ω))) le_sup_right le_rfl
                  exact @hadd Ω' (MeasurableSpace.comap X0 inferInstance ⊔
                    MeasurableSpace.comap (fun ω (s : Set.Iic t) => b s ω) inferInstance) _ _ m1
                    (m2.const_mul (Real.sqrt (2 * μ)))
                · rw [tendsto_pi_nhds]
                  intro ω
                  exact hql ω t t.2
              · intro ω t ht
                have := hqe ω t ht
                rw [this, hG]
                ring
          have P9 {Ω : Type u_1} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
              (S : Ω → ℝ → ℝ) (hS : ManyServerQED.Scheduling.IsPoissonProcess P S 1) :
              (∀ j : ℕ, Measurable (fun ω => S ω ((j : ℝ) + 1) - S ω j - 1)) ∧
              iIndepFun (fun (j : ℕ) ω => S ω ((j : ℝ) + 1) - S ω j - 1) P ∧
              (∀ j : ℕ, IdentDistrib (fun ω => S ω ((j : ℝ) + 1) - S ω j - 1)
                (fun ω => S ω (((0 : ℕ) : ℝ) + 1) - S ω ((0 : ℕ) : ℝ) - 1) P P) ∧
              MemLp (fun ω => S ω (((0 : ℕ) : ℝ) + 1) - S ω ((0 : ℕ) : ℝ) - 1) 3 P ∧
              (∫ ω, (S ω (((0 : ℕ) : ℝ) + 1) - S ω ((0 : ℕ) : ℝ) - 1) ∂P = 0) ∧
              variance (fun ω => S ω (((0 : ℕ) : ℝ) + 1) - S ω ((0 : ℕ) : ℝ) - 1) P = 1 ∧
              (∫ ω, |S ω (((0 : ℕ) : ℝ) + 1) - S ω ((0 : ℕ) : ℝ) - 1| ^ 3 ∂P ≤ 100) := by
            clear h0 hsys P1 P2a P2b P3 P4 P5a P5b P6a P6b P7
            as_aux_lemma =>
              classical
              -- natural-number valued increments
              have hXm : ∀ j : ℕ, Measurable (fun ω => S ω ((j : ℝ) + 1) - S ω j) :=
                fun j => (hS.meas _).sub (hS.meas _)
              have hnat : ∀ (j : ℕ) ω, ((⌊S ω ((j : ℝ) + 1) - S ω j⌋₊ : ℕ) : ℝ) = S ω ((j : ℝ) + 1) - S ω j := by
                intro j ω
                have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
                obtain ⟨a, ha⟩ := hS.nat_valued ω ((j : ℝ) + 1) (by linarith)
                obtain ⟨b, hb⟩ := hS.nat_valued ω j hj
                have hab : S ω j ≤ S ω ((j : ℝ) + 1) :=
                  hS.mono ω (Set.mem_Ici.2 hj) (Set.mem_Ici.2 (by linarith)) (by linarith)
                rw [ha, hb] at hab ⊢
                have hab' : b ≤ a := by exact_mod_cast hab
                rw [← Nat.cast_sub hab', Nat.floor_natCast]
              have hYm : ∀ j : ℕ, Measurable (fun ω => ⌊S ω ((j : ℝ) + 1) - S ω j⌋₊) :=
                fun j => Nat.measurable_floor.comp (hXm j)
              have hlaw : ∀ j : ℕ, P.map (fun ω => ⌊S ω ((j : ℝ) + 1) - S ω j⌋₊) = poissonMeasure 1 := by
                intro j
                apply Measure.ext_of_singleton
                intro k
                rw [Measure.map_apply (hYm j) (measurableSet_singleton k)]
                have h := hS.law j ((j : ℝ) + 1) (Nat.cast_nonneg j) (by linarith) k
                have h1 : ((1 : ℝ) * ((j : ℝ) + 1 - j)).toNNReal = 1 := by simp
                rw [h1] at h
                rw [← h]
                congr 1
                ext ω
                simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
                rw [← hnat j ω, Nat.cast_inj, Nat.floor_natCast]
              have hZeq : ∀ j : ℕ, (fun ω => S ω ((j : ℝ) + 1) - S ω j - 1) =
                  (fun k : ℕ => (k : ℝ) - 1) ∘ (fun ω => ⌊S ω ((j : ℝ) + 1) - S ω j⌋₊) := by
                intro j
                funext ω
                simp only [Function.comp]
                rw [hnat j ω]
              have hcm : Measurable (fun k : ℕ => (k : ℝ) - 1) := measurable_of_countable _
              -- moments of the Poisson law
              have hshift : ∀ (g : ℕ → ℝ) (c : ℝ),
                  HasSum (fun n : ℕ => Real.exp (-((1 : ℝ≥0) : ℝ)) * ((1 : ℝ≥0) : ℝ) ^ n / (n.factorial : ℝ) * g n) c →
                  HasSum (fun n : ℕ => Real.exp (-((1 : ℝ≥0) : ℝ)) * ((1 : ℝ≥0) : ℝ) ^ n / (n.factorial : ℝ) *
                    ((n : ℝ) * g (n - 1))) c := by
                intro g c h
                rw [← hasSum_nat_add_iff' 1]
                simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
                convert! h using 2 with n
                simp only [Nat.add_sub_cancel, Nat.factorial_succ, NNReal.coe_one, one_pow, Nat.cast_mul]
                have h1 : ((n.factorial : ℕ) : ℝ) ≠ 0 := by positivity
                have h2 : (((n + 1 : ℕ)) : ℝ) ≠ 0 := by positivity
                field_simp
              have h0 : HasSum (fun n : ℕ => Real.exp (-((1 : ℝ≥0) : ℝ)) * ((1 : ℝ≥0) : ℝ) ^ n / (n.factorial : ℝ) * 1) 1 := by
                simpa only [mul_one] using hasSum_one_poissonMeasure 1
              have h1 : HasSum (fun n : ℕ => Real.exp (-((1 : ℝ≥0) : ℝ)) * ((1 : ℝ≥0) : ℝ) ^ n / (n.factorial : ℝ) * (n : ℝ)) 1 := by
                simpa only [mul_one] using hshift (fun _ => 1) 1 h0
              have h2 : HasSum (fun n : ℕ => Real.exp (-((1 : ℝ≥0) : ℝ)) * ((1 : ℝ≥0) : ℝ) ^ n / (n.factorial : ℝ) * (n : ℝ) ^ 2) 2 := by
                have h := hshift (fun n => (n : ℝ) + 1) 2 (by
                  convert! h1.add h0 using 2
                  · ring
                  · norm_num)
                convert! h using 2 with n
                rcases n with _ | n
                · simp
                · simp only [Nat.add_sub_cancel]; push_cast; ring
              have h3 : HasSum (fun n : ℕ => Real.exp (-((1 : ℝ≥0) : ℝ)) * ((1 : ℝ≥0) : ℝ) ^ n / (n.factorial : ℝ) * (n : ℝ) ^ 3) 5 := by
                have h := hshift (fun n => ((n : ℝ) + 1) ^ 2) 5 (by
                  convert! (h2.add (h1.mul_left 2)).add h0 using 2
                  · ring
                  · norm_num)
                convert! h using 2 with n
                rcases n with _ | n
                · simp
                · simp only [Nat.add_sub_cancel]; push_cast; ring
              have hint3 : Integrable (fun n : ℕ => (n : ℝ) ^ 3) (poissonMeasure 1) := by
                rw [integrable_poissonMeasure_iff]
                refine h3.summable.congr fun n => ?_
                rw [Real.norm_of_nonneg (by positivity)]
              have hmem0 : MemLp (fun n : ℕ => (n : ℝ)) 3 (poissonMeasure 1) := by
                rw [← integrable_norm_rpow_iff (measurable_of_countable _).aestronglyMeasurable
                  (by norm_num) (by norm_num)]
                convert! hint3 using 2 with n
                rw [Real.norm_of_nonneg (by positivity)]
                have : (3 : ℝ≥0∞).toReal = ((3 : ℕ) : ℝ) := by norm_num
                rw [this, Real.rpow_natCast]
              have hmem : MemLp (fun n : ℕ => (n : ℝ) - 1) 3 (poissonMeasure 1) :=
                hmem0.sub (memLp_const 1)
              have hmp : MeasurePreserving (fun ω => ⌊S ω (((0 : ℕ) : ℝ) + 1) - S ω ((0 : ℕ) : ℝ)⌋₊) P
                  (poissonMeasure 1) := ⟨hYm 0, hlaw 0⟩
              have hintegral : ∀ f : ℕ → ℝ, ∫ ω, f ⌊S ω (((0 : ℕ) : ℝ) + 1) - S ω ((0 : ℕ) : ℝ)⌋₊ ∂P
                  = ∑' n : ℕ, Real.exp (-((1 : ℝ≥0) : ℝ)) * ((1 : ℝ≥0) : ℝ) ^ n / (n.factorial : ℝ) * f n := by
                intro f
                rw [← integral_map (hYm 0).aemeasurable (measurable_of_countable f).aestronglyMeasurable,
                  hlaw 0, integral_poissonMeasure]
                rfl
              have hM : ∀ j : ℕ, Measurable (fun ω => S ω ((j : ℝ) + 1) - S ω j - 1) :=
                fun j => (hXm j).sub_const 1
              have hmean : (∫ ω, (S ω (((0 : ℕ) : ℝ) + 1) - S ω ((0 : ℕ) : ℝ) - 1) ∂P = 0) := by
                have h := hintegral (fun k => (k : ℝ) - 1)
                simp only [hnat 0] at h
                rw [h]
                refine HasSum.tsum_eq ?_
                convert! h1.sub h0 using 2
                · ring
                · norm_num
              have hL : MemLp (fun ω => S ω (((0 : ℕ) : ℝ) + 1) - S ω ((0 : ℕ) : ℝ) - 1) 3 P := by
                rw [hZeq 0]
                exact hmem.comp_measurePreserving hmp
              refine ⟨hM, ?_, ?_, hL, hmean, ?_, ?_⟩
              · have hX : iIndepFun (fun (j : ℕ) ω => S ω ((j : ℝ) + 1) - S ω j) P := by
                  rw [iIndepFun_iff_finset]
                  intro s
                  obtain ⟨m, hm⟩ := s.exists_nat_subset_range
                  have hi := hS.indep_incr m (fun i => ((i : ℕ) : ℝ)) (by simp)
                    (fun a b hab => by simpa using hab)
                  have hinj : Function.Injective (fun x : s => (⟨x.1, Finset.mem_range.1 (hm x.2)⟩ : Fin m)) := by
                    intro x y hxy
                    exact Subtype.ext (by simpa using hxy)
                  have := hi.precomp hinj
                  convert! this using 3 with x ω
                  simp
                exact hX.comp (fun _ x => x - 1) (fun _ => measurable_id.sub_const 1)
              · intro j
                rw [hZeq j, hZeq 0]
                refine IdentDistrib.comp ⟨(hYm j).aemeasurable, (hYm 0).aemeasurable, ?_⟩ hcm
                rw [hlaw j, hlaw 0]
              · rw [variance_of_integral_eq_zero (hM 0).aemeasurable hmean]
                have h := hintegral (fun k => ((k : ℝ) - 1) ^ 2)
                simp only [hnat 0] at h
                rw [h]
                refine HasSum.tsum_eq ?_
                convert! (h2.sub (h1.mul_left 2)).add h0 using 2
                · ring
                · norm_num
              · have h := hintegral (fun k => |(k : ℝ) - 1| ^ 3)
                simp only [hnat 0] at h
                rw [h]
                have hs := ((h3.add (h2.mul_left 3)).add (h1.mul_left 3)).add h0
                refine (Real.tsum_le_of_sum_le (c := 5 + 3 * 2 + 3 * 1 + 1) (fun n => by positivity) ?_).trans (by norm_num)
                intro u
                refine (Finset.sum_le_sum fun n _ => ?_).trans
                  (sum_le_hasSum u (fun n _ => by positivity) hs)
                have hk : |(n : ℝ) - 1| ^ 3 ≤ ((n : ℝ) + 1) ^ 3 := by
                  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 3
                  rw [abs_le]
                  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                  constructor <;> linarith
                refine (mul_le_mul_of_nonneg_left hk (by positivity)).trans (le_of_eq ?_)
                ring
          have P10 {Ω : Type u_1} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (c2 : ℝ)
              (lam : ℕ → ℝ) (hlam : ∀ n : ℕ, 1 ≤ n → 0 < lam n) (u : ℕ → ℕ → Ω → ℝ)
              (hum : ∀ n, 1 ≤ n → ∀ j, 1 ≤ j → Measurable (u n j))
              (hu0 : ∀ n, 1 ≤ n → ∀ j ω, 1 ≤ j → 0 ≤ u n j ω)
              (huid : ∀ n, 1 ≤ n → ∀ j, 1 ≤ j → IdentDistrib (u n j) (u n 1) P P)
              (hui : ∀ n, 1 ≤ n → iIndepFun (fun j : ℕ => u n (j + 1)) P)
              (hL3 : ∀ n : ℕ, 1 ≤ n → MemLp (u n 1) 3 P)
              (hmean : ∀ n : ℕ, 1 ≤ n → ∫ ω, u n 1 ω ∂P = 1 / lam n)
              (hvar : Tendsto (fun n : ℕ => lam n ^ 2 * variance (u n 1) P) atTop (𝓝 c2))
              (hthird : ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → lam n ^ 3 * ∫ ω, u n 1 ω ^ 3 ∂P ≤ K) :
              (∀ n j, 1 ≤ n → Measurable (fun ω => 1 - lam n * u n (j + 1) ω)) ∧
              (∀ n, 1 ≤ n → iIndepFun (fun (j : ℕ) ω => 1 - lam n * u n (j + 1) ω) P) ∧
              (∀ n j, 1 ≤ n → IdentDistrib (fun ω => 1 - lam n * u n (j + 1) ω)
                (fun ω => 1 - lam n * u n (0 + 1) ω) P P) ∧
              (∀ n, 1 ≤ n → MemLp (fun ω => 1 - lam n * u n (0 + 1) ω) 3 P) ∧
              (∀ n, 1 ≤ n → ∫ ω, (1 - lam n * u n (0 + 1) ω) ∂P = 0) ∧
              Tendsto (fun n => variance (fun ω => 1 - lam n * u n (0 + 1) ω) P) atTop (𝓝 c2) ∧
              (∃ K : ℝ, ∀ n, 1 ≤ n → ∫ ω, |1 - lam n * u n (0 + 1) ω| ^ 3 ∂P ≤ K) := by
            clear h0 hsys P1 P2a P2b P3 P4 P5a P5b P6a P6b P7 P9
            as_aux_lemma =>
              have hg : ∀ n : ℕ, Measurable (fun x : ℝ => 1 - lam n * x) := fun n => by fun_prop
              have hint : ∀ n : ℕ, 1 ≤ n → Integrable (u n 1) P := fun n hn =>
                (hL3 n hn).integrable (by norm_num)
              have hint3 : ∀ n : ℕ, 1 ≤ n → Integrable (fun ω => u n 1 ω ^ 3) P := fun n hn => by
                have h := (hL3 n hn).integrable_norm_pow (p := 3) (by norm_num)
                refine h.congr (Eventually.of_forall fun ω => ?_)
                show ‖u n 1 ω‖ ^ 3 = u n 1 ω ^ 3
                rw [Real.norm_of_nonneg (hu0 n hn 1 ω le_rfl)]
              have hmem : ∀ n : ℕ, 1 ≤ n → MemLp (fun ω => 1 - lam n * u n 1 ω) 3 P := fun n hn =>
                (memLp_const (1 : ℝ)).sub ((hL3 n hn).const_mul (lam n))
              refine ⟨fun n j hn => (hg n).comp (hum n hn (j+1) (by omega)), fun n hn => ?_,
                fun n j hn => ?_, fun n hn => hmem n hn, fun n hn => ?_, ?_, ?_⟩
              · exact (hui n hn).comp (fun _ => fun x : ℝ => 1 - lam n * x) (fun _ => hg n)
              · exact (huid n hn (j+1) (by omega)).comp (hg n)
              · simp only [zero_add]
                rw [integral_sub (integrable_const _) ((hint n hn).const_mul _), integral_const_mul, hmean n hn]
                have := (hlam n hn).ne'
                simp [this]
              · refine hvar.congr' ?_
                filter_upwards [eventually_ge_atTop 1] with n hn
                simp only [zero_add]
                rw [variance_const_sub (((hum n hn 1 le_rfl).const_mul _).aestronglyMeasurable),
                  variance_const_mul]
              · obtain ⟨K, hK⟩ := hthird
                refine ⟨1 + K, fun n hn => ?_⟩
                simp only [zero_add]
                have hb : ∀ x : ℝ, 0 ≤ x → |1 - x| ^ 3 ≤ 1 + x ^ 3 := by
                  intro x hx
                  rcases le_total x 1 with h | h
                  · have h1 : |1 - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
                    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 3
                    have h3 : 0 ≤ x ^ 3 := by positivity
                    linarith
                  · have h1 : |1 - x| ≤ x := by rw [abs_le]; constructor <;> linarith
                    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 3
                    linarith
                calc ∫ ω, |1 - lam n * u n 1 ω| ^ 3 ∂P
                    ≤ ∫ ω, (1 + lam n ^ 3 * u n 1 ω ^ 3) ∂P := by
                      refine integral_mono ((hmem n hn).integrable_norm_pow (p := 3) (by norm_num))
                        ((integrable_const _).add ((hint3 n hn).const_mul _)) fun ω => ?_
                      have := hb (lam n * u n 1 ω) (mul_nonneg (hlam n hn).le (hu0 n hn 1 ω le_rfl))
                      rwa [mul_pow] at this
                  _ = 1 + lam n ^ 3 * ∫ ω, u n 1 ω ^ 3 ∂P := by
                      rw [integral_add (integrable_const _) ((hint3 n hn).const_mul _), integral_const_mul]
                      simp
                  _ ≤ 1 + K := by linarith [hK n hn]
          have P11 {Ω : Type u_1} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
              (ξ : ℕ → ℕ → Ω → ℝ) (σ2 : ℝ)
              (hm : ∀ n j, 1 ≤ n → Measurable (ξ n j)) (hi : ∀ n, 1 ≤ n → iIndepFun (ξ n) P)
              (hid : ∀ n j, 1 ≤ n → IdentDistrib (ξ n j) (ξ n 0) P P)
              (hL3 : ∀ n, 1 ≤ n → MemLp (ξ n 0) 3 P) (hmean : ∀ n, 1 ≤ n → ∫ ω, ξ n 0 ω ∂P = 0)
              (hvar : Tendsto (fun n => variance (ξ n 0) P) atTop (𝓝 σ2))
              (a : ℕ → Ω → ℕ) (ha : ∀ n, 1 ≤ n → ∀ᵐ ω ∂P, ∀ j < a n ω, ξ n j ω = 1)
              (q q' : ℕ → Ω → ℝ) (hq : ∀ n, 1 ≤ n → Measurable (q n)) (hq' : ∀ n, 1 ≤ n → Measurable (q' n))
              (hqq : ∀ n, 1 ≤ n → ∀ᵐ ω ∂P, q n ω = q' n ω + (a n ω : ℝ) / Real.sqrt n)
              {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (X0 : Ω' → ℝ)
              (hX0 : Measurable X0)
              (hq0 : ∀ g : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ => ∫ ω, g (q n ω) ∂P) atTop (𝓝 (∫ ω, g (X0 ω) ∂P'))) :
              ∀ g : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ => ∫ ω, g (q' n ω) ∂P) atTop (𝓝 (∫ ω, g (X0 ω) ∂P')) := by
            clear h0 hsys P1 P2a P2b P3 P4 P5a P5b P6a P6b P7 P9 P10
            as_aux_lemma =>
              obtain ⟨C0, hC0⟩ := hvar.bddAbove_range
              obtain ⟨C, hC, hCpos⟩ : ∃ C : ℝ, (∀ n, variance (ξ n 0) P ≤ C) ∧ 0 ≤ C :=
                ⟨max C0 0, fun n => le_trans (hC0 ⟨n, rfl⟩) (le_max_left _ _), le_max_right _ _⟩
              have key : ∀ n, 1 ≤ n → ∀ k : ℕ, 1 ≤ k →
                  P {ω | k ≤ a n ω} ≤ ENNReal.ofReal (C / k) := by
                intro n hn k hk
                have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
                have hL2 : ∀ j, MemLp (ξ n j) 2 P := fun j =>
                  (hid n j hn).memLp_iff.2 ((hL3 n hn).mono_exponent (by norm_num))
                have hS : MemLp (∑ j ∈ Finset.range k, ξ n j) 2 P := memLp_finsetSum' _ fun j _ => hL2 j
                have hmean0 : ∫ ω, (∑ j ∈ Finset.range k, ξ n j) ω ∂P = 0 := by
                  simp only [Finset.sum_apply]
                  rw [integral_finsetSum _ fun j _ => (hL2 j).integrable (by norm_num)]
                  exact Finset.sum_eq_zero fun j _ => by rw [(hid n j hn).integral_eq, hmean n hn]
                have hV : variance (∑ j ∈ Finset.range k, ξ n j) P ≤ k * C := by
                  rw [IndepFun.variance_sum (fun j _ => hL2 j)
                    (fun i _ j _ hij => (hi n hn).indepFun hij)]
                  calc _ ≤ ∑ j ∈ Finset.range k, C :=
                        Finset.sum_le_sum fun j _ => by rw [(hid n j hn).variance_eq]; exact hC n
                    _ = k * C := by simp
                have hcheb := meas_ge_le_variance_div_sq hS hk0
                rw [hmean0] at hcheb
                refine le_trans (measure_mono_ae ?_) (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
                · filter_upwards [ha n hn] with ω hω hk'
                  have hk'' : k ≤ a n ω := hk'
                  have : (∑ j ∈ Finset.range k, ξ n j) ω = k := by
                    rw [Finset.sum_apply, Finset.sum_congr rfl (fun j hj =>
                      hω j (lt_of_lt_of_le (Finset.mem_range.1 hj) hk''))]
                    simp
                  change (k : ℝ) ≤ |(∑ j ∈ Finset.range k, ξ n j) ω - 0|
                  rw [this, sub_zero, abs_of_pos hk0]
                · rw [div_le_div_iff₀ (by positivity) hk0]
                  nlinarith [mul_le_mul_of_nonneg_right hV hk0.le]
              have hmeas : TendstoInMeasure P
                  ((fun n => q' (n + 1)) - fun n => q (n + 1)) atTop 0 := by
                rw [tendstoInMeasure_iff_norm]
                intro ε hε
                have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C / (ε * Real.sqrt ((n + 1 : ℕ) : ℝ))))
                    atTop (𝓝 0) := by
                  rw [← ENNReal.ofReal_zero]
                  refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
                  refine Tendsto.div_atTop tendsto_const_nhds ?_
                  refine Tendsto.const_mul_atTop hε ?_
                  exact Real.tendsto_sqrt_atTop.comp
                    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
                refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
                  (fun _ => zero_le) (fun n => ?_)
                have hs : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
                have hp : 0 < ε * Real.sqrt ((n + 1 : ℕ) : ℝ) := mul_pos hε hs
                have hk1 : 1 ≤ ⌈ε * Real.sqrt ((n + 1 : ℕ) : ℝ)⌉₊ := Nat.one_le_iff_ne_zero.2
                  (Nat.ceil_pos.2 hp).ne'
                refine le_trans (measure_mono_ae ?_) ((key (n + 1) (by omega) _ hk1).trans
                  (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hCpos hp (Nat.le_ceil _))))
                filter_upwards [hqq (n + 1) (by omega)] with ω hω h
                have h' : ε ≤ ‖q' (n + 1) ω - q (n + 1) ω - 0‖ := h
                change ⌈ε * Real.sqrt ((n + 1 : ℕ) : ℝ)⌉₊ ≤ a (n + 1) ω
                rw [Nat.ceil_le, ← le_div_iff₀ hs]
                have e : q' (n + 1) ω - q (n + 1) ω - 0
                    = -((a (n + 1) ω : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) := by rw [hω]; ring
                rw [e, norm_neg, Real.norm_of_nonneg (by positivity)] at h'
                exact h'
              have hD : TendstoInDistribution (fun n => q (n + 1)) atTop X0 (fun _ => P) P' := by
                refine ⟨fun n => (hq (n + 1) (by omega)).aemeasurable, hX0.aemeasurable, ?_⟩
                refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g => ?_
                have h1 := (tendsto_add_atTop_iff_nat 1).2 (hq0 g)
                change Tendsto (fun n : ℕ => ∫ x, g x ∂(P.map (q (n + 1)))) atTop
                  (𝓝 (∫ x, g x ∂(P'.map X0)))
                rw [integral_map hX0.aemeasurable g.continuous.aestronglyMeasurable]
                refine h1.congr fun n => ?_
                rw [integral_map (hq (n + 1) (by omega)).aemeasurable g.continuous.aestronglyMeasurable]
              have hD' := tendstoInDistribution_of_tendstoInMeasure_sub (fun n => q' (n + 1)) X0 hD hmeas
                (fun n => (hq' (n + 1) (by omega)).aemeasurable)
              intro g
              refine (tendsto_add_atTop_iff_nat 1).1 ?_
              have h3 : Tendsto (fun n : ℕ => ∫ x, g x ∂(P.map (q' (n + 1)))) atTop
                  (𝓝 (∫ x, g x ∂(P'.map X0))) :=
                ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hD'.tendsto g
              rw [integral_map hX0.aemeasurable g.continuous.aestronglyMeasurable] at h3
              refine h3.congr fun n => ?_
              rw [integral_map (hq' (n + 1) (by omega)).aemeasurable g.continuous.aestronglyMeasurable]
          have hP : IsProbabilityMeasure P := (hsys 1 le_rfl).isProb
          have hc2 : 0 ≤ c2 :=
            ge_of_tendsto' hvar (fun n => mul_nonneg (sq_nonneg _) (variance_nonneg _ _))
          have hs : 0 < diffScale c2 := Real.sqrt_pos.2 (by linarith)
          -- driver arrays
          obtain ⟨ξ, hξ⟩ : ∃ ξ : ℕ → ℕ → Ω → ℝ, ∀ n j ω, ξ n j ω = 1 - lam n * u n (j + 1) ω :=
            ⟨_, fun _ _ _ => rfl⟩
          obtain ⟨η, hη⟩ : ∃ η : ℕ → ℕ → Ω → ℝ, ∀ n j ω, η n j ω = S n ω ((j : ℝ) + 1) - S n ω j - 1 :=
            ⟨_, fun _ _ _ => rfl⟩
          obtain ⟨q, hq⟩ : ∃ q : ℕ → Ω → ℝ, ∀ n ω, q n ω = scaled n (Q n) ω 0 0 := ⟨_, fun _ _ => rfl⟩
          have hξf : ∀ n j, ξ n j = fun ω => 1 - lam n * u n (j + 1) ω := fun n j => funext (hξ n j)
          have hξff : ∀ n, ξ n = fun (j : ℕ) ω => 1 - lam n * u n (j + 1) ω := fun n => funext (hξf n)
          have hηf : ∀ n j, η n j = fun ω => S n ω ((j : ℝ) + 1) - S n ω j - 1 := fun n j => funext (hη n j)
          have hηff : ∀ n, η n = fun (j : ℕ) ω => S n ω ((j : ℝ) + 1) - S n ω j - 1 := fun n => funext (hηf n)
          obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := P10 P c2 lam (fun n hn => (hlam n hn).1) u
            (fun n hn => (hsys n hn).u_meas) (fun n hn => (hsys n hn).u_nonneg)
            (fun n hn => (hsys n hn).u_ident) (fun n hn => (hsys n hn).u_indep) hL3 hmean hvar hthird
          simp only [← hξf] at x1 x3 x4 x6
          simp only [← hξff] at x2
          simp only [← hξ] at x5 x7
          have y := fun n hn => P9 P (S n) (hsys n hn).poisson_S
          simp only [← hηf] at y
          have hcltξ := P3 P ξ c2 x1 x2 x3 x4 x5 x6 x7
          have y1 : ∀ n j, 1 ≤ n → Measurable (η n j) := fun n j hn => (y n hn).1 j
          have y2 : ∀ n, 1 ≤ n → iIndepFun (η n) P := fun n hn => by
            rw [hηff]; exact (P9 P (S n) (hsys n hn).poisson_S).2.1
          have y3 : ∀ n j, 1 ≤ n → IdentDistrib (η n j) (η n 0) P P := fun n j hn => (y n hn).2.2.1 j
          have y4 : ∀ n, 1 ≤ n → MemLp (η n 0) 3 P := fun n hn => (y n hn).2.2.2.1
          have y5 : ∀ n, 1 ≤ n → ∫ ω, η n 0 ω ∂P = 0 := fun n hn => by
            simp only [hη]; exact (P9 P (S n) (hsys n hn).poisson_S).2.2.2.2.1
          have y6 : Tendsto (fun n => variance (η n 0) P) atTop (𝓝 1) := by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_ge_atTop 1] with n hn
            exact (y n hn).2.2.2.2.2.1.symm
          have y7 : ∃ K : ℝ, ∀ n, 1 ≤ n → ∫ ω, |η n 0 ω| ^ 3 ∂P ≤ K := ⟨100, fun n hn => by
            simp only [hη]; exact (P9 P (S n) (hsys n hn).poisson_S).2.2.2.2.2.2⟩
          have hcltη := P3 P η 1 y1 y2 y3 y4 y5 y6 y7
          have hoscξ := P4 P ξ c2 x1 x2 x3 x4 x5 x6 x7 hcltξ
          have hoscη := P4 P η 1 y1 y2 y3 y4 y5 y6 y7 hcltη
          have hqm : ∀ n, 1 ≤ n → Measurable (q n) := fun n hn => by
            have h1 := (hsys n hn).meas 0
            have : q n = fun ω => ((Q n ω 0 : ℝ) - n) / Real.sqrt n := by
              funext ω; rw [hq]; rfl
            rw [this]
            exact ((measurable_from_top.comp h1).sub_const _).div_const _
          -- limit space
          obtain ⟨Ω', mΩ', P', B1, B2, b, X0, hP', hB1, hB2, hb, hB10, hB20, hb0, hX0, hX0ν, hXb, hbB,
            hJ1, hJ2⟩ := P2b P2a μ c2 hμ hc2 (ν : Measure ℝ)
          have hqs : ∀ g : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ => ∫ ω, g (q n ω) ∂P) atTop
              (𝓝 (∫ ω, g (X0 ω) ∂P')) := by
            intro g
            have h1 : ∫ ω, g (X0 ω) ∂P' = ∫ x, g x ∂(ν : Measure ℝ) := by
              rw [← hX0ν, integral_map hX0.aemeasurable g.continuous.aestronglyMeasurable]
            rw [h1]; simp only [hq]; exact h0 g
          have hgood : ∀ n, 1 ≤ n → ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
              renewalCount (partialSum (fun j => u n j ω)) t ≠ ⊤ ∧
              (Q n ω t : ℝ) = (q0 n ω : ℝ) + 1 +
                ((renewalCount (partialSum (fun j => u n j ω)) t).toNat : ℝ)
                - S n ω (μ * ∫ s in (0 : ℝ)..t, min ((Q n ω s : ℝ)) (n : ℝ)) := fun n hn => (hsys n hn).eqn
          obtain ⟨a, ha⟩ : ∃ a : ℕ → Ω → ℕ, ∀ n ω, a n ω =
              (renewalCount (partialSum (fun j => u n j ω)) 0).toNat := ⟨_, fun _ _ => rfl⟩
          obtain ⟨q', hq'⟩ : ∃ q' : ℕ → Ω → ℝ, ∀ n ω, q' n ω = ((q0 n ω : ℝ) + 1 - n) / Real.sqrt n :=
            ⟨_, fun _ _ => rfl⟩
          have hq'm : ∀ n, 1 ≤ n → Measurable (q' n) := fun n hn => by
            have h1 := (hsys n hn).initial_meas
            have : q' n = fun ω => ((q0 n ω : ℝ) + 1 - n) / Real.sqrt n := funext (hq' n)
            rw [this]
            exact (((measurable_from_top.comp h1).add_const _).sub_const _).div_const _
          have hξ1 : ∀ n, 1 ≤ n → ∀ᵐ ω ∂P, ∀ j < a n ω, ξ n j ω = 1 := by
            intro n hn
            filter_upwards [hgood n hn] with ω hω j hj
            have hfin := (hω 0 le_rfl).1
            have hnn : ∀ j, 1 ≤ j → 0 ≤ u n j ω := fun j hj => (hsys n hn).u_nonneg j ω hj
            -- some k > j with T_k ≤ 0
            have : ∃ k : ℕ, j < k ∧ partialSum (fun j => u n j ω) k ≤ 0 := by
              by_contra hcon
              push Not at hcon
              have hle : renewalCount (partialSum (fun j => u n j ω)) 0 ≤ (j : ℕ∞) := by
                refine iSup_le fun k => iSup_le fun hk => ?_
                by_contra hlt
                rw [not_le] at hlt
                exact absurd hk (not_le.2 (hcon k (by exact_mod_cast hlt)))
              have h2 : a n ω ≤ j := by
                rw [ha]; exact ENat.toNat_le_of_le_natCast hle
              omega
            obtain ⟨k, hjk, hk⟩ := this
            unfold partialSum at hk
            have hz : ∑ i ∈ Finset.Icc 1 k, u n i ω = 0 :=
              le_antisymm hk (Finset.sum_nonneg fun i hi => hnn i (Finset.mem_Icc.1 hi).1)
            have := (Finset.sum_eq_zero_iff_of_nonneg
              (fun i hi => hnn i (Finset.mem_Icc.1 hi).1)).1 hz (j + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
            rw [hξ, this]; ring
          have hqq : ∀ n, 1 ≤ n → ∀ᵐ ω ∂P, q n ω = q' n ω + (a n ω : ℝ) / Real.sqrt n := by
            intro n hn
            filter_upwards [hgood n hn] with ω hω
            have h1 := (hω 0 le_rfl).2
            rw [intervalIntegral.integral_same, mul_zero, (hsys n hn).poisson_S.zero ω] at h1
            rw [hq, hq', ha]
            change ((Q n ω 0 : ℝ) - n) / Real.sqrt n = _
            rw [h1]; ring
          have hq's := P11 P ξ c2 x1 x2 x3 x4 x5 x6 a hξ1 q q' hqm hq'm hqq P' X0 hX0 hqs
          have hI1 : ∀ n, 1 ≤ n → IndepFun (fun ω j => ξ n j ω)
              (fun ω => ((fun j => η n j ω), q' n ω)) P := by
            intro n hn
            have h := (hsys n hn).indep_arrivals
            have h2 := h.comp (φ := fun (f : ℕ → ℝ) (j : ℕ) => 1 - lam n * f j)
              (ψ := fun p : (ℝ≥0 → ℝ) × ℕ => ((fun j : ℕ => p.1 ((j : ℝ≥0) + 1) - p.1 (j : ℝ≥0) - 1),
                ((p.2 : ℝ) + 1 - n) / Real.sqrt n)) (by fun_prop) (by fun_prop)
            convert h2 using 1
            · funext ω j; exact hξ n j ω
            · funext ω
              refine Prod.ext ?_ ?_
              · funext j
                simp [hη]
              · simp [hq']
          have hI2 : ∀ n, 1 ≤ n → IndepFun (fun ω j => η n j ω) (q' n) P := by
            intro n hn
            have h := (hsys n hn).indep_service
            have h2 := h.comp (φ := fun (f : ℝ≥0 → ℝ) (j : ℕ) => f ((j : ℝ≥0) + 1) - f (j : ℝ≥0) - 1)
              (ψ := fun p : ℕ => ((p : ℝ) + 1 - n) / Real.sqrt n) (by fun_prop) (by fun_prop)
            convert h2 using 1
            · funext ω j; simp [hη]
            · funext ω; simp [hq']
          have hfdd := P5a P ξ η q' c2 hc2 x1 x2 y1 y2 hq'm hI1 hI2 P' B1 B2 X0 hB1 hB2 hB10 hB20 hX0
            hJ1 hJ2 hq's hcltξ hcltη
          have hcells := P5b P ξ η q' c2 hc2 x1 y1 hq'm P' B1 B2 X0 hB1 hB2 hB10 hB20 hX0 hfdd hoscξ hoscη
          -- the spaces of prelimit paths
          obtain ⟨Good, hGood⟩ : ∃ Good : ℕ → (ℝ≥0 → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × ℝ → Prop,
              ∀ n p, Good n p ↔ (IsCadlag (fun t : ℝ => p.1 t.toNNReal) ∧
                ∃ (Qp : ℝ → ℕ) (s : ℝ → ℝ) (v : ℕ → ℝ) (r0 : ℝ), 1 ≤ n →
                  ((∀ j, 1 ≤ j → 0 ≤ v j) ∧ (∀ t : ℝ, 0 ≤ t → renewalCount (partialSum v) t ≠ ⊤) ∧
                  (∀ j, p.2.1 j = 1 - lam n * v (j + 1)) ∧ s 0 = 0 ∧ MonotoneOn s (Set.Ici 0) ∧
                  (∀ j : ℕ, p.2.2.1 j = s ((j : ℝ) + 1) - s j - 1) ∧
                  IsCadlag (fun t => (Qp t : ℝ)) ∧
                  (∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun r => min ((Qp r : ℝ)) (n : ℝ)) volume 0 t) ∧
                  (∀ t : ℝ, 0 ≤ t → (Qp t : ℝ) = r0 + 1 + ((renewalCount (partialSum v) t).toNat : ℝ)
                    - s (μ * ∫ r in (0 : ℝ)..t, min ((Qp r : ℝ)) (n : ℝ))) ∧
                  p.2.2.2 = (r0 + 1 - n) / Real.sqrt n ∧
                  (∀ t : ℝ, 0 ≤ t → p.1 t.toNNReal = ((Qp t : ℝ) - n) / Real.sqrt n))) :=
            ⟨_, fun _ _ => Iff.rfl⟩
          obtain ⟨raw, hraw⟩ : ∃ raw : ℕ → Ω → (ℝ≥0 → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × ℝ, ∀ n ω, raw n ω =
              ((fun t : ℝ≥0 => ((Q n ω t : ℝ) - n) / Real.sqrt n), (fun j => ξ n j ω), (fun j => η n j ω),
                q' n ω) := ⟨_, fun _ _ => rfl⟩
          have hrawm : ∀ n, 1 ≤ n → Measurable (raw n) := by
            intro n hn
            have : raw n = fun ω => ((fun t : ℝ≥0 => ((Q n ω t : ℝ) - n) / Real.sqrt n),
              (fun j => ξ n j ω), (fun j => η n j ω), q' n ω) := funext (hraw n)
            rw [this]
            refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ (hq'm n hn)))
            · refine measurable_pi_lambda _ fun t => ?_
              exact ((measurable_from_top.comp ((hsys n hn).meas t)).sub_const _).div_const _
            · exact measurable_pi_lambda _ fun j => x1 n j hn
            · exact measurable_pi_lambda _ fun j => y1 n j hn
          have hrawgood : ∀ n, 1 ≤ n → ∀ᵐ ω ∂P, Good n (raw n ω) := by
            intro n hn
            filter_upwards [hgood n hn] with ω hω
            rw [hGood, hraw]
            refine ⟨?_, Q n ω, S n ω, fun j => u n j ω, q0 n ω, fun _ => ⟨fun j hj =>
              (hsys n hn).u_nonneg j ω hj, fun t ht => (hω t ht).1, fun j => hξ n j ω,
              (hsys n hn).poisson_S.zero ω, (hsys n hn).poisson_S.mono ω, fun j => hη n j ω,
              (hsys n hn).cadlag ω, (hsys n hn).integrable ω, fun t ht => (hω t ht).2, hq' n ω, ?_⟩⟩
            · have hc := (hsys n hn).cadlag ω
              constructor
              · intro t ht
                have h1 := hc.1 t ht
                have h2 : ContinuousWithinAt (fun t : ℝ => ((Q n ω t : ℝ) - n) / Real.sqrt n)
                  (Set.Ici t) t := (h1.sub continuousWithinAt_const).div_const _
                refine h2.congr (fun s hs => ?_) ?_
                · simp only [Real.coe_toNNReal s (ht.trans hs)]
                · simp only [Real.coe_toNNReal t ht]
              · intro t ht
                obtain ⟨l, hl⟩ := hc.2 t ht
                refine ⟨(l - n) / Real.sqrt n, ?_⟩
                refine ((hl.sub_const _).div_const _).congr' ?_
                have : Set.Ioo 0 t ∈ 𝓝[<] t := Ioo_mem_nhdsLT ht
                filter_upwards [this] with s hs
                simp only [Real.coe_toNNReal s hs.1.le]
            · intro t ht
              simp only [Real.coe_toNNReal t ht]
          have hcad0 : ∀ c : ℝ, IsCadlag (fun _ : ℝ => c) := fun c =>
            ⟨fun t _ => continuousWithinAt_const, fun t _ => ⟨c, tendsto_const_nhds⟩⟩
          have hF : ∀ n, ∃ F : Ω → {p // Good n p}, Measurable F ∧
              (1 ≤ n → ∀ᵐ ω ∂P, (F ω).1 = raw n ω) := by
            intro n
            by_cases hn : 1 ≤ n
            · obtain ⟨N, hN1, hN2, hN3⟩ := exists_measurable_superset_of_null
                (show P {ω | ¬ Good n (raw n ω)} = 0 from hrawgood n hn)
              obtain ⟨ω0, hω0⟩ := (hrawgood n hn).exists
              classical
              have hG : ∀ ω, Good n (if ω ∈ N then raw n ω0 else raw n ω) := by
                intro ω
                split_ifs with h
                · exact hω0
                · by_contra hcon; exact h (hN1 hcon)
              refine ⟨fun ω => ⟨_, hG ω⟩, (Measurable.ite hN2 measurable_const (hrawm n hn)).subtype_mk, ?_⟩
              intro _
              have : ∀ᵐ ω ∂P, ω ∉ N := by
                rw [ae_iff]; simpa using hN3
              filter_upwards [this] with ω hω
              simp [hω]
            · have hG0 : Good n 0 := by
                rw [hGood]
                exact ⟨hcad0 _, fun _ => 0, 0, 0, 0, fun h => absurd h hn⟩
              exact ⟨fun _ => ⟨0, hG0⟩, measurable_const, fun h => absurd h hn⟩
          choose F hFm hFr using hF
          have hmp : ∀ n, IsProbabilityMeasure (P.map (F n)) := fun n =>
            Measure.isProbabilityMeasure_map (hFm n).aemeasurable
          obtain ⟨Ω'', mΩ'', P'', X, Y, hP'', hXm, hXlaw, hYlaw, hconv⟩ := P1 Ω' P'
            (fun n => {p // Good n p}) (fun n => P.map (F n))
            (fun n ε y x => 0 < ε ∧ |y.1.2.2.2 - X0 x| ≤ ε ∧ ∀ k : ℕ, (k : ℝ) ≤ n / ε →
              |(∑ j ∈ Finset.range k, y.1.2.1 j) / Real.sqrt n - Real.sqrt c2 * B1 ((k : ℝ≥0) / n) x| ≤ ε ∧
              |(∑ j ∈ Finset.range k, y.1.2.2.1 j) / Real.sqrt n - B2 ((k : ℝ≥0) / n) x| ≤ ε)
            (by
              rintro n ε ε' y x hε ⟨h1, h2, h3⟩
              refine ⟨h1.trans_le hε, h2.trans hε, fun k hk => ?_⟩
              have := h3 k (hk.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg n) h1 hε))
              exact ⟨this.1.trans hε, this.2.trans hε⟩)
            (by
              intro ε hε
              obtain ⟨M, A, hA1, hA2, hA3, hA4⟩ := hcells ε hε
              refine ⟨M, A, hA1, hA2, hA3, ?_⟩
              filter_upwards [hA4, eventually_ge_atTop 1] with n hn hn1
              obtain ⟨B, hB1', hB2', hB3, hB4⟩ := hn
              have hmB : ∀ i, MeasurableSet {d : {p // Good n p} | d.1.2 ∈ B i} := fun i =>
                (measurable_snd.comp measurable_subtype_coe) (hB1' i)
              refine ⟨fun i => {d | d.1.2 ∈ B i}, hmB, ?_, ?_, ?_⟩
              · intro i j hij
                exact (hB2' i j hij).preimage (fun d : {p // Good n p} => d.1.2)
              · intro i
                rw [Measure.map_apply (hFm n) (hmB i)]
                refine (hB3 i).trans (le_of_eq (measure_congr ?_))
                filter_upwards [hFr n hn1] with ω hω
                refine propext ?_
                change _ ↔ (F n ω).1.2 ∈ B i
                rw [hω, hraw]; rfl
              · intro i y hy x hx
                exact ⟨hε, hB4 i y.1.2 hy x hx⟩)
          -- the limit
          have hX0s : Measurable (fun ω => X0 ω / diffScale c2) := hX0.div_const _
          obtain ⟨qs, hqs0, hqsad, hqsc, hqseq⟩ := P7 μ (β / diffScale c2) hμ P' b hb hb0
            (fun ω => X0 ω / diffScale c2) hX0s
          have hqsm : ∀ t : ℝ≥0, Measurable (fun ω => qs ω t) := by
            intro t
            refine (hqsad t).mono ?_ le_rfl
            refine sup_le hX0s.comap_le ?_
            exact (measurable_pi_lambda _ fun s : Set.Iic t => hb.2.1 s).comap_le
          have hsq : diffScale c2 * Real.sqrt (2 * μ) = Real.sqrt (μ * (1 + c2)) := by
            unfold diffScale
            rw [← Real.sqrt_mul (by linarith)]
            congr 1; ring
          refine ⟨Ω', mΩ', P', b, fun ω t => diffScale c2 * qs ω t, ?_, ?_⟩
          · have he : (fun ω t => diffScale c2 * qs ω t / diffScale c2) = qs := by
              funext ω t; field_simp
            unfold IsGIDiffusionSolution
            rw [he]
            have h00 : (fun ω => qs ω 0) = fun ω => X0 ω / diffScale c2 := funext hqs0
            refine ⟨hP', hb, ?_, ?_, ?_, ?_, hqsc, ?_⟩
            · rw [h00]; exact hX0s
            · rw [h00, ← hX0ν, Measure.map_map (by fun_prop) hX0]; rfl
            · rw [h00]
              exact hXb.comp (φ := fun x => x / diffScale c2) (ψ := id) (by fun_prop) measurable_id
            · rw [h00]; exact hqsad
            · refine ae_of_all _ fun ω t ht => ?_
              rw [hqs0]; exact hqseq ω t ht
          · refine ⟨Ω'', mΩ'', P'', fun n ω t _ => (Y n ω).1.1 t.toNNReal,
              fun ω t _ => diffScale c2 * qs (X ω) t, hP'', ?_, ?_, ?_, ?_⟩
            · filter_upwards [eventually_ge_atTop 1] with n hn
              have hg : Measurable (fun d : {p // Good n p} => (fun (t : ℝ≥0) (_ : Fin 1) =>
                  d.1.1 (t : ℝ).toNNReal)) := by
                refine measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun _ => ?_
                exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_subtype_coe)
              have hZ : Measurable (fun ω (t : ℝ≥0) => scaled n (Q n) ω t) := by
                refine measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun _ => ?_
                exact ((measurable_from_top.comp ((hsys n hn).meas t)).sub_const _).div_const _
              refine ⟨(hg.comp (hYlaw n).1).aemeasurable, hZ.aemeasurable, ?_⟩
              have e1 : P''.map ((fun d : {p // Good n p} => (fun (t : ℝ≥0) (_ : Fin 1) =>
                  d.1.1 (t : ℝ).toNNReal)) ∘ Y n) = P.map ((fun d : {p // Good n p} =>
                  (fun (t : ℝ≥0) (_ : Fin 1) => d.1.1 (t : ℝ).toNNReal)) ∘ F n) := by
                rw [← Measure.map_map hg (hYlaw n).1, (hYlaw n).2, Measure.map_map hg (hFm n)]
              refine Eq.trans e1 (Measure.map_congr ?_)
              filter_upwards [hFr n hn] with ω hω
              funext t i
              simp only [Function.comp, hω, hraw, Real.toNNReal_coe]
              rfl
            · have hg : Measurable (fun ω => (fun (t : ℝ≥0) (_ : Fin 1) => diffScale c2 * qs ω t)) := by
                refine measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun _ => ?_
                exact (hqsm t).const_mul _
              refine ⟨(hg.comp hXm).aemeasurable, hg.aemeasurable, ?_⟩
              have e1 : P''.map ((fun ω => (fun (t : ℝ≥0) (_ : Fin 1) => diffScale c2 * qs ω t)) ∘ X) =
                  P'.map (fun ω => (fun (t : ℝ≥0) (_ : Fin 1) => diffScale c2 * qs ω t)) := by
                rw [← Measure.map_map hg hXm, hXlaw]
              exact e1
            · intro n ω i
              exact ((hGood n _).1 (Y n ω).2).1
            · filter_upwards [hconv] with ω hω T hT
              have hY := fun n => ((hGood n _).1 (Y n ω).2).2
              choose Qp s v r0 hp using hY
              have hwc : Continuous (fun t : ℝ≥0 => Real.sqrt c2 * B1 t (X ω)) :=
                continuous_const.mul (hB1.2.2 (X ω))
              have hA := P6a μ β hμ lam hlam hβlim v (fun n j hn => (hp n hn).1 j)
                (fun n hn => (hp n hn).2.1) (fun t => Real.sqrt c2 * B1 t (X ω)) hwc (by simp [hB10])
                (by
                  intro ε hε
                  filter_upwards [hω ε hε, eventually_ge_atTop 1] with n hn hn1 k hk
                  have := (hn.2.2 k hk).1
                  rw [Finset.sum_congr rfl (fun j _ => ((hp n hn1).2.2.1 j).symm)]
                  exact this)
              have hr0 : Tendsto (fun n : ℕ => (r0 n + 1 - n) / Real.sqrt n) atTop (𝓝 (X0 (X ω))) := by
                rw [Metric.tendsto_atTop']
                intro ε hε
                have h1 := (hω (ε / 2) (by positivity)).and (eventually_ge_atTop 1)
                obtain ⟨N, hN⟩ := eventually_atTop.1 h1
                refine ⟨N, fun n hn => ?_⟩
                obtain ⟨h2, h3⟩ := hN n hn.le
                have h4 := h2.2.1
                rw [(hp n h3).2.2.2.2.2.2.2.2.2.1] at h4
                rw [Real.dist_eq]; linarith
              have hB := P6b μ β hμ lam hlam hβlim
                (fun n t => ((renewalCount (partialSum (v n)) t).toNat : ℝ)) s r0 Qp
                (fun n hn => (hp n hn).2.2.2.1) (fun n hn => (hp n hn).2.2.2.2.1)
                (fun n hn => (hp n hn).2.2.2.2.2.2.1) (fun n hn => (hp n hn).2.2.2.2.2.2.2.1)
                (fun n hn => (hp n hn).2.2.2.2.2.2.2.2.1)
                (fun t => Real.sqrt c2 * B1 t (X ω)) (fun t => B2 t (X ω)) hwc (hB2.2.2 (X ω))
                (by simp [hB10]) (hB20 _) hA
                (by
                  intro ε hε
                  filter_upwards [hω ε hε, eventually_ge_atTop 1] with n hn hn1 k hk
                  have h1 := (hn.2.2 k hk).2
                  rw [Finset.sum_congr rfl (fun j _ => ((hp n hn1).2.2.2.2.2.1 j))] at h1
                  have h2 : ∀ k : ℕ, ∑ j ∈ Finset.range k, (s n ((j : ℝ) + 1) - s n j - 1) = s n k - k := by
                    intro k
                    induction k with
                    | zero => simp [(hp n hn1).2.2.2.1]
                    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
                  rw [h2] at h1
                  exact h1)
                (X0 (X ω))
                (by
                  have h1 : Tendsto (fun n : ℕ => (r0 n + 1 - n) / Real.sqrt n +
                      ((renewalCount (partialSum (v n)) 0).toNat : ℝ) / Real.sqrt n) atTop
                      (𝓝 (X0 (X ω) + 0)) := by
                    refine hr0.add ?_
                    rw [Metric.tendsto_atTop']
                    intro ε hε
                    obtain ⟨N, hN⟩ := eventually_atTop.1 (hA 0 le_rfl (ε / 2) (by positivity))
                    refine ⟨N, fun n hn => ?_⟩
                    have := hN n hn.le 0 le_rfl le_rfl
                    simp only [mul_zero, sub_zero, Real.toNNReal_zero, hB10] at this
                    rw [Real.dist_eq, sub_zero]; linarith
                  rw [add_zero] at h1
                  refine h1.congr' ?_
                  filter_upwards [eventually_ge_atTop 1] with n hn
                  have h2 := (hp n hn).2.2.2.2.2.2.2.2.1 0 le_rfl
                  rw [intervalIntegral.integral_same, mul_zero, (hp n hn).2.2.2.1] at h2
                  rw [h2]; ring)
                (fun t => diffScale c2 * qs (X ω) t) (continuousOn_const.mul (hqsc (X ω)))
                (by
                  intro t ht
                  have h1 := hqseq (X ω) t ht
                  have h2 := hbB (X ω) t.toNNReal
                  have h3 : μ.toNNReal * t.toNNReal = (μ * t).toNNReal :=
                    (Real.toNNReal_mul hμ.le).symm
                  rw [h3] at h2
                  have h4 : diffScale c2 * (∫ r in (0 : ℝ)..t, drift μ (β / diffScale c2) 0 (qs (X ω) r)) =
                      - μ * ∫ r in (0 : ℝ)..t, (β + min (diffScale c2 * qs (X ω) r) 0) := by
                    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
                    refine intervalIntegral.integral_congr fun r _ => ?_
                    simp only [drift]
                    split_ifs with hle
                    · rw [min_eq_left (mul_nonpos_of_nonneg_of_nonpos hs.le hle)]
                      field_simp
                    · rw [min_eq_right (mul_nonneg hs.le (not_le.1 hle).le)]
                      field_simp
                      ring
                  have h5 : diffScale c2 * (X0 (X ω) / diffScale c2) = X0 (X ω) := by field_simp
                  calc diffScale c2 * qs (X ω) t = diffScale c2 * (X0 (X ω) / diffScale c2) +
                        diffScale c2 * (∫ r in (0 : ℝ)..t, drift μ (β / diffScale c2) 0 (qs (X ω) r)) +
                        (diffScale c2 * Real.sqrt (2 * μ)) * b t.toNNReal (X ω) := by rw [h1]; ring
                    _ = _ := by rw [h4, h5, hsq, h2]; ring)
              rw [ENNReal.tendsto_nhds_zero]
              intro ε hε
              obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
                rcases eq_or_ne ε ⊤ with h | h
                · exact ⟨1, one_pos, by rw [h]; exact le_top⟩
                · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h, ENNReal.ofReal_toReal_le⟩
              filter_upwards [hB T hT δ hδ0, eventually_ge_atTop 1] with n hn hn1
              refine le_trans (iSup_le fun r => iSup_le fun hr => ?_) hδ
              refine ENNReal.ofReal_le_ofReal ?_
              simp only [Finset.univ_unique, Finset.sum_singleton]
              rw [(hp n hn1).2.2.2.2.2.2.2.2.2.2 r hr.1]
              exact hn r hr.1 hr.2
