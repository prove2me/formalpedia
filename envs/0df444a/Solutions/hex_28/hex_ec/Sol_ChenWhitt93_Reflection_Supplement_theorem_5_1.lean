-- Prove2me | solution 1 for ChenWhitt93.Reflection.Supplement.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:40:18.248106+00:00
-- url     : https://prove2.me/submissions/a9888973-dfae-45e0-9aa1-1396c698b267

import Mathlib
import Definitions.hex_a8.hex_02.Def_ChenWhitt93_JumpDiffusion_M1
import Definitions.hex_85.hex_69.Def_ChenWhitt93_Reflection_Supplement_AltRenewal

open ChenWhitt93
open ChenWhitt93.Reflection
open ChenWhitt93.Reflection.Supplement

open MeasureTheory ProbabilityTheory Filter Topology
open ChenWhitt93.JumpDiffusion
set_option maxHeartbeats 0

/-- Theorem 5.1 (p. 355): in the alternating-renewal-process context, with up/down durations
independent of `n`, `n^{-1/2}[D(nt) − (1 − ν)nt] ⇒ D̂` in `D([0, ∞), ℝᴶ)` (that is, (5.3) with
`νⱼ = uⱼ/(uⱼ + dⱼ)` and `c_{νj} = 0`), where `D̂ = (σ₁W₁, …, σ_JW_J)` for independent standard
Brownian motions `Wⱼ` and `σⱼ² = λⱼ(1 − λⱼdⱼ)²σ²_{dj} + λⱼ³dⱼ²σ²_{uj}`, `λⱼ = 1/(dⱼ + uⱼ)` (the page
prints `c²_{dj}` for `σ²_{dj}` in (5.4); (5.9) of the proof has `σ²_{dj}`). The limit is continuous,
so `J₁` convergence is uniform convergence on compacts; weak convergence is in coupling form, and
the statement holds for every family of independent standard Brownian motions. -/
theorem solution {J : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (Pr : Measure Ω) [IsProbabilityMeasure Pr] (Pr' : Measure Ω') [IsProbabilityMeasure Pr']
    (I : Ω → Interruptions J) (u d varU varD : Fin J → ℝ)
    (hI : IsAltRenewal Pr I u d varU varD)
    (W : Ω' → ℝ → Fin J → ℝ) (hW : IsIndepStdBrownian Pr' W) :
    CouplingConverges UocTendsto Pr (fun n ω => centredDown (I ω) (upFraction u d) n) Pr'
      (fun ω' t j => if t < 0 then 0 else Real.sqrt (downVarConst u d varU varD j) * W ω' t j) := by
        (
        have lemA {S : Type} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
            (Pn : ℕ → Measure S) [∀ n, IsProbabilityMeasure (Pn n)] (close : ℕ → S → S → Prop)
            (H : ∀ k : ℕ, ∃ (code : S → ℕ) (G' G : Set S) (R : ℕ), Measurable code ∧ MeasurableSet G' ∧
              MeasurableSet G ∧ P G'ᶜ ≤ (2⁻¹ : ENNReal) ^ k ∧ (∀ x ∈ G', code x < R) ∧
              (∀ᶠ n in atTop, ∀ m < R, (1 - (2⁻¹ : ENNReal) ^ k) * P (G' ∩ code ⁻¹' {m}) ≤
                Pn n (G ∩ code ⁻¹' {m})) ∧
              ∀ x ∈ G', ∀ y ∈ G, code x = code y → close k x y) :
            ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (Q : Measure Ω₀) (Y : ℕ → Ω₀ → S) (Y' : Ω₀ → S),
              IsProbabilityMeasure Q ∧ (∀ n, Measurable (Y n)) ∧ Measurable Y' ∧
              (∀ n, Q.map (Y n) = Pn n) ∧ Q.map Y' = P ∧
              ∀ᵐ ω ∂Q, ∀ K : ℕ, ∀ᶠ n in atTop, ∃ k ≥ K, close k (Y' ω) (Y n ω) := by
          have step : ∀ (μ : Measure S) (_ : IsProbabilityMeasure μ) (w : ℕ → ENNReal) (B : ℕ → Set S),
              (∀ m, MeasurableSet (B m)) → Pairwise (Function.onFun Disjoint B) → ∑' i, w i = 1 →
              (∀ m, w (m + 1) ≤ μ (B m)) → ∃ ρ : ℕ → Measure S, (∀ i, IsProbabilityMeasure (ρ i)) ∧
                (∀ m, w (m + 1) ≠ 0 → ∀ᵐ s ∂(ρ (m + 1)), s ∈ B m) ∧
                ∀ A, MeasurableSet A → ∑' i, w i * ρ i A = μ A := by
            intro μ _ w B hB hd hw hle
            set lam : Measure S := Measure.sum (fun m => (w (m+1) * (μ (B m))⁻¹) • μ.restrict (B m)) with hlam
            have hlamle : lam ≤ μ := by
              refine Measure.le_iff.2 fun A hA => ?_
              rw [hlam, Measure.sum_apply _ hA]
              calc _ ≤ ∑' m, μ.restrict (B m) A := by
                    refine ENNReal.tsum_le_tsum fun m => ?_
                    rw [Measure.smul_apply, smul_eq_mul]
                    have : w (m+1) * (μ (B m))⁻¹ ≤ 1 := by
                      rw [← div_eq_mul_inv]
                      exact ENNReal.div_le_of_le_mul (by simpa using hle m)
                    exact (mul_le_mul_left this _).trans (by simp)
                _ = μ.restrict (⋃ m, B m) A := by
                    rw [Measure.restrict_iUnion hd hB, Measure.sum_apply _ hA]
                _ ≤ μ A := Measure.restrict_apply_le _ _
            have : IsFiniteMeasure lam := isFiniteMeasure_of_le μ hlamle
            have hcancel : μ - lam + lam = μ := Measure.sub_add_cancel_of_le hlamle
            have hlt : ∀ m, w (m+1) ≠ 0 → μ (B m) ≠ 0 := fun m h h' => h (by simpa [h'] using hle m)
            have hlamu : lam Set.univ = ∑' m, w (m+1) := by
              rw [hlam, Measure.sum_apply _ MeasurableSet.univ]
              refine tsum_congr fun m => ?_
              by_cases h : w (m+1) = 0
              · simp [h]
              · rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, mul_assoc,
                  ENNReal.inv_mul_cancel (hlt m h) (measure_ne_top _ _), mul_one]
            have hw' : w 0 + ∑' m, w (m+1) = 1 := by
              rw [← hw]; exact (tsum_eq_zero_add' ENNReal.summable).symm
            have hfin : ∑' m, w (m+1) ≠ ⊤ := by
              rw [← hlamu]; exact measure_ne_top _ _
            have hsubu : (μ - lam) Set.univ = w 0 := by
              have h1 : (μ - lam) Set.univ + lam Set.univ = 1 := by
                rw [← Measure.add_apply, hcancel, measure_univ]
              rw [hlamu, ← hw'] at h1
              exact (ENNReal.add_left_inj hfin).1 h1
            have hw0 : w 0 ≠ ⊤ := by
              rw [← hsubu]; exact measure_ne_top _ _
            classical
            refine ⟨fun i => match i with
              | 0 => if w 0 = 0 then μ else (w 0)⁻¹ • (μ - lam)
              | m+1 => if w (m+1) = 0 then μ else μ[|B m], ?_, ?_, ?_⟩
            · rintro (_ | m)
              · dsimp only
                split_ifs with h
                · infer_instance
                · constructor
                  rw [Measure.smul_apply, hsubu, smul_eq_mul, ENNReal.inv_mul_cancel h hw0]
              · dsimp only
                split_ifs with h
                · infer_instance
                · exact cond_isProbabilityMeasure (hlt m h)
            · intro m h
              simp only [h, if_false]
              exact ae_cond_mem (hB m)
            · intro A hA
              rw [tsum_eq_zero_add' ENNReal.summable]
              conv_rhs => rw [← hcancel, Measure.add_apply]
              congr 1
              · dsimp only
                split_ifs with h
                · have : μ - lam = 0 := by rw [← Measure.measure_univ_eq_zero, hsubu, h]
                  simp [this, h]
                · rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h hw0, one_mul]
              · rw [hlam, Measure.sum_apply _ hA]
                refine tsum_congr fun m => ?_
                dsimp only
                split_ifs with h
                · simp [h]
                · rw [cond_apply (hB m), Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA,
                    mul_assoc, Set.inter_comm]
          choose code G' G R hcode hG' hG hPG' hR hE hclose using H
          classical
          -- good index
          let E : ℕ → ℕ → Prop := fun n k => ∀ m, (1 - (2⁻¹ : ENNReal) ^ k) * P (G' k ∩ code k ⁻¹' {m}) ≤
                Pn n (G k ∩ code k ⁻¹' {m})
          have hE0 : ∀ n, E n 0 := by intro n m; simp
          have hEe : ∀ k, ∀ᶠ n in atTop, E n k := by
            intro k
            filter_upwards [hE k] with n hn m
            by_cases hm : m < R k
            · exact hn m hm
            · have : G' k ∩ code k ⁻¹' {m} = ∅ := by
                ext x
                simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
                  Set.mem_empty_iff_false, iff_false, not_and]
                intro hx h
                exact hm (h ▸ hR k x hx)
              simp [this]
          let kk : ℕ → ℕ := fun n => Nat.findGreatest (E n) n
          have hkkE : ∀ n, E n (kk n) := fun n => Nat.findGreatest_spec (Nat.zero_le n) (hE0 n)
          have hkkT : ∀ k, ∀ᶠ n in atTop, k ≤ kk n := by
            intro k
            filter_upwards [hEe k, eventually_ge_atTop k] with n hn hk
            exact Nat.le_findGreatest hk hn
          -- thresholds
          let c : ℕ → unitInterval := fun k => ⟨1 - (1/2) ^ k,
            by have : ((1:ℝ)/2) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
               linarith, by have : (0:ℝ) ≤ ((1:ℝ)/2) ^ k := by positivity
                            linarith⟩
          have hc : ∀ k, (volume : Measure unitInterval) (Set.Iic (c k)) = 1 - (2⁻¹ : ENNReal) ^ k := by
            intro k
            rw [unitInterval.volume_Iic]
            show ENNReal.ofReal (1 - (1/2) ^ k) = _
            rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num),
              one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
            simp
          let Q1 : Measure (S × unitInterval) := P.prod volume
          let idx : ℕ → S × unitInterval → ℕ := fun n p =>
            if p ∈ G' (kk n) ×ˢ Set.Iic (c (kk n)) then code (kk n) p.1 + 1 else 0
          have hidx : ∀ n, Measurable (idx n) := by
            intro n
            refine Measurable.ite ((hG' _).prod measurableSet_Iic) ?_ measurable_const
            exact (measurable_from_top (f := fun m : ℕ => m + 1)).comp ((hcode _).comp measurable_fst)
          let w : ℕ → ℕ → ENNReal := fun n i => Q1 (idx n ⁻¹' {i})
          have hwsum : ∀ n, ∑' i, w n i = 1 := by
            intro n
            have h1 : IsProbabilityMeasure (Q1.map (idx n)) :=
              Measure.isProbabilityMeasure_map (hidx n).aemeasurable
            have h2 := Measure.tsum_indicator_apply_singleton (Q1.map (idx n)) Set.univ MeasurableSet.univ
            rw [measure_univ] at h2
            rw [← h2]
            refine tsum_congr fun i => ?_
            simp only [Set.indicator_univ, w]
            rw [Measure.map_apply (hidx n) (measurableSet_singleton i)]
          let B : ℕ → ℕ → Set S := fun n m => G (kk n) ∩ code (kk n) ⁻¹' {m}
          have hBm : ∀ n m, MeasurableSet (B n m) := fun n m =>
            (hG _).inter ((hcode _) (measurableSet_singleton m))
          have hBd : ∀ n, Pairwise (Function.onFun Disjoint (B n)) := by
            intro n i j hij
            refine Set.disjoint_left.2 fun x hx hx' => hij ?_
            exact (hx.2 : code _ x = i).symm.trans hx'.2
          have hwB : ∀ n m, w n (m+1) ≤ Pn n (B n m) := by
            intro n m
            refine le_trans (le_of_eq ?_) (hkkE n m)
            have : idx n ⁻¹' {m+1} = (G' (kk n) ∩ code (kk n) ⁻¹' {m}) ×ˢ Set.Iic (c (kk n)) := by
              ext p
              simp only [idx, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_inter_iff]
              split_ifs with h
              · simp [h.1]; intro; exact h.2
              · simp only [false_iff]
                rintro ⟨⟨h1, -⟩, h2⟩
                exact h ⟨h1, h2⟩
            simp only [w, Q1]
            rw [this, Measure.prod_prod, hc, mul_comm]
          choose ρ hρp hρB hρs using fun n => step (Pn n) inferInstance (w n) (B n) (hBm n) (hBd n)
            (hwsum n) (hwB n)
          have : ∀ q : ℕ × ℕ, IsProbabilityMeasure (ρ q.1 q.2) := fun q => hρp q.1 q.2
          let Q2 : Measure (ℕ × ℕ → S) := Measure.infinitePi (fun q : ℕ × ℕ => ρ q.1 q.2)
          have hev : ∀ q : ℕ × ℕ, MeasurePreserving (fun z : ℕ × ℕ → S => z q) Q2 (ρ q.1 q.2) :=
            fun q => measurePreserving_eval_infinitePi _ q
          have hY : ∀ n, Measurable (fun ω : (S × unitInterval) × (ℕ × ℕ → S) => ω.2 (n, idx n ω.1)) := by
            intro n A hA
            have : (fun ω : (S × unitInterval) × (ℕ × ℕ → S) => ω.2 (n, idx n ω.1)) ⁻¹' A =
                ⋃ i, (idx n ⁻¹' {i}) ×ˢ ((fun z : ℕ × ℕ → S => z (n, i)) ⁻¹' A) := by
              ext ω; simp
            rw [this]
            exact MeasurableSet.iUnion fun i => ((hidx n) (measurableSet_singleton i)).prod
              (measurable_pi_apply _ hA)
          refine ⟨(S × unitInterval) × (ℕ × ℕ → S), inferInstance, Q1.prod Q2,
            fun n ω => ω.2 (n, idx n ω.1), fun ω => ω.1.1, inferInstance, hY,
            measurable_fst.comp measurable_fst, ?_, ?_, ?_⟩
          · intro n
            ext A hA
            rw [Measure.map_apply (hY n) hA, ← hρs n A hA]
            have : (fun ω : (S × unitInterval) × (ℕ × ℕ → S) => ω.2 (n, idx n ω.1)) ⁻¹' A =
                ⋃ i, (idx n ⁻¹' {i}) ×ˢ ((fun z : ℕ × ℕ → S => z (n, i)) ⁻¹' A) := by
              ext ω; simp
            rw [this, measure_iUnion]
            · refine tsum_congr fun i => ?_
              rw [Measure.prod_prod, (hev (n, i)).measure_preimage hA.nullMeasurableSet]
            · intro i j hij
              refine Set.disjoint_left.2 fun ω h h' => hij ?_
              exact (h.1 : idx n ω.1 = i).symm.trans h'.1
            · exact fun i => ((hidx n) (measurableSet_singleton i)).prod (measurable_pi_apply _ hA)
          · have h1 : (Q1.prod Q2).map (fun ω => ω.1.1) = ((Q1.prod Q2).map Prod.fst).map Prod.fst :=
              (Measure.map_map measurable_fst measurable_fst).symm
            rw [h1, measurePreserving_fst.map_eq]
            exact measurePreserving_fst.map_eq
          · have ha : ∀ᵐ x ∂P, ∀ᶠ k in atTop, x ∉ (G' k)ᶜ := by
              refine ae_eventually_notMem (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hPG'))
              rw [ENNReal.tsum_geometric]
              simp
            have hb : ∀ᵐ u ∂(volume : Measure unitInterval), u ≠ 1 := by
              rw [ae_iff]; simp
            have hab : ∀ᵐ p ∂Q1, (∀ᶠ k in atTop, p.1 ∉ (G' k)ᶜ) ∧ p.2 ≠ 1 :=
              (Measure.quasiMeasurePreserving_fst.ae ha).and (Measure.quasiMeasurePreserving_snd.ae hb)
            have hd : ∀ᵐ p ∂Q1, ∀ n, w n (idx n p) ≠ 0 := by
              refine ae_all_iff.2 fun n => ?_
              have : ∀ᵐ p ∂Q1, ∀ i, w n i = 0 → idx n p ≠ i := by
                refine ae_all_iff.2 fun i => ?_
                by_cases h : w n i = 0
                · have : ∀ᵐ p ∂Q1, idx n p ≠ i := by
                    rw [ae_iff]; simpa [w, Set.preimage] using h
                  filter_upwards [this] with p hp _ using hp
                · exact Eventually.of_forall fun p h' => absurd h' h
              filter_upwards [this] with p hp h
              exact hp _ h rfl
            have hz : ∀ᵐ z ∂Q2, ∀ n m, w n (m+1) ≠ 0 → z (n, m+1) ∈ B n m := by
              refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
              by_cases h : w n (m+1) = 0
              · exact Eventually.of_forall fun p h' => absurd h h'
              · filter_upwards [(hev (n, m+1)).quasiMeasurePreserving.ae (hρB n m h)] with z hz _ using hz
            filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := Q1) (ν := Q2)).ae (hab.and hd),
              (Measure.quasiMeasurePreserving_snd (μ := Q1) (ν := Q2)).ae hz] with ω h1 h2 K
            obtain ⟨⟨hg, hu⟩, hw⟩ := h1
            have hu1 : (ω.1.2 : ℝ) < 1 := lt_of_le_of_ne ω.1.2.2.2 fun h => hu (Subtype.ext h)
            have hcT : ∀ᶠ k in atTop, ω.1.2 ≤ c k := by
              have ht : Tendsto (fun k : ℕ => 1 - ((1:ℝ)/2) ^ k) atTop (𝓝 (1 - 0)) :=
                (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_sub 1
              rw [sub_zero] at ht
              filter_upwards [ht.eventually (lt_mem_nhds hu1)] with k hk
              exact Subtype.coe_le_coe.1 hk.le
            obtain ⟨k0, hk0⟩ := eventually_atTop.1 (hg.and hcT)
            filter_upwards [hkkT (max K k0)] with n hn
            have hgc := hk0 (kk n) ((le_max_right _ _).trans hn)
            have hxG : ω.1.1 ∈ G' (kk n) := not_not.1 hgc.1
            have hi : idx n ω.1 = code (kk n) ω.1.1 + 1 := if_pos ⟨hxG, hgc.2⟩
            refine ⟨kk n, (le_max_left _ _).trans hn, ?_⟩
            have hwn := hw n
            rw [hi] at hwn ⊢
            have hB := h2 n _ hwn
            exact hclose (kk n) _ hxG _ hB.1 hB.2.symm
        have lemB (p lam : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hlam : 0 < lam) (K η : ℝ) (hη : 0 < η) :
            ∃ η' : ℝ, 0 < η' ∧ ∀ N : ℕ, ∃ n0 : ℕ, ∀ n ≥ n0, ∀ U D : ℕ → ℝ, (∀ k, 0 ≤ U k) →
              (∀ k, 0 ≤ D k) →
              (∀ m ≥ N, |(∑ k ∈ Finset.range m, (U k + D k)) / (m : ℝ) - 1 / lam| ≤ η') →
              (∀ m ≥ N, U m + D m ≤ η' * Real.sqrt m) →
              ∀ t ∈ Set.Icc (0 : ℝ) K, ∃ m : ℕ, |(m : ℝ) - lam * n * t| ≤ η * n ∧
                |(volume.real (Set.Icc 0 (n * t) ∩ {s : ℝ | ∃ l : ℕ,
                    (∑ k ∈ Finset.range l, (U k + D k)) + U l ≤ s ∧
                      s < ∑ k ∈ Finset.range (l + 1), (U k + D k)}) - p * (n * t)) / Real.sqrt n
                  - (∑ k ∈ Finset.range m, (D k - p * (U k + D k))) / Real.sqrt n| ≤ η := by
          set_option maxHeartbeats 2000000 in
          (
          have hK' : 0 < |K| + 1 := by positivity
          obtain ⟨K', hK'def⟩ : ∃ K', K' = |K| + 1 := ⟨_, rfl⟩
          rw [← hK'def] at hK'
          have hKK' : K ≤ K' := by rw [hK'def]; linarith [le_abs_self K]
          have hsq : 0 < Real.sqrt (2 * lam * K') := Real.sqrt_pos.2 (by positivity)
          obtain ⟨e, he0, he1, he2, he3⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 / (2 * lam) ∧
              e ≤ η / (4 * lam ^ 2 * K') ∧ e ≤ η / (2 * Real.sqrt (2 * lam * K')) := by
            refine ⟨min (1 / (2 * lam)) (min (η / (4 * lam ^ 2 * K'))
              (η / (2 * Real.sqrt (2 * lam * K')))), ?_, ?_, ?_, ?_⟩
            · refine lt_min (by positivity) (lt_min (by positivity) (by positivity))
            · exact min_le_left _ _
            · exact (min_le_right _ _).trans (min_le_left _ _)
            · exact (min_le_right _ _).trans (min_le_right _ _)
          have hla : e * lam ≤ 1 / 2 := by
            rw [le_div_iff₀ (by positivity)] at he1; linarith
          have he2' : 2 * lam ^ 2 * K' * e ≤ η / 2 := by
            rw [le_div_iff₀ (by positivity)] at he2; linarith
          have he3' : e * Real.sqrt (2 * lam * K') ≤ η / 2 := by
            rw [le_div_iff₀ (by positivity)] at he3; linarith
          refine ⟨e, he0, fun N => ?_⟩
          obtain ⟨a, ha⟩ : ∃ a, a = 1 / lam := ⟨_, rfl⟩
          have ha0 : 0 < a := by rw [ha]; positivity
          have hal : a * lam = 1 := by rw [ha]; field_simp
          obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ((N + 1 : ℕ) : ℝ) * (2 * a + e) := ⟨_, rfl⟩
          have hC0 : 0 < C := by rw [hC]; positivity
          obtain ⟨E1, hE1⟩ : ∃ E1 : ℝ, E1 = (2 * lam ^ 2 * e * C + (1 + lam * e + lam * C)) / (η / 2) :=
            ⟨_, rfl⟩
          obtain ⟨E2, hE2⟩ : ∃ E2 : ℝ, E2 = (e * Real.sqrt (2 * lam * C) + C) / (η / 2) := ⟨_, rfl⟩
          refine ⟨⌈E1⌉₊ + ⌈E2 ^ 2⌉₊ + 1, fun n hn U D hU hD h1 h2 t ht => ?_⟩
          have hnc : ((⌈E1⌉₊ : ℕ) : ℝ) + ((⌈E2 ^ 2⌉₊ : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
          have hc1 := Nat.le_ceil E1
          have hc2 := Nat.le_ceil (E2 ^ 2)
          have hc3 : (0 : ℝ) ≤ ((⌈E1⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
          have hc4 : (0 : ℝ) ≤ ((⌈E2 ^ 2⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
          have hn1 : (1 : ℝ) ≤ n := by linarith
          have hnE1 : E1 ≤ n := by linarith
          have hnE2 : E2 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by linarith)
          have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
          have hB1 : 2 * lam ^ 2 * e * C + (1 + lam * e + lam * C) ≤ η / 2 * n := by
            rw [hE1, div_le_iff₀ (by positivity)] at hnE1; linarith
          have hB2 : e * Real.sqrt (2 * lam * C) + C ≤ η / 2 * Real.sqrt n := by
            rw [hE2, div_le_iff₀ (by positivity)] at hnE2; linarith
          obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, T = fun m => ∑ k ∈ Finset.range m, (U k + D k) := ⟨_, rfl⟩
          have hT' : ∀ m, ∑ k ∈ Finset.range m, (U k + D k) = T m := fun m => by rw [hT]
          simp only [hT'] at h1 ⊢
          have hTs : ∀ m, T (m + 1) = T m + (U m + D m) := fun m => by
            rw [hT]; exact Finset.sum_range_succ _ _
          have hT0 : T 0 = 0 := by rw [hT]; simp
          have hmono : Monotone T := monotone_nat_of_le_succ fun m => by
            rw [hTs]; linarith [hU m, hD m]
          have hTnn : ∀ m, 0 ≤ T m := fun m => by rw [← hT0]; exact hmono (Nat.zero_le m)
          have hbig : ∀ m, N + 1 ≤ m → |T m - m * a| ≤ e * m := by
            intro m hm
            have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
            have := h1 m (by omega)
            rw [← ha] at this
            have h3 : T m - m * a = (T m / m - a) * m := by field_simp
            rw [h3, abs_mul, abs_of_pos hm0]
            exact mul_le_mul_of_nonneg_right this hm0.le
          have hTN : T (N + 1) ≤ ((N + 1 : ℕ) : ℝ) * (a + e) := by
            have := (abs_le.1 (hbig (N + 1) le_rfl)).2
            linarith
          have hNp : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hTNC : T (N + 1) ≤ C := by
            rw [hC]; nlinarith
          have hall : ∀ m : ℕ, |T m - m * a| ≤ e * m + C := by
            intro m
            by_cases hm : N + 1 ≤ m
            · linarith [hbig m hm]
            · have hm' : m ≤ N + 1 := by omega
              have h3 : (m : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hm'
              have h4 := hmono hm'
              have h5 := hTnn m
              have h6 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
              have h7 : (m : ℝ) * a ≤ ((N + 1 : ℕ) : ℝ) * a := mul_le_mul_of_nonneg_right h3 ha0.le
              have h8 : 0 ≤ (m : ℝ) * a := by positivity
              have h9 : 0 ≤ e * (m : ℝ) := by positivity
              have h10 : 0 ≤ ((N + 1 : ℕ) : ℝ) * e := by positivity
              have h11 : C = ((N + 1 : ℕ) : ℝ) * a + ((N + 1 : ℕ) : ℝ) * a + ((N + 1 : ℕ) : ℝ) * e := by
                rw [hC]; ring
              rw [abs_le]; constructor <;> linarith
          have hinc : ∀ m : ℕ, U m + D m ≤ e * Real.sqrt m + C := by
            intro m
            by_cases hm : N + 1 ≤ m
            · linarith [h2 m (by omega)]
            · have h4 : T (m + 1) ≤ T (N + 1) := hmono (by omega)
              have h5 := hTnn m
              have h6 := hTs m
              have h7 : 0 ≤ e * Real.sqrt m := by positivity
              linarith
          -- index
          obtain ⟨x, hx⟩ : ∃ x : ℝ, x = n * t := ⟨_, rfl⟩
          have hx0 : 0 ≤ x := by rw [hx]; exact mul_nonneg (by linarith) ht.1
          have hxK : x ≤ n * K' := by
            rw [hx]; exact mul_le_mul_of_nonneg_left (ht.2.trans hKK') (by linarith)
          have hlow : ∀ m : ℕ, (m : ℝ) ≤ 2 * lam * (T m + C) := by
            intro m
            have h3 := (abs_le.1 (hall m)).1
            have h6 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
            have h4 : e * lam * m ≤ 1 / 2 * m := mul_le_mul_of_nonneg_right hla h6
            have h5 : lam * (m * a - e * m - C) ≤ lam * T m :=
              mul_le_mul_of_nonneg_left (by linarith) hlam.le
            have h7 : lam * (m * a - e * m - C) = (a * lam) * m - e * lam * m - lam * C := by ring
            rw [h7, hal] at h5
            linarith
          have hex : ∃ m, x < T (m + 1) := by
            obtain ⟨q, hq⟩ := exists_nat_gt (2 * lam * (x + C))
            refine ⟨q, ?_⟩
            have h3 := hlow q
            have h4 : 2 * lam * (x + C) < 2 * lam * (T q + C) := lt_of_lt_of_le hq h3
            have h5 := lt_of_mul_lt_mul_left h4 (by positivity)
            have h6 : T q ≤ T (q + 1) := hmono (by omega)
            linarith
          classical
          obtain ⟨m, hm1, hm2⟩ : ∃ m, T m ≤ x ∧ x < T (m + 1) := by
            refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
            rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
            · rw [h, hT0]; exact hx0
            · have h3 := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
              rw [Nat.sub_add_cancel h] at h3
              exact not_lt.1 h3
          have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
          have hmb : (m : ℝ) ≤ 2 * lam * K' * n + 2 * lam * C := by
            have h3 := hlow m
            have h4 : 2 * lam * (T m + C) ≤ 2 * lam * (n * K' + C) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            linarith
          refine ⟨m, ?_, ?_⟩
          · have h0 : lam * n * t = lam * x := by rw [hx]; ring
            rw [h0]
            have hu : lam * (m * a - e * m - C) ≤ lam * x :=
              mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (hall m)).1]) hlam.le
            have hv : lam * x ≤ lam * ((m + 1) * a + (e * (m + 1) + C)) := by
              have h3 := (abs_le.1 (hall (m + 1))).2
              push_cast at h3
              exact mul_le_mul_of_nonneg_left (by linarith) hlam.le
            have hu' : lam * (m * a - e * m - C) = (a * lam) * m - lam * e * m - lam * C := by ring
            have hv' : lam * ((m + 1) * a + (e * (m + 1) + C)) =
              (a * lam) * (m + 1) + lam * e * m + lam * e + lam * C := by ring
            rw [hu', hal] at hu
            rw [hv', hal] at hv
            have hle : 0 < lam * e := by positivity
            have h5 : lam * e * m ≤ lam * e * (2 * lam * K' * n + 2 * lam * C) :=
              mul_le_mul_of_nonneg_left hmb hle.le
            have h6 : (2 * lam ^ 2 * K' * e) * n ≤ η / 2 * n :=
              mul_le_mul_of_nonneg_right he2' (by linarith)
            have h7 : lam * e * (2 * lam * K' * n + 2 * lam * C) =
              (2 * lam ^ 2 * K' * e) * n + 2 * lam ^ 2 * e * C := by ring
            rw [abs_le]; constructor <;> linarith
          · rw [← hx]
            obtain ⟨A, hA⟩ : ∃ A : Set ℝ, A = {s : ℝ | ∃ l : ℕ, T l + U l ≤ s ∧ s < T (l + 1)} := ⟨_, rfl⟩
            rw [← hA]
            have hfin : ∀ (S : Set ℝ) (u v : ℝ), S ⊆ Set.Icc u v → volume S ≠ ⊤ := by
              intro S u v hS
              exact ((measure_mono hS).trans_lt measure_Icc_lt_top).ne
            have hIco : ∀ l, Set.Ico 0 (T l) ∩ A ⊆ Set.Icc 0 (T l) := fun l s hs =>
              ⟨hs.1.1, hs.1.2.le⟩
            have hdown : ∀ l, volume.real (Set.Ico 0 (T l) ∩ A) = ∑ k ∈ Finset.range l, D k := by
              intro l
              induction l with
              | zero => simp [hT0]
              | succ l ih =>
                have hset : Set.Ico 0 (T (l + 1)) ∩ A =
                    (Set.Ico 0 (T l) ∩ A) ∪ Set.Ico (T l + U l) (T (l + 1)) := by
                  ext s
                  constructor
                  · rintro ⟨⟨hs0, hs1⟩, hsA⟩
                    by_cases hsl : s < T l
                    · exact Or.inl ⟨⟨hs0, hsl⟩, hsA⟩
                    · right
                      rw [hA] at hsA
                      obtain ⟨q, hq1, hq2⟩ := hsA
                      have hql : q = l := by
                        rcases lt_trichotomy q l with h | h | h
                        · have : T (q + 1) ≤ T l := hmono h
                          exact absurd (lt_of_lt_of_le hq2 this) hsl
                        · exact h
                        · have : T (l + 1) ≤ T q := hmono h
                          linarith [hU q]
                      rw [hql] at hq1 hq2
                      exact ⟨hq1, hq2⟩
                  · rintro (⟨⟨hs0, hs1⟩, hsA⟩ | ⟨hs1, hs2⟩)
                    · exact ⟨⟨hs0, lt_of_lt_of_le hs1 (hmono (Nat.le_succ l))⟩, hsA⟩
                    · refine ⟨⟨?_, hs2⟩, ?_⟩
                      · linarith [hTnn l, hU l]
                      · rw [hA]; exact ⟨l, hs1, hs2⟩
                rw [hset, measureReal_union ?_ measurableSet_Ico (hfin _ _ _ (hIco l))
                  (hfin _ _ _ Set.Ico_subset_Icc_self), ih, Finset.sum_range_succ, Real.volume_real_Ico,
                  hTs, max_eq_left (by linarith [hD l])]
                · ring
                · rw [Set.disjoint_left]
                  rintro s ⟨⟨_, hs1⟩, _⟩ ⟨hs2, _⟩
                  linarith [hU l]
            have hl1 : ∑ k ∈ Finset.range m, D k ≤ volume.real (Set.Icc 0 x ∩ A) := by
              rw [← hdown m]
              refine measureReal_mono ?_ (hfin _ 0 x Set.inter_subset_left)
              rintro s ⟨⟨h3, h4⟩, h5⟩
              exact ⟨⟨h3, by linarith⟩, h5⟩
            have hl2 : volume.real (Set.Icc 0 x ∩ A) ≤ ∑ k ∈ Finset.range m, D k + (x - T m) := by
              have h3 : Set.Icc 0 x ∩ A ⊆ (Set.Ico 0 (T m) ∩ A) ∪ Set.Icc (T m) x := by
                rintro s ⟨⟨h3, h4⟩, h5⟩
                by_cases h6 : s < T m
                · exact Or.inl ⟨⟨h3, h6⟩, h5⟩
                · exact Or.inr ⟨not_lt.1 h6, h4⟩
              have h4 : volume ((Set.Ico 0 (T m) ∩ A) ∪ Set.Icc (T m) x) ≠ ⊤ :=
                ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2
                  ⟨(hfin _ _ _ (hIco m)).lt_top, measure_Icc_lt_top⟩)).ne
              have h5 := (measureReal_mono h3 h4).trans (measureReal_union_le _ _)
              rw [hdown m, Real.volume_real_Icc, max_eq_left (by linarith)] at h5
              exact h5
            have hS : ∑ k ∈ Finset.range m, (D k - p * (U k + D k)) =
                ∑ k ∈ Finset.range m, D k - p * T m := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hT']
            have hgap : x - T m ≤ η * Real.sqrt n := by
              have h3 := hinc m
              have h4 := hTs m
              have h5 : Real.sqrt m ≤ Real.sqrt (2 * lam * K') * Real.sqrt n + Real.sqrt (2 * lam * C) := by
                have h6 : Real.sqrt m ≤ Real.sqrt (2 * lam * K' * n + 2 * lam * C) := Real.sqrt_le_sqrt hmb
                have h7 : Real.sqrt (2 * lam * K' * n + 2 * lam * C) ≤
                    Real.sqrt (2 * lam * K' * n) + Real.sqrt (2 * lam * C) := by
                  have p1 : 0 ≤ 2 * lam * K' * n := by positivity
                  have p2 : 0 ≤ 2 * lam * C := by positivity
                  rw [Real.sqrt_le_left (by positivity)]
                  have q1 := Real.sq_sqrt p1
                  have q2 := Real.sq_sqrt p2
                  have q3 := mul_nonneg (Real.sqrt_nonneg (2 * lam * K' * n)) (Real.sqrt_nonneg (2 * lam * C))
                  rw [add_sq, q1, q2]; linarith
                rw [Real.sqrt_mul (by positivity)] at h7
                linarith
              have h6 := mul_le_mul_of_nonneg_left h5 he0.le
              have h7 := mul_le_mul_of_nonneg_right he3' hsn.le
              linarith
            have hq1 : 0 ≤ p * (x - T m) := mul_nonneg hp0 (by linarith)
            have hq2 : p * (x - T m) ≤ 1 * (x - T m) := mul_le_mul_of_nonneg_right hp1 (by linarith)
            rw [← sub_div, abs_div, abs_of_pos hsn, div_le_iff₀ hsn, hS, abs_le]
            constructor <;> linarith
          )
        have lemD {Ω : Type u_1} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
            (ξ : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (ξ k)) (hind : iIndepFun ξ Pr)
            (hid : ∀ k, IdentDistrib (ξ k) (ξ 0) Pr Pr)
            (hL2 : MemLp (ξ 0) 2 Pr) (h0 : ∫ ω, ξ 0 ω ∂Pr = 0) (s2 : ℝ) (hs : variance (ξ 0) Pr = s2)
            (hs2 : 0 < s2) (a b : ℕ → ℕ) (hab : ∀ n, a n ≤ b n) (c : ℝ) (hc : 0 < c)
            (hlim : Tendsto (fun n : ℕ => ((b n - a n : ℕ) : ℝ) / n) atTop (𝓝 c)) :
            TendstoInDistribution (fun (n : ℕ) ω => (∑ k ∈ Finset.Ico (a n) (b n), ξ k ω) / Real.sqrt n)
              atTop (id : ℝ → ℝ) (fun _ => Pr) (gaussianReal 0 (c * s2).toNNReal) := by
          have hvar : variance (ξ 0) Pr ≠ 0 := by rw [hs]; exact hs2.ne'
          have hmn : Tendsto (fun n => b n - a n) atTop atTop := by
            rw [← tendsto_natCast_atTop_iff (R := ℝ)]
            have h1 := hlim.pos_mul_atTop hc (tendsto_natCast_atTop_atTop (R := ℝ))
            refine h1.congr' ?_
            filter_upwards [eventually_gt_atTop 0] with n hn
            have : (n : ℝ) ≠ 0 := by positivity
            field_simp
          have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 (variance (ξ 0) Pr).toNNReal)
              (gaussianReal 0 (variance (ξ 0) Pr).toNNReal) := ⟨aemeasurable_id, Measure.map_id⟩
          have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hY hL2 hind hid
          simp only [h0, mul_zero, sub_zero] at hclt
          have hclt2 : TendstoInDistribution
              (fun (n : ℕ) ω ↦ (Real.sqrt ((b n - a n : ℕ) : ℝ))⁻¹ * (∑ k ∈ Finset.range (b n - a n), ξ k ω))
              atTop (id : ℝ → ℝ) (fun _ ↦ Pr) (gaussianReal 0 (variance (ξ 0) Pr).toNNReal) := by
            refine ⟨fun n => ?_, hclt.aemeasurable_limit, ?_⟩
            · exact .const_mul (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hm k).aemeasurable) _
            · exact hclt.tendsto.comp hmn
          have hconst : TendstoInMeasure Pr (fun (n : ℕ) (_ : Ω) => Real.sqrt (((b n - a n : ℕ) : ℝ) / n))
              atTop (fun _ => Real.sqrt c) := by
            refine tendstoInMeasure_of_tendsto_ae (fun n => aestronglyMeasurable_const) ?_
            exact ae_of_all _ fun ω => (Real.continuous_sqrt.tendsto c).comp hlim
          have hprod := hclt2.continuous_comp_prodMk_of_tendstoInMeasure_const
            (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop) hconst (fun n => aemeasurable_const)
          have hmeasI : ∀ n, Measurable (fun ω => (∑ k ∈ Finset.Ico (a n) (b n), ξ k ω) / Real.sqrt n) :=
            fun n => (Finset.measurable_fun_sum _ fun k _ => hm k).div_const _
          have hmeasR : ∀ m : ℕ, Measurable (fun ω => (∑ k ∈ Finset.range m, ξ k ω)) :=
            fun n => (Finset.measurable_fun_sum _ fun k _ => hm k)
          have hmeasI' : ∀ a b : ℕ, Measurable (fun ω => (∑ k ∈ Finset.Ico a b, ξ k ω)) :=
            fun a b => (Finset.measurable_fun_sum _ fun k _ => hm k)
          have hsame : ∀ n, Pr.map (fun ω => ∑ k ∈ Finset.Ico (a n) (b n), ξ k ω)
              = Pr.map (fun ω => ∑ k ∈ Finset.range (b n - a n), ξ k ω) := by
            intro n
            have := Measure.isProbabilityMeasure_map (μ := Pr) (hmeasI' (a n) (b n)).aemeasurable
            have := Measure.isProbabilityMeasure_map (μ := Pr) (hmeasR (b n - a n)).aemeasurable
            refine Measure.ext_of_charFun ?_
            funext t
            rw [(hind.restrict _).charFun_map_fun_finsetSum_eq_prod (fun k _ => (hm k).aemeasurable),
              (hind.restrict _).charFun_map_fun_finsetSum_eq_prod (fun k _ => (hm k).aemeasurable)]
            simp [fun i ↦ (hid i).map_eq]
          have hlaw : (gaussianReal 0 (variance (ξ 0) Pr).toNNReal).map (fun x => id x * Real.sqrt c)
              = (gaussianReal 0 (c * s2).toNNReal).map (id : ℝ → ℝ) := by
            simp only [id]
            rw [gaussianReal_map_mul_const, Measure.map_id, hs]
            congr 1
            · simp
            · ext
              simp [Real.sq_sqrt hc.le, hs2.le, (mul_pos hc hs2).le]
          refine ⟨fun n => (hmeasI n).aemeasurable, aemeasurable_id, ?_⟩
          have key := hprod.tendsto
          have hfun : ∀ n, Pr.map (fun ω => (∑ k ∈ Finset.Ico (a n) (b n), ξ k ω) / Real.sqrt n)
              = Pr.map (fun ω => (Real.sqrt ((b n - a n : ℕ) : ℝ))⁻¹ *
                  (∑ k ∈ Finset.range (b n - a n), ξ k ω) * Real.sqrt (((b n - a n : ℕ) : ℝ) / n)) := by
            intro n
            have e1 : (fun ω => (∑ k ∈ Finset.Ico (a n) (b n), ξ k ω) / Real.sqrt n)
                = (fun x : ℝ => x / Real.sqrt n) ∘ (fun ω => ∑ k ∈ Finset.Ico (a n) (b n), ξ k ω) := rfl
            have e2 : (fun ω => (Real.sqrt ((b n - a n : ℕ) : ℝ))⁻¹ *
                  (∑ k ∈ Finset.range (b n - a n), ξ k ω) * Real.sqrt (((b n - a n : ℕ) : ℝ) / n))
                = (fun x : ℝ => x / Real.sqrt n) ∘ (fun ω => ∑ k ∈ Finset.range (b n - a n), ξ k ω) := by
              funext ω
              simp only [Function.comp]
              rcases Nat.eq_zero_or_pos (b n - a n) with h | h
              · rw [h]; simp
              · have h' : (0 : ℝ) < ((b n - a n : ℕ) : ℝ) := by exact_mod_cast h
                have h'' := Real.sqrt_pos.2 h'
                rw [Real.sqrt_div h'.le]
                field_simp
            rw [e1, e2, ← Measure.map_map (by fun_prop) (hmeasI' _ _), ← Measure.map_map (by fun_prop) (hmeasR _), hsame]
          refine (tendsto_congr (fun n => ?_)).mp (key.trans (le_of_eq ?_))
          · apply Subtype.ext
            exact (hfun n).symm
          · congr 1
            apply Subtype.ext
            exact hlaw
        have lemC {Ω : Type u_1} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
            (ξ : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (ξ k)) (hind : iIndepFun ξ Pr)
            (hid : ∀ k, IdentDistrib (ξ k) (ξ 0) Pr Pr)
            (hL2 : MemLp (ξ 0) 2 Pr) (h0 : ∫ ω, ξ 0 ω ∂Pr = 0) (s2 : ℝ) (hs : variance (ξ 0) Pr = s2)
            (hs2 : 0 < s2) (lam : ℝ) (hlam : 0 < lam) (K : ℕ) (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
            ∃ L0 : ℕ, 0 < L0 ∧ ∀ L ≥ L0, ∀ᶠ n : ℕ in atTop,
              Pr {ω | ∃ l < L * K, ∃ m : ℕ, ⌊lam * n * ((l : ℝ) / L)⌋₊ ≤ m ∧
                m ≤ ⌊lam * n * (((l : ℝ) + 1) / L)⌋₊ ∧
                δ * Real.sqrt n < |∑ k ∈ Finset.range m, ξ k ω
                  - ∑ k ∈ Finset.range ⌊lam * n * ((l : ℝ) / L)⌋₊, ξ k ω|} ≤ ENNReal.ofReal ε := by
          have hT : ∀ a b : ℕ, Measurable (fun ω => ∑ k ∈ Finset.Ico a b, ξ k ω) :=
            fun a b => (Finset.measurable_fun_sum _ fun k _ => hm k)
          have hF : ∀ (Ω' : Type u_1) [MeasurableSpace Ω'] (η : ℕ → Ω' → ℝ) (a q : ℕ) (A : ℝ),
              (∀ k ∈ Finset.Ico a (a + q), Measurable (η k)) →
              MeasurableSet {ω | A < |∑ k ∈ Finset.Ico a (a + q), η k ω| ∧
                ∀ r < q, |∑ k ∈ Finset.Ico a (a + r), η k ω| ≤ A} := by
            intro Ω' _ η a q A h
            have h' : ∀ r ≤ q, Measurable (fun ω => ∑ k ∈ Finset.Ico a (a + r), η k ω) := by
              intro r hr
              refine Finset.measurable_fun_sum _ fun k hk => h k ?_
              rw [Finset.mem_Ico] at hk ⊢
              omega
            have e : {ω | A < |∑ k ∈ Finset.Ico a (a + q), η k ω| ∧
                ∀ r < q, |∑ k ∈ Finset.Ico a (a + r), η k ω| ≤ A}
                = {ω | A < |∑ k ∈ Finset.Ico a (a + q), η k ω|} ∩
                  ⋂ r : ℕ, ⋂ (_ : r < q), {ω | |∑ k ∈ Finset.Ico a (a + r), η k ω| ≤ A} := by
              ext ω; simp
            rw [e]
            refine (measurableSet_lt measurable_const ((h' q le_rfl).abs)).inter ?_
            refine MeasurableSet.iInter fun r => MeasurableSet.iInter fun hr => ?_
            exact measurableSet_le ((h' r hr.le).abs) measurable_const
          have hG : ∀ (Ω' : Type u_1) [MeasurableSpace Ω'] (η : ℕ → Ω' → ℝ) (a b : ℕ) (A : ℝ),
              (∀ k ∈ Finset.Ico a b, Measurable (η k)) →
              MeasurableSet {ω | |∑ k ∈ Finset.Ico a b, η k ω| < A} := by
            intro Ω' _ η a b A h
            exact measurableSet_lt ((Finset.measurable_fun_sum _ h).abs) measurable_const
          have hmem : ∀ k, MemLp (ξ k) 2 Pr := fun k => (hid k).memLp_iff.2 hL2
          have hmean : ∀ k, ∫ ω, ξ k ω ∂Pr = 0 := fun k => by rw [(hid k).integral_eq, h0]
          -- Chebyshev
          have hcheb : ∀ (a b : ℕ) (B : ℝ), 0 < B →
              Pr {ω | B ≤ |∑ k ∈ Finset.Ico a b, ξ k ω|} ≤ ENNReal.ofReal (((b - a : ℕ) : ℝ) * s2 / B ^ 2) := by
            intro a b B hB
            have hML : MemLp (∑ k ∈ Finset.Ico a b, ξ k) 2 Pr := memLp_finsetSum' _ fun k _ => hmem k
            have h1 := meas_ge_le_variance_div_sq hML hB
            have h2 : variance (∑ k ∈ Finset.Ico a b, ξ k) Pr = ((b - a : ℕ) : ℝ) * s2 := by
              rw [IndepFun.variance_sum (fun k _ => hmem k) (fun i _ j _ hij => hind.indepFun hij)]
              simp [fun k => (hid k).variance_eq, hs]
            have h3 : ∫ ω, (∑ k ∈ Finset.Ico a b, ξ k) ω ∂Pr = 0 := by
              simp only [Finset.sum_apply]
              rw [integral_finsetSum _ fun k _ => (hmem k).integrable (by norm_num)]
              simp [hmean]
            rw [h2, h3] at h1
            simpa using h1
          -- Ottaviani
          have hott : ∀ (a m : ℕ) (A : ℝ), 0 < A → 8 * ((m : ℝ) * s2) ≤ A ^ 2 →
              Pr {ω | ∃ q ≤ m, A < |∑ k ∈ Finset.Ico a (a + q), ξ k ω|} ≤
                2 * Pr {ω | A / 2 ≤ |∑ k ∈ Finset.Ico a (a + m), ξ k ω|} := by
            intro a m A hA hAm
            set F : ℕ → Set Ω := fun q => {ω | A < |∑ k ∈ Finset.Ico a (a + q), ξ k ω| ∧
                ∀ r < q, |∑ k ∈ Finset.Ico a (a + r), ξ k ω| ≤ A} with hFdef
            set G : ℕ → Set Ω := fun q => {ω | |∑ k ∈ Finset.Ico (a + q) (a + m), ξ k ω| < A / 2} with hGdef
            have hFm : ∀ q, MeasurableSet (F q) := fun q => hF Ω ξ a q A fun k _ => hm k
            have hGm : ∀ q, MeasurableSet (G q) := fun q => hG Ω ξ (a + q) (a + m) (A / 2) fun k _ => hm k
            have hsub : {ω | ∃ q ≤ m, A < |∑ k ∈ Finset.Ico a (a + q), ξ k ω|} ⊆
                ⋃ q ∈ Finset.range (m + 1), F q := by
              rintro ω ⟨q, hq, hω⟩
              classical
              have hex : ∃ q, A < |∑ k ∈ Finset.Ico a (a + q), ξ k ω| := ⟨q, hω⟩
              simp only [Set.mem_iUnion, Finset.mem_range]
              refine ⟨Nat.find hex, Nat.lt_succ_of_le ((Nat.find_min' hex hω).trans hq), Nat.find_spec hex,
                fun r hr => not_lt.1 (Nat.find_min hex hr)⟩
            have hdisj : Pairwise (Function.onFun Disjoint F) := by
              have : ∀ i j, i < j → Disjoint (F i) (F j) := by
                intro i j hij
                rw [Set.disjoint_left]
                rintro ω ⟨h1, _⟩ ⟨_, h2⟩
                exact absurd h1 (not_lt.2 (h2 i hij))
              intro i j hij
              rcases lt_or_gt_of_ne hij with h | h
              · exact this i j h
              · exact (this j i h).symm
            have hGhalf : ∀ q ≤ m, (1 / 2 : ENNReal) ≤ Pr (G q) := by
              intro q hq
              have hcompl : (G q)ᶜ = {ω | A / 2 ≤ |∑ k ∈ Finset.Ico (a + q) (a + m), ξ k ω|} := by
                ext ω; simp [hGdef]
              have h1 : Pr (G q)ᶜ ≤ 1 / 2 := by
                rw [hcompl]
                refine (hcheb _ _ _ (half_pos hA)).trans ?_
                have : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) := by
                  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
                rw [this]
                apply ENNReal.ofReal_le_ofReal
                rw [div_le_iff₀ (by positivity)]
                have h3 : ((a + m - (a + q) : ℕ) : ℝ) ≤ m := by exact_mod_cast (by omega)
                nlinarith
              have h2 : Pr (G q) + Pr (G q)ᶜ = 1 := prob_add_prob_compl (hGm q)
              by_contra hcon
              push Not at hcon
              have : Pr (G q) + Pr (G q)ᶜ < 1 := by
                calc Pr (G q) + Pr (G q)ᶜ < 1 / 2 + 1 / 2 :=
                      ENNReal.add_lt_add_of_lt_of_le (by finiteness) hcon h1
                  _ = 1 := ENNReal.add_halves 1
              exact absurd h2 this.ne
            have hindFG : ∀ q, Pr (F q ∩ G q) = Pr (F q) * Pr (G q) := by
              intro q
              have hI := indep_iSup_of_disjoint (m := fun k => MeasurableSpace.comap (ξ k) inferInstance)
                (fun k => (hm k).comap_le) hind
                (S := ((Finset.Ico a (a + q) : Finset ℕ) : Set ℕ))
                (T := ((Finset.Ico (a + q) (a + m) : Finset ℕ) : Set ℕ))
                (by
                  rw [Finset.disjoint_coe]
                  exact Finset.Ico_disjoint_Ico_consecutive a (a + q) (a + m))
              refine (Indep_iff _ _ Pr).1 hI (F q) (G q) ?_ ?_
              · refine @hF Ω (⨆ i ∈ ((Finset.Ico a (a + q) : Finset ℕ) : Set ℕ),
                  MeasurableSpace.comap (ξ i) inferInstance) ξ a q A fun k hk => ?_
                refine Measurable.mono (comap_measurable (ξ k)) ?_ le_rfl
                exact le_iSup₂_of_le k (Finset.mem_coe.2 hk) le_rfl
              · refine @hG Ω (⨆ i ∈ ((Finset.Ico (a + q) (a + m) : Finset ℕ) : Set ℕ),
                  MeasurableSpace.comap (ξ i) inferInstance) ξ (a + q) (a + m) (A / 2) fun k hk => ?_
                refine Measurable.mono (comap_measurable (ξ k)) ?_ le_rfl
                exact le_iSup₂_of_le k (Finset.mem_coe.2 hk) le_rfl
            have hFG : ∀ q ∈ Finset.range (m + 1), F q ∩ G q ⊆
                {ω | A / 2 ≤ |∑ k ∈ Finset.Ico a (a + m), ξ k ω|} := by
              rintro q hq ω ⟨⟨h1, _⟩, h2⟩
              rw [Finset.mem_range] at hq
              have h2' : |∑ k ∈ Finset.Ico (a + q) (a + m), ξ k ω| < A / 2 := h2
              have h3 := Finset.sum_Ico_consecutive (fun k => ξ k ω) (show a ≤ a + q by omega)
                (show a + q ≤ a + m by omega)
              show A / 2 ≤ |∑ k ∈ Finset.Ico a (a + m), ξ k ω|
              rw [← h3]
              have := abs_sub_abs_le_abs_sub (∑ k ∈ Finset.Ico a (a + q), ξ k ω)
                (-(∑ k ∈ Finset.Ico (a + q) (a + m), ξ k ω))
              rw [abs_neg, sub_neg_eq_add] at this
              linarith
            calc Pr {ω | ∃ q ≤ m, A < |∑ k ∈ Finset.Ico a (a + q), ξ k ω|}
                ≤ Pr (⋃ q ∈ Finset.range (m + 1), F q) := measure_mono hsub
              _ ≤ ∑ q ∈ Finset.range (m + 1), Pr (F q) := measure_biUnion_finset_le _ _
              _ ≤ ∑ q ∈ Finset.range (m + 1), 2 * Pr (F q ∩ G q) := by
                  refine Finset.sum_le_sum fun q hq => ?_
                  rw [hindFG q]
                  calc Pr (F q) = 2 * (Pr (F q) * (1 / 2)) := by
                        rw [mul_comm (Pr (F q)), ← mul_assoc, one_div,
                          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
                    _ ≤ _ := by
                        gcongr
                        exact hGhalf q (Nat.lt_succ_iff.1 (Finset.mem_range.1 hq))
              _ = 2 * Pr (⋃ q ∈ Finset.range (m + 1), F q ∩ G q) := by
                  rw [← Finset.mul_sum, measure_biUnion_finset]
                  · intro i _ j _ hij
                    exact (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
                  · intro q _
                    exact (hFm q).inter (hGm q)
              _ ≤ _ := by
                  gcongr
                  exact Set.iUnion₂_subset hFG
          -- Gaussian tail
          have hgauss : ∀ (v : ℝ), 0 < v → ∀ x : ℝ, 0 ≤ x →
              gaussianReal 0 v.toNNReal {y | x ≤ |y|} ≤ ENNReal.ofReal (2 * Real.exp (-x ^ 2 / (2 * v))) := by
            intro v hv x hx
            have hsg : HasSubgaussianMGF (id : ℝ → ℝ) v.toNNReal (gaussianReal 0 v.toNNReal) := by
              refine ⟨fun t => integrable_exp_mul_gaussianReal t, fun t => ?_⟩
              rw [mgf_id_gaussianReal]
              simp
            have h1 := hsg.measure_ge_le hx
            have h2 := hsg.neg.measure_ge_le hx
            rw [Real.coe_toNNReal _ hv.le] at h1 h2
            have hset : {y : ℝ | x ≤ |y|} = {y | x ≤ id y} ∪ {y | x ≤ (-id) y} := by
              ext y
              simp [le_abs]
            rw [← ofReal_measureReal (by finiteness)]
            apply ENNReal.ofReal_le_ofReal
            rw [hset]
            refine (measureReal_union_le _ _).trans ?_
            linarith
          -- choice of L0
          set κ : ℝ := δ ^ 2 / (8 * (lam * s2)) with hκ
          have hκpos : 0 < κ := by positivity
          have hlimL : Tendsto (fun L : ℕ => 6 * (K : ℝ) * ((L : ℝ) * Real.exp (-(κ * L)))) atTop (𝓝 0) := by
            have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
              ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hκpos)
            have h2 := h1.const_mul (6 * (K : ℝ) * κ⁻¹)
            rw [mul_zero] at h2
            refine h2.congr fun L => ?_
            simp only [Function.comp, pow_one]
            field_simp
          obtain ⟨L1, hL1⟩ := eventually_atTop.1 (hlimL.eventually_le_const hε)
          obtain ⟨L2, hL2'⟩ := exists_nat_gt (8 * (lam * s2) / δ ^ 2)
          refine ⟨max 1 (max L1 L2), by omega, fun L hL => ?_⟩
          have hLL1 : L1 ≤ L := by omega
          have hLL2 : L2 ≤ L := by omega
          have hLpos : 0 < L := by omega
          have hLR : (0 : ℝ) < L := by exact_mod_cast hLpos
          set a : ℕ → ℕ → ℕ := fun l n => ⌊lam * n * ((l : ℝ) / L)⌋₊ with ha
          set b : ℕ → ℕ → ℕ := fun l n => ⌊lam * n * (((l : ℝ) + 1) / L)⌋₊ with hb
          have hab : ∀ l n, a l n ≤ b l n := by
            intro l n
            apply Nat.floor_le_floor
            gcongr
            linarith
          have hfl : ∀ x : ℝ, 0 ≤ x → Tendsto (fun n : ℕ => ((⌊lam * n * x⌋₊ : ℕ) : ℝ) / n) atTop (𝓝 (lam * x)) := by
            intro x hx
            have := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (mul_nonneg hlam.le hx)).comp
              (tendsto_natCast_atTop_atTop (R := ℝ))
            refine this.congr fun n => ?_
            simp only [Function.comp]
            rw [mul_right_comm]
          have hlimab : ∀ l, Tendsto (fun n : ℕ => ((b l n - a l n : ℕ) : ℝ) / n) atTop (𝓝 (lam / L)) := by
            intro l
            have h1 := (hfl (((l : ℝ) + 1) / L) (by positivity)).sub (hfl ((l : ℝ) / L) (by positivity))
            have h2 : lam * (((l : ℝ) + 1) / L) - lam * ((l : ℝ) / L) = lam / L := by ring
            rw [h2] at h1
            refine h1.congr fun n => ?_
            rw [Nat.cast_sub (hab l n), sub_div]
          have hcL : 0 < lam / L := by positivity
          have hexpL : Real.exp (-(δ / 2) ^ 2 / (2 * (lam / L * s2))) = Real.exp (-(κ * L)) := by
            congr 1
            rw [hκ]
            field_simp
            ring
          have hblock : ∀ l, ∀ᶠ n : ℕ in atTop,
              Pr {ω | δ / 2 ≤ |(∑ k ∈ Finset.Ico (a l n) (b l n), ξ k ω) / Real.sqrt n|}
                ≤ ENNReal.ofReal (3 * Real.exp (-(κ * L))) := by
            intro l
            have hd := lemD Pr ξ hm hind hid hL2 h0 s2 hs hs2 (a l) (b l) (hab l) (lam / L) hcL (hlimab l)
            have hclosed : IsClosed {y : ℝ | δ / 2 ≤ |y|} := isClosed_le continuous_const continuous_abs
            have hls := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hd.tendsto hclosed
            have hlt : ((atTop : Filter ℕ).limsup fun n => (Pr.map (fun ω =>
                (∑ k ∈ Finset.Ico (a l n) (b l n), ξ k ω) / Real.sqrt n)) {y : ℝ | δ / 2 ≤ |y|})
                < ENNReal.ofReal (3 * Real.exp (-(κ * L))) := by
              refine lt_of_le_of_lt hls ?_
              show (Measure.map id (gaussianReal 0 (lam / L * s2).toNNReal)) _ < _
              rw [Measure.map_id]
              refine lt_of_le_of_lt (hgauss _ (by positivity) _ (by positivity)) ?_
              rw [hexpL, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
              have := Real.exp_pos (-(κ * L))
              linarith
            filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
            rw [Measure.map_apply ((hT _ _).div_const _) hclosed.measurableSet] at hn
            exact hn.le
          have hchebL : ∀ l, ∀ᶠ n : ℕ in atTop, 8 * (((b l n - a l n : ℕ) : ℝ) * s2) ≤ δ ^ 2 * n := by
            intro l
            have hlt : lam / L < δ ^ 2 / (8 * s2) := by
              rw [div_lt_div_iff₀ hLR (by positivity)]
              rw [div_lt_iff₀ (by positivity)] at hL2'
              have : (L2 : ℝ) ≤ L := by exact_mod_cast hLL2
              nlinarith [sq_nonneg δ]
            filter_upwards [(hlimab l).eventually_le_const hlt, eventually_gt_atTop 0] with n hn hn0
            have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
            rw [div_le_div_iff₀ hn0' (by positivity)] at hn
            linarith
          have hall : ∀ᶠ n : ℕ in atTop, ∀ l ∈ Finset.range (L * K),
              Pr {ω | δ / 2 ≤ |(∑ k ∈ Finset.Ico (a l n) (b l n), ξ k ω) / Real.sqrt n|}
                ≤ ENNReal.ofReal (3 * Real.exp (-(κ * L))) ∧
              8 * (((b l n - a l n : ℕ) : ℝ) * s2) ≤ δ ^ 2 * n := by
            rw [Filter.eventually_all_finset]
            exact fun l _ => (hblock l).and (hchebL l)
          filter_upwards [hall, eventually_gt_atTop 0] with n hn hn0
          have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
          have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0'
          have hsub : {ω | ∃ l < L * K, ∃ m : ℕ, ⌊lam * n * ((l : ℝ) / L)⌋₊ ≤ m ∧
                m ≤ ⌊lam * n * (((l : ℝ) + 1) / L)⌋₊ ∧
                δ * Real.sqrt n < |∑ k ∈ Finset.range m, ξ k ω
                  - ∑ k ∈ Finset.range ⌊lam * n * ((l : ℝ) / L)⌋₊, ξ k ω|} ⊆
              ⋃ l ∈ Finset.range (L * K), {ω | ∃ q ≤ b l n - a l n, δ * Real.sqrt n <
                |∑ k ∈ Finset.Ico (a l n) (a l n + q), ξ k ω|} := by
            rintro ω ⟨l, hl, m, hm1, hm2, hω⟩
            simp only [Set.mem_iUnion, Finset.mem_range]
            refine ⟨l, hl, m - a l n, ?_, ?_⟩
            · exact Nat.sub_le_sub_right hm2 _
            · rw [Nat.add_sub_cancel' hm1, Finset.sum_Ico_eq_sub _ hm1]
              exact hω
          refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
          have hterm : ∀ l ∈ Finset.range (L * K), Pr {ω | ∃ q ≤ b l n - a l n, δ * Real.sqrt n <
                |∑ k ∈ Finset.Ico (a l n) (a l n + q), ξ k ω|} ≤ ENNReal.ofReal (6 * Real.exp (-(κ * L))) := by
            intro l hl
            obtain ⟨h1, h2⟩ := hn l hl
            refine (hott (a l n) (b l n - a l n) (δ * Real.sqrt n) (by positivity) ?_).trans ?_
            · rw [mul_pow, Real.sq_sqrt hn0'.le]
              exact h2
            · rw [Nat.add_sub_cancel' (hab l n)]
              have hset : {ω | δ * Real.sqrt n / 2 ≤ |∑ k ∈ Finset.Ico (a l n) (b l n), ξ k ω|}
                  = {ω | δ / 2 ≤ |(∑ k ∈ Finset.Ico (a l n) (b l n), ξ k ω) / Real.sqrt n|} := by
                ext ω
                simp only [Set.mem_ofPred_eq]
                rw [abs_div, abs_of_pos hsq, le_div_iff₀ hsq]
                constructor <;> intro h <;> linarith
              rw [hset]
              calc _ ≤ 2 * ENNReal.ofReal (3 * Real.exp (-(κ * L))) := by gcongr
                _ = ENNReal.ofReal (6 * Real.exp (-(κ * L))) := by
                  rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
                  congr 1
                  ring
          refine (Finset.sum_le_sum hterm).trans ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have := hL1 L hLL1
          push_cast
          linarith
        have lemE {J : ℕ} {Ω : Type u_1} {Ω' : Type u_2} [MeasurableSpace Ω] [MeasurableSpace Ω']
            (Pr : Measure Ω) [IsProbabilityMeasure Pr] (Pr' : Measure Ω') [IsProbabilityMeasure Pr']
            (ξ : Fin J → ℕ → Ω → ℝ) (hm : ∀ j k, Measurable (ξ j k))
            (hind : iIndepFun (fun (q : Fin J × ℕ) => ξ q.1 q.2) Pr)
            (hid : ∀ j k, IdentDistrib (ξ j k) (ξ j 0) Pr Pr)
            (hL2 : ∀ j, MemLp (ξ j 0) 2 Pr) (h0 : ∀ j, ∫ ω, ξ j 0 ω ∂Pr = 0) (s2 lam : Fin J → ℝ)
            (hs : ∀ j, variance (ξ j 0) Pr = s2 j)
            (hs2 : ∀ j, 0 < s2 j) (hlam : ∀ j, 0 < lam j)
            (W : Ω' → ℝ → Fin J → ℝ) (hW : IsIndepStdBrownian Pr' W) (L M : ℕ) (hL : 0 < L) :
            TendstoInDistribution (fun (n : ℕ) ω (i : Fin M) (j : Fin J) =>
                (∑ k ∈ Finset.range ⌊lam j * n * ((((i : ℕ) : ℝ) + 1) / L)⌋₊, ξ j k ω) / Real.sqrt n)
              atTop (fun ω' (i : Fin M) (j : Fin J) =>
                Real.sqrt (lam j * s2 j) * W ω' ((((i : ℕ) : ℝ) + 1) / L) j) (fun _ => Pr) Pr' := by
          classical
          obtain ⟨hWm, hW0, hWi⟩ := hW
          have hL' : (0 : ℝ) < L := by exact_mod_cast hL
          -- grouping of an independent family over disjoint blocks
          have hgroup : ∀ (S : Fin M × Fin J → Finset ℕ),
              (∀ p q : Fin M × Fin J, p ≠ q → p.2 = q.2 → Disjoint (S p) (S q)) →
              iIndepFun (fun (p : Fin M × Fin J) ω => ∑ k ∈ S p, ξ p.2 k ω) Pr := by
            intro S hS
            let f : ((p : Fin M × Fin J) × {k // k ∈ S p}) → Fin J × ℕ := fun q => (q.1.2, q.2.1)
            have hf : Function.Injective f := by
              rintro ⟨p, k, hk⟩ ⟨q, l, hl⟩ h
              simp only [f, Prod.mk.injEq] at h
              obtain ⟨h1, rfl⟩ := h
              by_cases hpq : p = q
              · subst hpq; rfl
              · exact absurd hl (Finset.disjoint_left.1 (hS p q hpq h1) hk)
            have h1 := hind.precomp hf
            let X : (p : Fin M × Fin J) → {k // k ∈ S p} → Ω → ℝ := fun p k => ξ p.2 k.1
            have hX : ∀ p k, Measurable (X p k) := fun p k => hm _ _
            have hPX : ∀ p k, IsProbabilityMeasure (Pr.map (X p k)) := fun p k =>
              Measure.isProbabilityMeasure_map (hX p k).aemeasurable
            have h2 : iIndepFun (fun (p : Fin M × Fin J) ω => (X p · ω)) Pr := by
              rw [iIndepFun_iff_map_fun_eq_infinitePi_map
                (fun p => measurable_pi_iff.2 (fun k => hX p k))]
              have e1 := (iIndepFun_iff_map_fun_eq_infinitePi_map (fun q => hm _ _)).1 h1
              have e2 : (MeasurableEquiv.piCurry (fun (p : Fin M × Fin J) (k : {k // k ∈ S p}) => ℝ)) ∘
                  (fun ω (q : (p : Fin M × Fin J) × {k // k ∈ S p}) => X q.1 q.2 ω)
                  = fun ω p k => X p k ω := by
                ext; simp [Sigma.curry]
              have e3 := Measure.infinitePi_map_piCurry (fun p k => Pr.map (X p k))
              have hXm : Measurable
                  (fun ω (q : (p : Fin M × Fin J) × {k // k ∈ S p}) => X q.1 q.2 ω) :=
                measurable_pi_iff.2 (fun q => hX q.1 q.2)
              have e5 := Measure.map_map (μ := Pr) (MeasurableEquiv.piCurry
                (fun (p : Fin M × Fin J) (k : {k // k ∈ S p}) => ℝ)).measurable hXm
              rw [← e2, ← e5]
              have e4 : (Measure.map (fun ω (q : (p : Fin M × Fin J) × {k // k ∈ S p}) => X q.1 q.2 ω) Pr)
                = Measure.infinitePi (fun q : (p : Fin M × Fin J) × {k // k ∈ S p} =>
                    Pr.map (X q.1 q.2)) := e1
              rw [e4, e3]
              congr 1
              funext p
              have h5 : iIndepFun (X p) Pr := by
                have hinj : Function.Injective (fun k : {k // k ∈ S p} => (p.2, (k : ℕ))) := by
                  intro k l h
                  simp only [Prod.mk.injEq, true_and] at h
                  exact Subtype.ext h
                exact hind.precomp hinj
              exact ((iIndepFun_iff_map_fun_eq_infinitePi_map (hX p)).1 h5).symm
            have h3 := h2.comp (fun p (x : {k // k ∈ S p} → ℝ) => ∑ k, x k) (fun p => by fun_prop)
            have h4 : (fun (p : Fin M × Fin J) ω => ∑ k ∈ S p, ξ p.2 k ω) =
                fun p => (fun (x : {k // k ∈ S p} → ℝ) => ∑ k, x k) ∘ (fun ω => (X p · ω)) := by
              funext p ω
              simp only [X, Function.comp]
              exact (Finset.sum_coe_sort (S p) (fun k => ξ p.2 k ω)).symm
            rw [h4]; exact h3
          -- block end points
          let a : ℕ → Fin M × Fin J → ℕ := fun n p => ⌊lam p.2 * n * (((p.1 : ℕ) : ℝ) / L)⌋₊
          let b : ℕ → Fin M × Fin J → ℕ := fun n p => ⌊lam p.2 * n * ((((p.1 : ℕ) : ℝ) + 1) / L)⌋₊
          have hmono : ∀ (j : Fin J) (n : ℕ) (x y : ℝ), x ≤ y →
              ⌊lam j * n * (x / L)⌋₊ ≤ ⌊lam j * n * (y / L)⌋₊ := by
            intro j n x y hxy
            apply Nat.floor_le_floor
            have := (hlam j).le
            gcongr
          have hab : ∀ n p, a n p ≤ b n p := fun n p => hmono _ _ _ _ (by linarith)
          let D : ℕ → Fin M × Fin J → Ω → ℝ := fun n p ω =>
            (∑ k ∈ Finset.Ico (a n p) (b n p), ξ p.2 k ω) / Real.sqrt n
          let G : Fin M × Fin J → Ω' → ℝ := fun p ω' => Real.sqrt (lam p.2 * s2 p.2) *
            (W ω' ((((p.1 : ℕ) : ℝ) + 1) / L) p.2 - W ω' (((p.1 : ℕ) : ℝ) / L) p.2)
          have hDm : ∀ n p, Measurable (D n p) := by
            intro n p
            exact (Finset.measurable_sum _ (fun k _ => hm _ _)).div_const _
          have hGm : ∀ p, Measurable (G p) := fun p => ((hWm _ _).sub (hWm _ _)).const_mul _
          have hDind : ∀ n, iIndepFun (D n) Pr := by
            intro n
            have h1 := hgroup (fun p => Finset.Ico (a n p) (b n p)) (by
              intro p q hpq h2
              have key : ∀ p q : Fin M × Fin J, p.2 = q.2 → p.1 < q.1 → b n p ≤ a n q := by
                intro p q h2 hlt
                simp only [a, b, h2]
                apply hmono
                have : (p.1 : ℕ) + 1 ≤ (q.1 : ℕ) := hlt
                exact_mod_cast this
              rw [Finset.disjoint_left]
              intro k hk hl
              rw [Finset.mem_Ico] at hk hl
              rcases lt_trichotomy p.1 q.1 with h | h | h
              · have := key p q h2 h; omega
              · exact hpq (Prod.ext h h2)
              · have := key q p h2.symm h; omega)
            exact h1.comp (fun p x => x / Real.sqrt n) (fun p => by fun_prop)
          have hfloor : ∀ (j : Fin J) (x : ℝ), 0 ≤ x →
              Tendsto (fun n : ℕ => (⌊lam j * n * (x / L)⌋₊ : ℝ) / n) atTop (𝓝 (lam j * (x / L))) := by
            intro j x hx
            have h1 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := lam j * (x / L))
              (by have := (hlam j).le; positivity)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
            refine h1.congr (fun n => ?_)
            simp only [Function.comp]
            rw [show lam j * (x / L) * (n : ℝ) = lam j * n * (x / L) by ring]
          have hDc : ∀ p, TendstoInDistribution (fun n => D n p) atTop (id : ℝ → ℝ) (fun _ => Pr)
              (gaussianReal 0 (lam p.2 / L * s2 p.2).toNNReal) := by
            intro p
            refine lemD Pr (ξ p.2) (hm p.2) (hind.precomp (g := fun k : ℕ => (p.2, k)) (by
                intro k l h
                simpa using h)) (hid p.2) (hL2 p.2) (h0 p.2) (s2 p.2)
              (hs p.2) (hs2 p.2) (fun n => a n p) (fun n => b n p) (fun n => hab n p) (lam p.2 / L)
              (div_pos (hlam _) hL') ?_
            have h1 := (hfloor p.2 (((p.1 : ℕ) : ℝ) + 1) (by positivity)).sub
              (hfloor p.2 (((p.1 : ℕ) : ℝ)) (by positivity))
            rw [show lam p.2 * ((((p.1 : ℕ) : ℝ) + 1) / L) - lam p.2 * (((p.1 : ℕ) : ℝ) / L)
              = lam p.2 / L by ring] at h1
            refine h1.congr (fun n => ?_)
            rw [Nat.cast_sub (hab n p), sub_div]
          let s : Fin (M + 1) → ℝ := fun i => ((i : ℕ) : ℝ) / L
          have hs0 : 0 ≤ s 0 := by simp [s]
          have hsm : StrictMono s := by
            intro i j hij
            simp only [s]
            have : (i : ℕ) < (j : ℕ) := hij
            have : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast this
            gcongr
          obtain ⟨hWind, hWg⟩ := hWi M s hs0 hsm
          have hssucc : ∀ i : Fin M, s i.succ = (((i : ℕ) : ℝ) + 1) / L := by
            intro i; simp [s]
          have hscast : ∀ i : Fin M, s i.castSucc = ((i : ℕ) : ℝ) / L := by
            intro i; simp [s]
          simp only [hssucc, hscast] at hWind hWg
          have hGind : iIndepFun G Pr' :=
            hWind.comp (fun p x => Real.sqrt (lam p.2 * s2 p.2) * x) (fun p => by fun_prop)
          have hGlaw : ∀ p, Pr'.map (G p) = gaussianReal 0 (lam p.2 / L * s2 p.2).toNNReal := by
            intro p
            have h1 : G p = (fun x => Real.sqrt (lam p.2 * s2 p.2) * x) ∘
              (fun ω' => W ω' ((((p.1 : ℕ) : ℝ) + 1) / L) p.2 - W ω' (((p.1 : ℕ) : ℝ) / L) p.2) := rfl
            have hWd : Measurable (fun ω' => W ω' ((((p.1 : ℕ) : ℝ) + 1) / L) p.2
                - W ω' (((p.1 : ℕ) : ℝ) / L) p.2) := (hWm _ _).sub (hWm _ _)
            have h2 : Measurable (fun x : ℝ => Real.sqrt (lam p.2 * s2 p.2) * x) := by fun_prop
            rw [h1, ← Measure.map_map h2 hWd, hWg, gaussianReal_map_const_mul]
            congr 1
            · simp
            · have hp : 0 ≤ lam p.2 * s2 p.2 := (mul_pos (hlam _) (hs2 _)).le
              have hp2 : 0 ≤ lam p.2 / L * s2 p.2 :=
                (mul_pos (div_pos (hlam _) hL') (hs2 _)).le
              apply NNReal.eq
              rw [Real.coe_toNNReal _ hp2, NNReal.coe_mul, NNReal.coe_mk, Real.sq_sqrt hp,
                Real.coe_toNNReal _ (by rw [← sub_div]; apply div_nonneg _ hL'.le; linarith)]
              ring
          have hjoint : TendstoInDistribution (fun (n : ℕ) ω p => D n p ω) atTop (fun ω' p => G p ω')
              (fun _ => Pr) Pr' := by
            refine ⟨fun n => (measurable_pi_iff.2 (hDm n)).aemeasurable,
              (measurable_pi_iff.2 hGm).aemeasurable, ?_⟩
            let ν : ℕ → Fin M × Fin J → ProbabilityMeasure ℝ := fun n p =>
              ⟨Pr.map (D n p), Measure.isProbabilityMeasure_map (hDm n p).aemeasurable⟩
            let ν' : Fin M × Fin J → ProbabilityMeasure ℝ := fun p =>
              ⟨(gaussianReal 0 (lam p.2 / L * s2 p.2).toNNReal).map id,
                  Measure.isProbabilityMeasure_map (hDc p).aemeasurable_limit⟩
            have hν : Tendsto ν atTop (𝓝 ν') := tendsto_pi_nhds.2 (fun p => (hDc p).tendsto)
            have hc : Continuous (fun μ : Fin M × Fin J → ProbabilityMeasure ℝ =>
              ProbabilityMeasure.pi μ) := ProbabilityMeasure.continuous_pi
            have h1 := (hc.tendsto ν').comp hν
            have h2 : (⟨Pr'.map (fun ω' p => G p ω'), Measure.isProbabilityMeasure_map
                (measurable_pi_iff.2 hGm).aemeasurable⟩ : ProbabilityMeasure (Fin M × Fin J → ℝ)) =
                ProbabilityMeasure.pi ν' := by
              apply Subtype.ext
              change Pr'.map (fun ω' p => G p ω') = Measure.pi (fun p => (ν' p : Measure ℝ))
              refine ((iIndepFun_iff_map_fun_eq_pi_map (fun p => (hGm p).aemeasurable)).1 hGind).trans ?_
              congr 1
              funext p
              exact (hGlaw p).trans Measure.map_id.symm
            rw [h2]
            refine h1.congr (fun n => ?_)
            apply Subtype.ext
            exact ((iIndepFun_iff_map_fun_eq_pi_map (fun p => (hDm n p).aemeasurable)).1 (hDind n)).symm
          let g : (Fin M × Fin J → ℝ) → (Fin M → Fin J → ℝ) :=
            fun x i j => ∑ i' ∈ Finset.Iic i, x (i', j)
          have hg : Continuous g := by
            refine continuous_pi (fun i => continuous_pi (fun j => ?_))
            exact continuous_finsetSum _ (fun i' _ => continuous_apply _)
          have htel : ∀ (F : ℕ → ℝ) (i : Fin M),
              ∑ i' ∈ Finset.Iic i, (F ((i' : ℕ) + 1) - F (i' : ℕ)) = F ((i : ℕ) + 1) - F 0 := by
            intro F i
            have h1 := Finset.sum_map (Finset.Iic i) Fin.valEmbedding (fun m : ℕ => F (m + 1) - F m)
            rw [Fin.map_valEmbedding_Iic, ← Nat.range_succ_eq_Iic, Finset.sum_range_sub] at h1
            exact h1.symm
          refine (hjoint.continuous_comp hg).congr (fun n => ?_) ?_
          · refine Filter.Eventually.of_forall (fun ω => ?_)
            funext i j
            have h1 := htel (fun m => (∑ k ∈ Finset.range ⌊lam j * n * ((m : ℝ) / L)⌋₊, ξ j k ω)
              / Real.sqrt n) i
            simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div, mul_zero, Nat.floor_zero,
              Finset.range_zero, Finset.sum_empty, sub_zero] at h1
            refine Eq.trans ?_ h1
            simp only [g, Function.comp, D]
            refine Finset.sum_congr rfl (fun i' _ => ?_)
            rw [Finset.sum_Ico_eq_sub _ (hab n (i', j)), sub_div]
          · filter_upwards [hW0] with ω hω
            funext i j
            have h1 := htel (fun m => Real.sqrt (lam j * s2 j) * W ω ((m : ℝ) / L) j) i
            simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div, (hω j).1, mul_zero,
              sub_zero] at h1
            refine Eq.trans ?_ h1
            simp only [g, Function.comp, G]
            refine Finset.sum_congr rfl (fun i' _ => ?_)
            ring
        have lemF {Ω : Type u_1} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
            (ξ : ℕ → Ω → ℝ) (lam : ℝ) (hlam : 0 < lam)
            (hosc : ∀ (K : ℕ) (δ ε : ℝ), 0 < δ → 0 < ε →
              ∃ L0 : ℕ, 0 < L0 ∧ ∀ L ≥ L0, ∀ᶠ n : ℕ in atTop,
              Pr {ω | ∃ l < L * K, ∃ m : ℕ, ⌊lam * n * ((l : ℝ) / L)⌋₊ ≤ m ∧
                m ≤ ⌊lam * n * (((l : ℝ) + 1) / L)⌋₊ ∧
                δ * Real.sqrt n < |∑ k ∈ Finset.range m, ξ k ω
                  - ∑ k ∈ Finset.range ⌊lam * n * ((l : ℝ) / L)⌋₊, ξ k ω|} ≤ ENNReal.ofReal ε)
            (X : ℕ → Ω → ℝ → ℝ)
            (hren : ∀ K η ε : ℝ, 0 < η → 0 < ε → ∀ᶠ n : ℕ in atTop,
              Pr {ω | ¬ ∀ t ∈ Set.Icc (0 : ℝ) K, ∃ m : ℕ, |(m : ℝ) - lam * n * t| ≤ η * n ∧
                |X n ω t - (∑ k ∈ Finset.range m, ξ k ω) / Real.sqrt n| ≤ η} ≤ ENNReal.ofReal ε) :
            (∀ (K : ℕ) (δ ε : ℝ), 0 < δ → 0 < ε → ∀ᶠ n : ℕ in atTop,
              Pr {ω | ∃ t ∈ Set.Icc (0 : ℝ) K, δ < |X n ω t
                - (∑ k ∈ Finset.range ⌊lam * n * t⌋₊, ξ k ω) / Real.sqrt n|} ≤ ENNReal.ofReal ε) ∧
            (∀ (K : ℕ) (δ ε : ℝ), 0 < δ → 0 < ε → ∃ L0 : ℕ, 0 < L0 ∧ ∀ L ≥ L0, ∀ᶠ n : ℕ in atTop,
              Pr {ω | ∃ l < L * K, ∃ t ∈ Set.Icc ((l : ℝ) / L) (((l : ℝ) + 1) / L),
                δ < |X n ω t - X n ω (((l : ℝ) + 1) / L)|} ≤ ENNReal.ofReal ε) := by
          have hunion : ∀ (A B C : Set Ω) (ε : ℝ), 0 < ε → Pr A ≤ ENNReal.ofReal (ε / 2) →
              Pr B ≤ ENNReal.ofReal (ε / 2) → (∀ ω, ω ∉ A → ω ∉ B → ω ∉ C) → Pr C ≤ ENNReal.ofReal ε := by
            intro A B C ε hε hA hB h
            have hsub : C ⊆ A ∪ B := by
              intro ω hω
              by_contra hc
              rw [Set.mem_union, not_or] at hc
              exact h ω hc.1 hc.2 hω
            calc Pr C ≤ Pr (A ∪ B) := measure_mono hsub
              _ ≤ Pr A + Pr B := measure_union_le _ _
              _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hA hB
              _ = ENNReal.ofReal ε := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
          have part1 : ∀ (K : ℕ) (δ ε : ℝ), 0 < δ → 0 < ε → ∀ᶠ n : ℕ in atTop,
              Pr {ω | ∃ t ∈ Set.Icc (0 : ℝ) K, δ < |X n ω t
                - (∑ k ∈ Finset.range ⌊lam * n * t⌋₊, ξ k ω) / Real.sqrt n|} ≤ ENNReal.ofReal ε := by
            intro K δ ε hδ hε
            obtain ⟨L, hL, hosc'⟩ := hosc (K + 2) (δ / 8) (ε / 2) (by positivity) (by positivity)
            have hLr : (0 : ℝ) < L := by exact_mod_cast hL
            obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ δ / 8 ∧ η * L ≤ lam := by
              refine ⟨min (δ / 8) (lam / L), by positivity, min_le_left _ _, ?_⟩
              rw [← le_div_iff₀ hLr]
              exact min_le_right _ _
            filter_upwards [hosc' L le_rfl, hren K η (ε / 2) hη (by positivity), eventually_ge_atTop 1]
              with n hA hB hn
            refine hunion _ _ _ ε hε hA hB ?_
            intro ω hωA hωB
            have hnr : (0 : ℝ) < n := by exact_mod_cast hn
            have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hnr
            simp only [Set.mem_setOf_eq, not_not] at hωB
            simp only [Set.mem_setOf_eq, not_exists, not_and, not_lt] at hωA ⊢
            intro t ht
            obtain ⟨m, hm1, hm2⟩ := hωB t ht
            set S : ℕ → ℝ := fun m => ∑ k ∈ Finset.range m, ξ k ω with hS
            set g : ℕ → ℕ := fun l => ⌊lam * n * ((l : ℝ) / L)⌋₊ with hg
            have hosc2 : ∀ l : ℕ, l < L * (K + 2) → ∀ m : ℕ, g l ≤ m → m ≤ g (l + 1) →
                |S m - S (g l)| ≤ δ / 8 * Real.sqrt n := by
              intro l hl m h1 h2
              refine hωA l hl m h1 ?_
              simpa [hg] using h2
            have hgm : ∀ l : ℕ, g l ≤ g (l + 1) := by
              intro l
              apply Nat.floor_le_floor
              push_cast
              gcongr
              linarith
            have hm1' := abs_le.1 hm1
            have hln : 0 < lam * n := by positivity
            have ht0 := ht.1
            have htK := ht.2
            obtain ⟨l, hl1, hl2⟩ : ∃ l : ℕ, (l : ℝ) ≤ t * L ∧ t * L < l + 1 :=
              ⟨⌊t * L⌋₊, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
            have hlK : l ≤ L * K := by
              have : (l : ℝ) ≤ L * K := by nlinarith
              exact_mod_cast this
            have hlb : l + 1 < L * (K + 2) := by nlinarith
            have hηn : η * n ≤ lam * n / L := by
              rw [le_div_iff₀ hLr]; nlinarith
            have hT1 : g l ≤ ⌊lam * n * t⌋₊ := by
              apply Nat.floor_le_floor
              refine mul_le_mul_of_nonneg_left ?_ hln.le
              rw [div_le_iff₀ hLr]; exact hl1
            have hT2 : ⌊lam * n * t⌋₊ ≤ g (l + 1) := by
              apply Nat.floor_le_floor
              refine mul_le_mul_of_nonneg_left ?_ hln.le
              rw [le_div_iff₀ hLr]; push_cast; exact hl2.le
            have hT := hosc2 l (by omega) _ hT1 hT2
            have hGG := hosc2 l (by omega) _ (hgm l) le_rfl
            have hup : m ≤ g (l + 2) := by
              apply Nat.le_floor
              have h1 : (m : ℝ) ≤ lam * n * t + lam * n / L := by linarith
              refine h1.trans ?_
              have h2 : t ≤ (l + 1) / L := by rw [le_div_iff₀ hLr]; exact hl2.le
              have h3 : lam * n * t ≤ lam * n * ((l + 1) / L) := mul_le_mul_of_nonneg_left h2 hln.le
              have h4 : lam * n * (((l + 2 : ℕ) : ℝ) / L) = lam * n * ((l + 1) / L) + lam * n / L := by
                push_cast; ring
              rw [h4]; linarith
            have hSm : |S m - S ⌊lam * n * t⌋₊| ≤ 3 * (δ / 8 * Real.sqrt n) := by
              have hdp : 0 ≤ δ / 8 * Real.sqrt n := by positivity
              rcases le_total m (g l) with hc | hc
              · rcases Nat.eq_zero_or_pos l with h0 | h0
                · have hg0 : g l = 0 := by simp [hg, h0]
                  have hme : m = g l := by omega
                  rw [hme, abs_sub_comm]
                  linarith
                · obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
                  have hlow : g j ≤ m := by
                    apply Nat.floor_le_of_le
                    have h2 : ((j : ℝ) + 1) / L ≤ t := by
                      rw [div_le_iff₀ hLr]; push_cast at hl1; exact hl1
                    have h3 : lam * n * ((j + 1) / L) ≤ lam * n * t := mul_le_mul_of_nonneg_left h2 hln.le
                    have h4 : lam * n * ((j : ℝ) / L) = lam * n * ((j + 1) / L) - lam * n / L := by ring
                    rw [h4]; linarith
                  have a1 := abs_le.1 (hosc2 j (by omega) m hlow hc)
                  have a2 := abs_le.1 (hosc2 j (by omega) _ (hgm j) le_rfl)
                  have a3 := abs_le.1 hT
                  rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
              · rcases le_total m (g (l + 1)) with hc2 | hc2
                · have a1 := abs_le.1 (hosc2 l (by omega) m hc hc2)
                  have a3 := abs_le.1 hT
                  rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a3.1, a3.2]
                · have a1 := abs_le.1 (hosc2 (l + 1) hlb m hc2 hup)
                  have a2 := abs_le.1 hGG
                  have a3 := abs_le.1 hT
                  rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
            have hfin : |S m / Real.sqrt n - S ⌊lam * n * t⌋₊ / Real.sqrt n| ≤ 3 * (δ / 8) := by
              rw [← sub_div, abs_div, abs_of_pos hsq, div_le_iff₀ hsq]
              linarith
            have b1 := abs_le.1 hfin
            have b2 := abs_le.1 hm2
            change |X n ω t - S ⌊lam * n * t⌋₊ / Real.sqrt n| ≤ δ
            rw [abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
          refine ⟨part1, ?_⟩
          intro K δ ε hδ hε
          obtain ⟨L0, hL0, hosc'⟩ := hosc K (δ / 8) (ε / 2) (by positivity) (by positivity)
          refine ⟨L0, hL0, ?_⟩
          intro L hLL
          have hLr : (0 : ℝ) < L := by exact_mod_cast (lt_of_lt_of_le hL0 hLL)
          filter_upwards [hosc' L hLL, part1 K (δ / 8) (ε / 2) (by positivity) (by positivity),
            eventually_ge_atTop 1] with n hA hB hn
          refine hunion _ _ _ ε hε hA hB ?_
          intro ω hωA hωB
          have hnr : (0 : ℝ) < n := by exact_mod_cast hn
          have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hnr
          have hln : 0 < lam * n := by positivity
          simp only [Set.mem_setOf_eq, not_exists, not_and, not_lt] at hωA hωB ⊢
          intro l hl t ht
          have hlt : ((l : ℝ) + 1) / L ≤ K := by
            rw [div_le_iff₀ hLr]
            have : l + 1 ≤ K * L := by rw [mul_comm]; exact hl
            exact_mod_cast this
          have hl0 : (0 : ℝ) ≤ (l : ℝ) / L := by positivity
          have hle : (l : ℝ) / L ≤ ((l : ℝ) + 1) / L := by gcongr; linarith
          have c1 := abs_le.1 (hωB t ⟨hl0.trans ht.1, ht.2.trans hlt⟩)
          have c2 := abs_le.1 (hωB (((l : ℝ) + 1) / L) ⟨hl0.trans hle, hlt⟩)
          have d1 := hωA l hl ⌊lam * n * t⌋₊
            (Nat.floor_le_floor (mul_le_mul_of_nonneg_left ht.1 hln.le))
            (Nat.floor_le_floor (mul_le_mul_of_nonneg_left ht.2 hln.le))
          have d2 := hωA l hl ⌊lam * n * (((l : ℝ) + 1) / L)⌋₊
            (Nat.floor_le_floor (mul_le_mul_of_nonneg_left hle hln.le)) le_rfl
          have hdiv : ∀ a b : ℝ, |a - b| ≤ δ / 8 * Real.sqrt n →
              |a / Real.sqrt n - b / Real.sqrt n| ≤ δ / 8 := by
            intro a b h
            rw [← sub_div, abs_div, abs_of_pos hsq, div_le_iff₀ hsq]
            exact h
          have e1 := abs_le.1 (hdiv _ _ d1)
          have e2 := abs_le.1 (hdiv _ _ d2)
          rw [abs_le]
          constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, e1.1, e1.2, e2.1, e2.2]
        have lemH {Ω : Type u_1} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
            (V : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (V k)) (hnn : ∀ k ω, 0 ≤ V k ω) (hind : iIndepFun V Pr)
            (hid : ∀ k, IdentDistrib (V k) (V 0) Pr Pr)
            (hL2 : MemLp (V 0) 2 Pr) (v : ℝ) (hv : ∫ ω, V 0 ω ∂Pr = v) (η ε : ℝ) (hη : 0 < η)
            (hε : 0 < ε) :
            ∃ N : ℕ, Pr {ω | ¬ ((∀ m ≥ N, |(∑ k ∈ Finset.range m, V k ω) / (m : ℝ) - v| ≤ η) ∧
              ∀ m ≥ N, V m ω ≤ η * Real.sqrt m)} ≤ ENNReal.ofReal ε := by
          have hae : ∀ᵐ ω ∂Pr, ∃ N : ℕ, (∀ m ≥ N, |(∑ k ∈ Finset.range m, V k ω) / (m : ℝ) - v| ≤ η) ∧
              ∀ m ≥ N, V m ω ≤ η * Real.sqrt m := by
            have hpw : Pairwise (fun i j => IndepFun (V i) (V j) Pr) := fun i j hij => hind.indepFun hij
            have h1 := strong_law_ae_real (μ := Pr) V (hL2.integrable (by norm_num)) hpw hid
            have h2 := strong_law_ae_real (μ := Pr) (fun k ω => (V k ω) ^ 2) hL2.integrable_sq
              (fun i j hij => (hpw hij).comp (φ := fun x : ℝ => x ^ 2) (ψ := fun x : ℝ => x ^ 2)
                (by fun_prop) (by fun_prop))
              (fun i => (hid i).comp (u := fun x : ℝ => x ^ 2) (by fun_prop))
            filter_upwards [h1, h2] with ω h1 h2
            rw [hv] at h1
            have e1 : ∀ᶠ m : ℕ in atTop, |(∑ k ∈ Finset.range m, V k ω) / (m : ℝ) - v| ≤ η := by
              have := (Metric.tendsto_nhds.1 h1) η hη
              filter_upwards [this] with m hm'
              rw [Real.dist_eq] at hm'
              exact hm'.le
            have h3 : Tendsto (fun n : ℕ => (V n ω) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
              have h4 := h2.comp (tendsto_add_atTop_nat 1)
              have h5 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
                tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
              have h6 := (h4.mul h5).sub h2
              rw [add_zero, mul_one, sub_self] at h6
              refine h6.congr' ?_
              filter_upwards [eventually_ge_atTop 1] with n hn
              have hn' : (n : ℝ) ≠ 0 := by positivity
              have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
              simp only [Function.comp, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
              field_simp
              ring
            have e2 : ∀ᶠ m : ℕ in atTop, V m ω ≤ η * Real.sqrt m := by
              have := (Metric.tendsto_nhds.1 h3) (η ^ 2) (by positivity)
              filter_upwards [this, eventually_ge_atTop 1] with m hm' hm1
              have hmp : (0 : ℝ) < m := by exact_mod_cast hm1
              rw [Real.dist_eq, sub_zero] at hm'
              have h7 := (le_abs_self _).trans hm'.le
              rw [div_le_iff₀ hmp] at h7
              refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
              rw [mul_pow, Real.sq_sqrt hmp.le]
              exact h7
            obtain ⟨N, hN⟩ := eventually_atTop.1 (e1.and e2)
            exact ⟨N, fun m hm' => (hN m hm').1, fun m hm' => (hN m hm').2⟩
          set B : ℕ → Set Ω := fun N => {ω | ¬ ((∀ m ≥ N, |(∑ k ∈ Finset.range m, V k ω) / (m : ℝ) - v| ≤ η) ∧
              ∀ m ≥ N, V m ω ≤ η * Real.sqrt m)} with hB
          have hBm : ∀ N, MeasurableSet (B N) := by
            intro N
            have : B N = ((⋂ m : ℕ, ⋂ _ : m ≥ N, {ω | |(∑ k ∈ Finset.range m, V k ω) / (m : ℝ) - v| ≤ η}) ∩
                (⋂ m : ℕ, ⋂ _ : m ≥ N, {ω | V m ω ≤ η * Real.sqrt m}))ᶜ := by
              ext ω
              simp [hB]
            rw [this]
            refine MeasurableSet.compl (MeasurableSet.inter ?_ ?_)
            · refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => ?_
              refine measurableSet_le ?_ measurable_const
              have : Measurable (fun ω => ∑ k ∈ Finset.range m, V k ω) :=
                Finset.measurable_fun_sum _ fun k _ => hm k
              exact ((this.div_const _).sub_const _).abs
            · refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => ?_
              exact measurableSet_le (hm m) measurable_const
          have hanti : Antitone B := by
            intro N M hNM ω hω h
            exact hω ⟨fun m hm' => h.1 m (hNM.trans hm'), fun m hm' => h.2 m (hNM.trans hm')⟩
          have hlim := tendsto_measure_iInter_atTop (μ := Pr) (s := B)
            (fun N => (hBm N).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
          have h0 : Pr (⋂ N, B N) = 0 := by
            refine measure_mono_null ?_ (ae_iff.1 hae)
            intro ω hω
            rintro ⟨N, hN⟩
            exact (Set.mem_iInter.1 hω N) hN
          rw [h0] at hlim
          have := hlim.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))
          exact this.exists
        have lemG1 {J : ℕ} (P : Measure {x : ℝ → Fin J → ℝ // ContinuousOn x (Set.Ici 0)})
            [IsProbabilityMeasure P]
            (Pn : ℕ → Measure {x : ℝ → Fin J → ℝ // ContinuousOn x (Set.Ici 0)})
            [∀ n, IsProbabilityMeasure (Pn n)]
            (hatom : ∀ t : ℝ, 0 < t → ∀ (j : Fin J) (c : ℝ), P {x | x.1 t j = c} = 0)
            (htight : ∀ (K : ℕ) (δ ε : ℝ), 0 < δ → 0 < ε → ∃ L0 : ℕ, 0 < L0 ∧ ∀ L ≥ L0,
              ∀ᶠ n : ℕ in atTop,
              Pn n {x | ∃ l < L * K, ∃ t ∈ Set.Icc ((l : ℝ) / L) (((l : ℝ) + 1) / L), ∃ j,
                δ < |x.1 t j - x.1 (((l : ℝ) + 1) / L) j|} ≤ ENNReal.ofReal ε)
            (hfidi : ∀ (L M : ℕ), 0 < L → ∀ O : Set (Fin M → Fin J → ℝ), IsOpen O → ∀ c : ENNReal,
              c < P {x | (fun (i : Fin M) (j : Fin J) => x.1 ((((i : ℕ) : ℝ) + 1) / L) j) ∈ O} →
              ∀ᶠ n in atTop,
                c ≤ Pn n {x | (fun (i : Fin M) (j : Fin J) => x.1 ((((i : ℕ) : ℝ) + 1) / L) j) ∈ O})
            (k : ℕ) :
            ∃ (code : {x : ℝ → Fin J → ℝ // ContinuousOn x (Set.Ici 0)} → ℕ)
              (G' G : Set {x : ℝ → Fin J → ℝ // ContinuousOn x (Set.Ici 0)}) (R : ℕ),
              Measurable code ∧ MeasurableSet G' ∧
              MeasurableSet G ∧ P G'ᶜ ≤ (2⁻¹ : ENNReal) ^ k ∧ (∀ x ∈ G', code x < R) ∧
              (∀ᶠ n in atTop, ∀ m < R, (1 - (2⁻¹ : ENNReal) ^ k) * P (G' ∩ code ⁻¹' {m}) ≤
                Pn n (G ∩ code ⁻¹' {m})) ∧
              ∀ x ∈ G', ∀ y ∈ G, code x = code y →
                ∀ t ∈ Set.Icc (0 : ℝ) k, ∀ j, |x.1 t j - y.1 t j| ≤ (1 / 2) ^ k := by
          classical
          -- evaluation measurability
          have hev : ∀ (t : ℝ) (j : Fin J), Measurable
              (fun x : {x : ℝ → Fin J → ℝ // ContinuousOn x (Set.Ici 0)} => x.1 t j) := by
            intro t j
            exact (measurable_pi_apply j).comp ((measurable_pi_apply t).comp measurable_subtype_coe)
          obtain ⟨K, hK⟩ : ∃ K : ℕ, K = k + 1 := ⟨_, rfl⟩
          obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (1 / 2) ^ k / 4 := ⟨_, rfl⟩
          have hδ0 : 0 < δ := by rw [hδ]; positivity
          obtain ⟨Osc, hOsc⟩ : ∃ Osc : ℕ → ℝ → Set {x : ℝ → Fin J → ℝ // ContinuousOn x (Set.Ici 0)},
              ∀ N d x, x ∈ Osc N d ↔ ∀ l < N * K, ∀ t ∈ Set.Icc ((l : ℝ) / N) (((l : ℝ) + 1) / N),
                ∀ j, |x.1 t j - x.1 (((l : ℝ) + 1) / N) j| ≤ d :=
            ⟨fun N d => {x | ∀ l < N * K, ∀ t ∈ Set.Icc ((l : ℝ) / N) (((l : ℝ) + 1) / N),
                ∀ j, |x.1 t j - x.1 (((l : ℝ) + 1) / N) j| ≤ d}, fun _ _ _ => Iff.rfl⟩
          -- measurability of one cell
          have hcell : ∀ (a b d : ℝ) (j : Fin J), 0 ≤ a → a ≤ b → MeasurableSet
              {x : {x : ℝ → Fin J → ℝ // ContinuousOn x (Set.Ici 0)} |
                ∀ t ∈ Set.Icc a b, |x.1 t j - x.1 b j| ≤ d} := by
            intro a b d j ha hab
            have heq : {x : {x : ℝ → Fin J → ℝ // ContinuousOn x (Set.Ici 0)} |
                ∀ t ∈ Set.Icc a b, |x.1 t j - x.1 b j| ≤ d} =
                ⋂ q : ℚ, {x | |x.1 (max a (min b (q : ℝ))) j - x.1 b j| ≤ d} := by
              ext x
              simp only [Set.mem_setOf_eq, Set.mem_iInter]
              constructor
              · intro h q
                exact h _ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
              · intro h t ht
                have hc1 : Continuous (fun s : ℝ => x.1 (max a (min b s))) := by
                  apply x.2.comp_continuous (by fun_prop)
                  intro s
                  exact le_trans ha (le_max_left _ _)
                have hc2 : Continuous (fun s : ℝ => |x.1 (max a (min b s)) j - x.1 b j|) :=
                  (((continuous_apply j).comp hc1).sub continuous_const).abs
                have hcl : IsClosed {s : ℝ | |x.1 (max a (min b s)) j - x.1 b j| ≤ d} :=
                  isClosed_le hc2 continuous_const
                have := (Rat.denseRange_cast (𝕜 := ℝ)).induction_on
                  (p := fun s : ℝ => |x.1 (max a (min b s)) j - x.1 b j| ≤ d) t hcl h
                simpa [min_eq_right ht.2, max_eq_right ht.1] using this
            rw [heq]
            refine MeasurableSet.iInter fun q => ?_
            exact measurableSet_le (((hev _ j).sub (hev _ j)).abs) measurable_const
          have hOscM : ∀ N d, MeasurableSet (Osc N d) := by
            intro N d
            have heq : Osc N d = ⋂ l : ℕ, ⋂ (_ : l < N * K), ⋂ j : Fin J,
                {x | ∀ t ∈ Set.Icc ((l : ℝ) / N) (((l : ℝ) + 1) / N),
                  |x.1 t j - x.1 (((l : ℝ) + 1) / N) j| ≤ d} := by
              ext x
              simp only [hOsc, Set.mem_iInter, Set.mem_setOf_eq]
              exact ⟨fun h l hl j t ht => h l hl t ht j, fun h l hl t ht j => h l hl j t ht⟩
            rw [heq]
            refine MeasurableSet.iInter fun l => MeasurableSet.iInter fun hl =>
              MeasurableSet.iInter fun j => ?_
            refine hcell _ _ d j (by positivity) ?_
            gcongr
            linarith
          -- uniform continuity
          have hunif : ∀ (d : ℝ), 0 < d → ∀ x : {x : ℝ → Fin J → ℝ // ContinuousOn x (Set.Ici 0)},
              ∀ᶠ N : ℕ in atTop, x ∈ Osc N d := by
            intro d hd x
            have huc : UniformContinuousOn x.1 (Set.Icc 0 (K : ℝ)) :=
              isCompact_Icc.uniformContinuousOn_of_continuous (x.2.mono fun t ht => ht.1)
            rw [Metric.uniformContinuousOn_iff] at huc
            obtain ⟨e, he, hx⟩ := huc d hd
            obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / e)
            filter_upwards [eventually_ge_atTop (N0 + 1)] with N hN
            rw [hOsc]
            intro l hl t ht j
            have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
            have hNe : 1 / N < e := by
              rw [div_lt_comm₀ hNpos he]
              refine hN0.trans_le ?_
              exact_mod_cast (by omega : N0 ≤ N)
            have hl0 : (0 : ℝ) ≤ (l : ℝ) / N := by positivity
            have hle : ((l : ℝ) + 1) / N ≤ K := by
              rw [div_le_iff₀ hNpos]
              have : l + 1 ≤ N * K := hl
              have : ((l + 1 : ℕ) : ℝ) ≤ ((N * K : ℕ) : ℝ) := by exact_mod_cast this
              push_cast at this; linarith
            have hstep : ((l : ℝ) + 1) / N = (l : ℝ) / N + 1 / N := by ring
            have hpos1 : 0 < 1 / (N : ℝ) := by positivity
            have h1 := hx t ⟨hl0.trans ht.1, ht.2.trans hle⟩ (((l : ℝ) + 1) / N)
              ⟨by rw [hstep]; linarith, hle⟩ (by
                rw [Real.dist_eq, abs_lt]
                have := ht.1; have := ht.2
                constructor <;> linarith)
            have h2 := (dist_le_pi_dist (x.1 t) (x.1 (((l : ℝ) + 1) / N)) j)
            rw [Real.dist_eq] at h2
            exact h2.trans h1.le
          -- small probability
          have hε0 : (2⁻¹ : ENNReal) ^ k ≠ 0 := by simp
          have hε20 : (2⁻¹ : ENNReal) ^ k / 2 ≠ 0 := by simp
          have hεtop : (2⁻¹ : ENNReal) ^ k ≠ ⊤ := by simp
          have hN : ∃ N : ℕ, 0 < N ∧ P (Osc N (δ / 2))ᶜ ≤ (2⁻¹ : ENNReal) ^ k / 2 := by
            have ht := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (A := ∅) atTop P
              (As := fun N : ℕ => (Osc N (δ / 2))ᶜ) (fun N => (hOscM N _).compl) (fun x => by
                filter_upwards [hunif (δ / 2) (by linarith) x] with N hN
                simp [hN])
            rw [measure_empty] at ht
            have h1 := ht.eventually (ge_mem_nhds (pos_iff_ne_zero.mpr hε20))
            obtain ⟨N, hN1, hN2⟩ := (h1.and (eventually_ge_atTop 1)).exists
            exact ⟨N, hN2, hN1⟩
          obtain ⟨N, hN0, hNP⟩ := hN
          have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
          obtain ⟨F, hF⟩ : ∃ F : {x : ℝ → Fin J → ℝ // ContinuousOn x (Set.Ici 0)} →
              (Fin (N * K) → Fin J → ℤ), ∀ x i j,
              F x i j = ⌊x.1 ((((i : ℕ) : ℝ) + 1) / N) j / δ⌋ :=
            ⟨fun x i j => ⌊x.1 ((((i : ℕ) : ℝ) + 1) / N) j / δ⌋, fun _ _ _ => rfl⟩
          have hFm : Measurable F := by
            refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
            have : (fun x => F x i j) = fun x => ⌊x.1 ((((i : ℕ) : ℝ) + 1) / N) j / δ⌋ := by
              funext x; exact hF x i j
            rw [this]
            exact Int.measurable_floor.comp ((hev _ j).div_const δ)
          obtain ⟨e, he⟩ := exists_injective_nat (Fin (N * K) → Fin J → ℤ)
          have hem : Measurable e := measurable_of_countable e
          have hcode : Measurable (fun x => e (F x)) := hem.comp hFm
          -- non-integrality
          obtain ⟨Z, hZ⟩ : ∃ Z : Set {x : ℝ → Fin J → ℝ // ContinuousOn x (Set.Ici 0)}, 
              Z = ⋂ i : Fin (N * K), ⋂ j : Fin J, ⋂ c : ℤ,
                {x | x.1 ((((i : ℕ) : ℝ) + 1) / N) j = c * δ}ᶜ := ⟨_, rfl⟩
          have hZm : MeasurableSet Z := by
            rw [hZ]
            refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
              MeasurableSet.iInter fun c => MeasurableSet.compl ?_
            exact measurableSet_eq_fun (hev _ j) measurable_const
          have hZ0 : P Zᶜ = 0 := by
            rw [hZ]
            simp only [Set.compl_iInter, compl_compl]
            refine measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun c => ?_
            exact hatom _ (by positivity) j _
          have hR : ∃ R : ℕ, P {x | e (F x) < R}ᶜ ≤ (2⁻¹ : ENNReal) ^ k / 2 := by
            have ht := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (A := ∅) atTop P
              (As := fun R : ℕ => {x | e (F x) < R}ᶜ)
              (fun R => (measurableSet_lt hcode measurable_const).compl) (fun x => by
                filter_upwards [eventually_gt_atTop (e (F x))] with N hN
                simp [hN])
            rw [measure_empty] at ht
            exact (ht.eventually (ge_mem_nhds (pos_iff_ne_zero.mpr hε20))).exists
          obtain ⟨R, hRP⟩ := hR
          have hRm : MeasurableSet {x | e (F x) < R} := measurableSet_lt hcode measurable_const
          refine ⟨fun x => e (F x), Osc N (δ / 2) ∩ Z ∩ {x | e (F x) < R}, Osc N δ, R, hcode,
            ((hOscM _ _).inter hZm).inter hRm, hOscM _ _, ?_, fun x hx => hx.2, ?_, ?_⟩
          · rw [Set.compl_inter, Set.compl_inter]
            calc _ ≤ P (Osc N (δ / 2))ᶜ + P Zᶜ + P {x | e (F x) < R}ᶜ :=
                  (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
              _ ≤ (2⁻¹ : ENNReal) ^ k / 2 + 0 + (2⁻¹ : ENNReal) ^ k / 2 := by
                  rw [hZ0]; gcongr
              _ = _ := by rw [add_zero, ENNReal.add_halves]
          · have hfin : ∀ m : Fin R, ∀ᶠ n in atTop, (1 - (2⁻¹ : ENNReal) ^ k) *
                P (Osc N (δ / 2) ∩ Z ∩ {x | e (F x) < R} ∩ (fun x => e (F x)) ⁻¹' {(m : ℕ)}) ≤
                Pn n (Osc N δ ∩ (fun x => e (F x)) ⁻¹' {(m : ℕ)}) := by
              intro m
              obtain ⟨A, hA⟩ : ∃ A, A = Osc N (δ / 2) ∩ Z ∩ {x | e (F x) < R} ∩
                (fun x => e (F x)) ⁻¹' {(m : ℕ)} := ⟨_, rfl⟩
              rw [← hA]
              by_cases hA0 : P A = 0
              · rw [hA0]; simp
              obtain ⟨x0, hx0⟩ : A.Nonempty := nonempty_of_measure_ne_zero hA0
              have hx0F : e (F x0) = m := by rw [hA] at hx0; exact hx0.2
              obtain ⟨c, hc⟩ : ∃ c, c = F x0 := ⟨_, rfl⟩
              rw [← hc] at hx0F
              have hPAtop : P A ≠ ⊤ := measure_ne_top _ _
              obtain ⟨η, hη⟩ : ∃ η : ENNReal, η = (2⁻¹ : ENNReal) ^ k * P A / 2 := ⟨_, rfl⟩
              have hη0 : η ≠ 0 := by
                rw [hη]; exact (ENNReal.div_pos (mul_ne_zero hε0 hA0) (by simp)).ne'
              have hηtop : η ≠ ⊤ := by
                rw [hη]; exact ENNReal.div_ne_top (ENNReal.mul_ne_top hεtop hPAtop) (by simp)
              obtain ⟨r, hr0, hr⟩ := htight K (δ / 4) η.toReal (by linarith)
                (ENNReal.toReal_pos hη0 hηtop)
              rw [ENNReal.ofReal_toReal hηtop] at hr
              have hbad := hr (N * r) (Nat.le_mul_of_pos_left _ hN0)
              have hrr : (0 : ℝ) < r := by exact_mod_cast hr0
              have hLr : (0 : ℝ) < ((N * r : ℕ) : ℝ) := by push_cast; positivity
              have hcoord : ∀ a i : ℕ, a + 1 = (i + 1) * r →
                  ((a : ℝ) + 1) / ((N * r : ℕ) : ℝ) = ((i : ℝ) + 1) / N := by
                intro a i h
                have h' : ((a : ℝ) + 1) = ((i : ℝ) + 1) * r := by exact_mod_cast h
                rw [h']; push_cast
                field_simp
              obtain ⟨O, hO⟩ : ∃ O : Set (Fin (N * r * K) → Fin J → ℝ), O =
                  (⋂ a : Fin (N * r * K), ⋂ i : Fin (N * K), ⋂ j : Fin J,
                    ⋂ (_ : (a : ℕ) + 1 = ((i : ℕ) + 1) * r),
                    {v | (c i j : ℝ) * δ < v a j ∧ v a j < ((c i j : ℝ) + 1) * δ}) ∩
                  (⋂ l : Fin (N * r * K), ⋂ a : Fin (N * r * K), ⋂ j : Fin J,
                    ⋂ (_ : (a : ℕ) + 1 = ((l : ℕ) / r + 1) * r),
                    {v | |v l j - v a j| < 3 * δ / 4}) := ⟨_, rfl⟩
              have hOo : IsOpen O := by
                rw [hO]
                have hcc : ∀ (a : Fin (N * r * K)) (j : Fin J),
                    Continuous (fun v : Fin (N * r * K) → Fin J → ℝ => v a j) := by
                  intro a j; fun_prop
                refine IsOpen.inter ?_ ?_
                · refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun i =>
                    isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => ?_
                  exact (isOpen_lt continuous_const (hcc a j)).inter (isOpen_lt (hcc a j) continuous_const)
                · refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun i =>
                    isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => ?_
                  exact isOpen_lt (((hcc a j).sub (hcc i j)).abs) continuous_const
              have hsub1 : A ⊆ {x | (fun (i : Fin (N * r * K)) (j : Fin J) =>
                  x.1 ((((i : ℕ) : ℝ) + 1) / ((N * r : ℕ) : ℝ)) j) ∈ O} := by
                intro x hx
                rw [hA] at hx
                obtain ⟨⟨⟨hx1, hx2⟩, hx3⟩, hx4⟩ := hx
                have hFx : F x = c := he (by rw [hx0F]; exact hx4)
                simp only [Set.mem_setOf_eq, hO, Set.mem_inter_iff, Set.mem_iInter]
                constructor
                · intro a i j hai
                  rw [hcoord a i hai, ← hFx, hF]
                  have hne : x.1 ((((i : ℕ) : ℝ) + 1) / N) j ≠
                      (⌊x.1 ((((i : ℕ) : ℝ) + 1) / N) j / δ⌋ : ℤ) * δ := by
                    rw [hZ] at hx2
                    simp only [Set.mem_iInter] at hx2
                    exact hx2 i j _
                  have h1 := Int.floor_le (x.1 ((((i : ℕ) : ℝ) + 1) / N) j / δ)
                  have h2 := Int.lt_floor_add_one (x.1 ((((i : ℕ) : ℝ) + 1) / N) j / δ)
                  rw [le_div_iff₀ hδ0] at h1
                  rw [div_lt_iff₀ hδ0] at h2
                  exact ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩
                · intro l a j hla
                  rw [hcoord a _ hla]
                  have hlt : (l : ℕ) / r < N * K := by
                    rw [Nat.div_lt_iff_lt_mul hr0]
                    have := l.2
                    calc (l : ℕ) < N * r * K := this
                      _ = N * K * r := by ring
                  have h := (hOsc _ _ _).1 hx1 ((l : ℕ) / r) hlt
                    ((((l : ℕ) : ℝ) + 1) / ((N * r : ℕ) : ℝ)) ?_ j
                  · linarith
                  · have e1 : (l : ℕ) / r * r ≤ l := Nat.div_mul_le_self _ _
                    have e2 : (l : ℕ) + 1 ≤ ((l : ℕ) / r + 1) * r := by
                      have := Nat.lt_div_mul_add (a := (l : ℕ)) hr0
                      rw [add_mul, one_mul]; omega
                    have e1' : (((l : ℕ) / r : ℕ) : ℝ) * r ≤ (l : ℕ) := by exact_mod_cast e1
                    have e2' : ((l : ℕ) : ℝ) + 1 ≤ ((((l : ℕ) / r : ℕ) : ℝ) + 1) * r := by
                      exact_mod_cast e2
                    push_cast
                    constructor
                    · rw [div_le_div_iff₀ hNr (by positivity)]
                      nlinarith
                    · rw [div_le_div_iff₀ (by positivity) hNr]
                      nlinarith
              have hsub2 : {x : {x : ℝ → Fin J → ℝ // ContinuousOn x (Set.Ici 0)} |
                  (fun (i : Fin (N * r * K)) (j : Fin J) =>
                  x.1 ((((i : ℕ) : ℝ) + 1) / ((N * r : ℕ) : ℝ)) j) ∈ O} ⊆
                  (Osc N δ ∩ (fun x => e (F x)) ⁻¹' {(m : ℕ)}) ∪
                  {x | ∃ l < N * r * K, ∃ t ∈ Set.Icc ((l : ℝ) / ((N * r : ℕ) : ℝ))
                    (((l : ℝ) + 1) / ((N * r : ℕ) : ℝ)), ∃ j,
                    δ / 4 < |x.1 t j - x.1 (((l : ℝ) + 1) / ((N * r : ℕ) : ℝ)) j|} := by
                intro x hx
                by_cases hb : x ∈ {x : {x : ℝ → Fin J → ℝ // ContinuousOn x (Set.Ici 0)} |
                  ∃ l < N * r * K, ∃ t ∈ Set.Icc ((l : ℝ) / ((N * r : ℕ) : ℝ))
                    (((l : ℝ) + 1) / ((N * r : ℕ) : ℝ)), ∃ j,
                    δ / 4 < |x.1 t j - x.1 (((l : ℝ) + 1) / ((N * r : ℕ) : ℝ)) j|}
                · exact Or.inr hb
                left
                simp only [Set.mem_setOf_eq, not_exists, not_and, not_lt] at hb
                simp only [Set.mem_setOf_eq, hO, Set.mem_inter_iff, Set.mem_iInter] at hx
                obtain ⟨hx1, hx2⟩ := hx
                have hidx : ∀ i < N * K, ∃ a : Fin (N * r * K), (a : ℕ) + 1 = (i + 1) * r := by
                  intro i hi
                  have h1 : (i + 1) * r ≤ N * K * r := Nat.mul_le_mul_right _ hi
                  have h2 : 0 < (i + 1) * r := by positivity
                  have h3 : N * K * r = N * r * K := by ring
                  exact ⟨⟨(i + 1) * r - 1, by omega⟩, by simp only; omega⟩
                constructor
                · rw [hOsc]
                  intro l hl t ht j
                  rcases eq_or_lt_of_le ht.2 with hte | htl
                  · rw [hte]; simp [hδ0.le]
                  have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
                  obtain ⟨f, hf⟩ : ∃ f, f = ⌊t * ((N * r : ℕ) : ℝ)⌋₊ := ⟨_, rfl⟩
                  have hf1 : (f : ℝ) ≤ t * ((N * r : ℕ) : ℝ) := by
                    rw [hf]; exact Nat.floor_le (by positivity)
                  have hf2 : t * ((N * r : ℕ) : ℝ) < (f : ℝ) + 1 := by
                    rw [hf]; exact Nat.lt_floor_add_one _
                  have ht1 : (l : ℝ) ≤ t * N := by
                    have := ht.1; rwa [div_le_iff₀ hNr] at this
                  have ht2 : t * N < (l : ℝ) + 1 := by rwa [lt_div_iff₀ hNr] at htl
                  have hfl1 : l * r ≤ f := by
                    have : ((l * r : ℕ) : ℝ) < ((f + 1 : ℕ) : ℝ) := by
                      push_cast at hf2 ⊢
                      nlinarith
                    have : l * r < f + 1 := by exact_mod_cast this
                    omega
                  have hfl2 : f < (l + 1) * r := by
                    have : ((f : ℕ) : ℝ) < (((l + 1) * r : ℕ) : ℝ) := by
                      push_cast at hf1 ⊢
                      nlinarith
                    exact_mod_cast this
                  have hfr : f / r = l := by
                    rw [Nat.div_eq_iff hr0]
                    rw [add_mul, one_mul] at hfl2
                    constructor <;> omega
                  have hfM : f < N * r * K := by
                    have h1 : (l + 1) * r ≤ N * K * r := Nat.mul_le_mul_right _ hl
                    have h3 : N * K * r = N * r * K := by ring
                    omega
                  obtain ⟨a, ha⟩ := hidx l hl
                  have g1 := hb f hfM t ⟨by rw [div_le_iff₀ hLr]; exact hf1,
                    by rw [le_div_iff₀ hLr]; exact hf2.le⟩ j
                  have g2 := hx2 ⟨f, hfM⟩ a j (by simp only [hfr]; exact ha)
                  rw [hcoord a l ha] at g2
                  simp only at g2
                  rw [abs_le] at g1 ⊢
                  rw [abs_lt] at g2
                  constructor <;> linarith [g1.1, g1.2, g2.1, g2.2]
                · have hFx : F x = c := by
                    funext i j
                    obtain ⟨a, ha⟩ := hidx i i.2
                    have g := hx1 a i j ha
                    rw [hcoord a i ha] at g
                    rw [hF, Int.floor_eq_iff, le_div_iff₀ hδ0, div_lt_iff₀ hδ0]
                    exact ⟨g.1.le, g.2⟩
                  simp only [Set.mem_preimage, Set.mem_singleton_iff, hFx, hx0F]
              have hev2 := hfidi (N * r) (N * r * K) (Nat.mul_pos hN0 hr0) O hOo (P A - η)
                (lt_of_lt_of_le (ENNReal.sub_lt_self hPAtop hA0 hη0) (measure_mono hsub1))
              filter_upwards [hev2, hbad] with n h1 h2
              have h3 : P A - η ≤ Pn n (Osc N δ ∩ (fun x => e (F x)) ⁻¹' {(m : ℕ)}) + η :=
                h1.trans ((measure_mono hsub2).trans ((measure_union_le _ _).trans (by gcongr)))
              have h4 : P A ≤ Pn n (Osc N δ ∩ (fun x => e (F x)) ⁻¹' {(m : ℕ)}) +
                  (2⁻¹ : ENNReal) ^ k * P A := by
                calc P A ≤ Pn n (Osc N δ ∩ (fun x => e (F x)) ⁻¹' {(m : ℕ)}) + η + η :=
                      tsub_le_iff_right.1 h3
                  _ = _ := by rw [add_assoc, hη, ENNReal.add_halves]
              rw [ENNReal.sub_mul (fun _ _ => hPAtop), one_mul]
              exact tsub_le_iff_right.2 h4
            filter_upwards [eventually_all.2 hfin] with n hn m hm
            exact hn ⟨m, hm⟩
          · intro x hx y hy hxy t ht j
            have hFxy : F x = F y := he hxy
            obtain ⟨l, hl⟩ : ∃ l, l = ⌊t * N⌋₊ := ⟨_, rfl⟩
            have ht0 := ht.1
            have hl1 : (l : ℝ) ≤ t * N := by rw [hl]; exact Nat.floor_le (by positivity)
            have hl2 : t * N < (l : ℝ) + 1 := by rw [hl]; exact Nat.lt_floor_add_one _
            have hlK : l < N * K := by
              have : (l : ℝ) < ((N * K : ℕ) : ℝ) := by
                rw [hK]; push_cast
                nlinarith [ht.2]
              exact_mod_cast this
            have htI : t ∈ Set.Icc ((l : ℝ) / N) (((l : ℝ) + 1) / N) :=
              ⟨by rw [div_le_iff₀ hNr]; exact hl1, by rw [le_div_iff₀ hNr]; exact hl2.le⟩
            have g1 := (hOsc _ _ _).1 hx.1.1 l hlK t htI j
            have g2 := (hOsc _ _ _).1 hy l hlK t htI j
            have g3 : |x.1 (((l : ℝ) + 1) / N) j - y.1 (((l : ℝ) + 1) / N) j| ≤ δ := by
              have h := congrFun (congrFun hFxy ⟨l, hlK⟩) j
              rw [hF, hF] at h
              have h' := Int.abs_sub_lt_one_of_floor_eq_floor h
              simp only at h'
              rw [← sub_div, abs_div, abs_of_pos hδ0, div_lt_one hδ0] at h'
              exact h'.le
            have h4 : 4 * δ = (1 / 2) ^ k := by rw [hδ]; ring
            rw [abs_le] at g1 g2 g3 ⊢
            constructor <;> linarith [g1.1, g1.2, g2.1, g2.2, g3.1, g3.2]
        have lemG2 {J : ℕ} {Ω : Type u_1} {Ω' : Type u_2} [MeasurableSpace Ω] [MeasurableSpace Ω']
            (Pr : Measure Ω) [IsProbabilityMeasure Pr] (Pr' : Measure Ω') [IsProbabilityMeasure Pr']
            (X : ℕ → Ω → ℝ → Fin J → ℝ) (Z : Ω' → ℝ → Fin J → ℝ)
            (hXm : ∀ n t j, Measurable (fun ω => X n ω t j)) (hZm : ∀ t j, Measurable (fun ω => Z ω t j))
            (hXc : ∀ n ω, ContinuousOn (X n ω) (Set.Ici 0))
            (hZc : ∀ᵐ ω ∂Pr', ContinuousOn (Z ω) (Set.Ici 0))
            (hatom : ∀ t : ℝ, 0 < t → ∀ (j : Fin J) (c : ℝ), Pr' {ω | Z ω t j = c} = 0)
            (htight : ∀ (K : ℕ) (δ ε : ℝ), 0 < δ → 0 < ε → ∃ L0 : ℕ, 0 < L0 ∧ ∀ L ≥ L0,
              ∀ᶠ n : ℕ in atTop,
              Pr {ω | ∃ l < L * K, ∃ t ∈ Set.Icc ((l : ℝ) / L) (((l : ℝ) + 1) / L), ∃ j,
                δ < |X n ω t j - X n ω (((l : ℝ) + 1) / L) j|} ≤ ENNReal.ofReal ε)
            (hfidi : ∀ (L M : ℕ), 0 < L →
              TendstoInDistribution (fun (n : ℕ) ω (i : Fin M) (j : Fin J) =>
                  X n ω ((((i : ℕ) : ℝ) + 1) / L) j)
                atTop (fun ω' (i : Fin M) (j : Fin J) => Z ω' ((((i : ℕ) : ℝ) + 1) / L) j)
                (fun _ => Pr) Pr') :
            CouplingConverges UocTendsto Pr X Pr' Z := by
          classical
          have hev : ∀ (t : ℝ) (j : Fin J), Measurable
              (fun x : {x : ℝ → Fin J → ℝ // ContinuousOn x (Set.Ici 0)} => x.1 t j) := fun t j =>
            (measurable_pi_apply j).comp ((measurable_pi_apply t).comp measurable_subtype_coe)
          have hXM : ∀ n, Measurable (X n) := fun n =>
            measurable_pi_iff.2 fun t => measurable_pi_iff.2 fun j => hXm n t j
          have hZM : Measurable Z :=
            measurable_pi_iff.2 fun t => measurable_pi_iff.2 fun j => hZm t j
          have hfM : ∀ n, Measurable (fun ω => (⟨X n ω, hXc n ω⟩ :
              {x : ℝ → Fin J → ℝ // ContinuousOn x (Set.Ici 0)})) := fun n => (hXM n).subtype_mk
          -- the modification of `Z`
          obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null
            (show Pr' {ω | ¬ ContinuousOn (Z ω) (Set.Ici 0)} = 0 from hZc)
          have hcz : ∀ ω, ContinuousOn (if ω ∈ N then (fun _ _ => (0 : ℝ)) else Z ω : ℝ → Fin J → ℝ)
              (Set.Ici 0) := by
            intro ω
            by_cases h : ω ∈ N
            · rw [if_pos h]; exact continuousOn_const
            · rw [if_neg h]
              by_contra h'
              exact h (hNsub h')
          obtain ⟨Zt, hZt⟩ : ∃ Zt : Ω' → {x : ℝ → Fin J → ℝ // ContinuousOn x (Set.Ici 0)},
              ∀ ω, (Zt ω).1 = if ω ∈ N then (fun _ _ => (0 : ℝ)) else Z ω :=
            ⟨fun ω => ⟨_, hcz ω⟩, fun ω => rfl⟩
          have hZtM : Measurable Zt := by
            have h1 : Measurable (fun ω => (Zt ω).1) := by
              simp only [hZt]
              exact Measurable.ite hNm measurable_const hZM
            exact measurable_comap_iff.2 h1
          have hae : ∀ᵐ ω ∂Pr', (Zt ω).1 = Z ω := by
            have : ∀ᵐ ω ∂Pr', ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
            filter_upwards [this] with ω hω
            rw [hZt, if_neg hω]
          have hP : IsProbabilityMeasure (Pr'.map Zt) := Measure.isProbabilityMeasure_map hZtM.aemeasurable
          have hPn : ∀ n, IsProbabilityMeasure (Pr.map (fun ω => (⟨X n ω, hXc n ω⟩ :
              {x : ℝ → Fin J → ℝ // ContinuousOn x (Set.Ici 0)}))) := fun n =>
            Measure.isProbabilityMeasure_map (hfM n).aemeasurable
          have hatom' : ∀ t : ℝ, 0 < t → ∀ (j : Fin J) (c : ℝ), (Pr'.map Zt) {x | x.1 t j = c} = 0 := by
            intro t ht j c
            have hms : MeasurableSet {x : {x : ℝ → Fin J → ℝ // ContinuousOn x (Set.Ici 0)} | x.1 t j = c} :=
              (hev t j) (measurableSet_singleton c)
            rw [Measure.map_apply hZtM hms]
            rw [← hatom t ht j c]
            apply measure_congr
            filter_upwards [hae] with ω hω
            apply propext
            show (Zt ω).1 t j = c ↔ Z ω t j = c
            rw [hω]
          have htight' : ∀ (K : ℕ) (δ ε : ℝ), 0 < δ → 0 < ε → ∃ L0 : ℕ, 0 < L0 ∧ ∀ L ≥ L0,
              ∀ᶠ n : ℕ in atTop,
              (Pr.map (fun ω => (⟨X n ω, hXc n ω⟩ :
                {x : ℝ → Fin J → ℝ // ContinuousOn x (Set.Ici 0)})))
                {x | ∃ l < L * K, ∃ t ∈ Set.Icc ((l : ℝ) / L) (((l : ℝ) + 1) / L), ∃ j,
                δ < |x.1 t j - x.1 (((l : ℝ) + 1) / L) j|} ≤ ENNReal.ofReal ε := by
            intro K δ ε hδ hε
            obtain ⟨L0, hL0, h⟩ := htight K δ ε hδ hε
            refine ⟨L0, hL0, fun L hL => ?_⟩
            have hLp : (0 : ℝ) < L := by exact_mod_cast lt_of_lt_of_le hL0 hL
            have hmeas : MeasurableSet {x : {x : ℝ → Fin J → ℝ // ContinuousOn x (Set.Ici 0)} |
                ∃ l < L * K, ∃ t ∈ Set.Icc ((l : ℝ) / L) (((l : ℝ) + 1) / L), ∃ j,
                δ < |x.1 t j - x.1 (((l : ℝ) + 1) / L) j|} := by
              have heq : {x : {x : ℝ → Fin J → ℝ // ContinuousOn x (Set.Ici 0)} |
                ∃ l < L * K, ∃ t ∈ Set.Icc ((l : ℝ) / L) (((l : ℝ) + 1) / L), ∃ j,
                δ < |x.1 t j - x.1 (((l : ℝ) + 1) / L) j|} =
                ⋃ (l : ℕ) (_ : l < L * K) (q : ℚ) (j : Fin J),
                  {x : {x : ℝ → Fin J → ℝ // ContinuousOn x (Set.Ici 0)} |
                    δ < |x.1 ((l : ℝ) / L + max 0 (min 1 (q : ℝ)) / L) j
                      - x.1 (((l : ℝ) + 1) / L) j|} := by
                ext x
                simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
                constructor
                · rintro ⟨l, hl, t, ⟨ht1, ht2⟩, j, hd⟩
                  have hc : Continuous (fun s : ℝ => x.1 ((l : ℝ) / L + max 0 (min 1 s) / L)) := by
                    apply x.2.comp_continuous (by fun_prop)
                    intro s
                    have : 0 ≤ max 0 (min 1 s) := le_max_left _ _
                    show (0 : ℝ) ≤ _
                    positivity
                  have hg : Continuous (fun s : ℝ => |x.1 ((l : ℝ) / L + max 0 (min 1 s) / L) j
                      - x.1 (((l : ℝ) + 1) / L) j|) :=
                    (((continuous_apply j).comp hc).sub continuous_const).abs
                  have ho : IsOpen {s : ℝ | δ < |x.1 ((l : ℝ) / L + max 0 (min 1 s) / L) j
                      - x.1 (((l : ℝ) + 1) / L) j|} := isOpen_lt continuous_const hg
                  have hne : {s : ℝ | δ < |x.1 ((l : ℝ) / L + max 0 (min 1 s) / L) j
                      - x.1 (((l : ℝ) + 1) / L) j|}.Nonempty := by
                    refine ⟨t * L - l, ?_⟩
                    rw [div_le_iff₀ hLp] at ht1
                    rw [le_div_iff₀ hLp] at ht2
                    have h1 : max 0 (min 1 (t * L - l)) = t * L - l := by
                      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
                    have h2 : (l : ℝ) / L + (t * L - l) / L = t := by
                      field_simp
                      ring
                    show δ < _
                    rw [h1, h2]
                    exact hd
                  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open ho hne
                  exact ⟨l, hl, q, j, hq⟩
                · rintro ⟨l, hl, q, j, hd⟩
                  refine ⟨l, hl, _, ⟨?_, ?_⟩, j, hd⟩
                  · have : 0 ≤ max 0 (min 1 (q : ℝ)) := le_max_left _ _
                    have : 0 ≤ max 0 (min 1 (q : ℝ)) / L := by positivity
                    linarith
                  · have : max 0 (min 1 (q : ℝ)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
                    rw [← add_div]
                    gcongr
              rw [heq]
              refine MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ =>
                MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun j => ?_
              exact measurableSet_lt measurable_const
                (((hev _ j).sub (hev _ j)).abs)
            filter_upwards [h L hL] with n hn
            rw [Measure.map_apply (hfM n) hmeas]
            exact hn
          have hfidi' : ∀ (L M : ℕ), 0 < L → ∀ O : Set (Fin M → Fin J → ℝ), IsOpen O → ∀ c : ENNReal,
              c < (Pr'.map Zt)
                {x | (fun (i : Fin M) (j : Fin J) => x.1 ((((i : ℕ) : ℝ) + 1) / L) j) ∈ O} →
              ∀ᶠ n in atTop,
                c ≤ (Pr.map (fun ω => (⟨X n ω, hXc n ω⟩ :
                {x : ℝ → Fin J → ℝ // ContinuousOn x (Set.Ici 0)})))
                  {x | (fun (i : Fin M) (j : Fin J) => x.1 ((((i : ℕ) : ℝ) + 1) / L) j) ∈ O} := by
            intro L M hL O hO c hc
            have hpm : Measurable (fun (x : {x : ℝ → Fin J → ℝ // ContinuousOn x (Set.Ici 0)})
                (i : Fin M) (j : Fin J) => x.1 ((((i : ℕ) : ℝ) + 1) / L) j) :=
              measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => hev _ j
            have hms : MeasurableSet {x : {x : ℝ → Fin J → ℝ // ContinuousOn x (Set.Ici 0)} | 
                (fun (i : Fin M) (j : Fin J) => x.1 ((((i : ℕ) : ℝ) + 1) / L) j) ∈ O} :=
              hpm hO.measurableSet
            have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hfidi L M hL).tendsto hO
            have hZ1 : (Pr'.map Zt)
                {x | (fun (i : Fin M) (j : Fin J) => x.1 ((((i : ℕ) : ℝ) + 1) / L) j) ∈ O} =
                (Pr'.map (fun ω' (i : Fin M) (j : Fin J) => Z ω' ((((i : ℕ) : ℝ) + 1) / L) j)) O := by
              rw [Measure.map_apply hZtM hms,
                Measure.map_apply_of_aemeasurable (hfidi L M hL).aemeasurable_limit hO.measurableSet]
              apply measure_congr
              filter_upwards [hae] with ω hω
              apply propext
              show (fun (i : Fin M) (j : Fin J) => (Zt ω).1 ((((i : ℕ) : ℝ) + 1) / L) j) ∈ O ↔
                (fun (i : Fin M) (j : Fin J) => Z ω ((((i : ℕ) : ℝ) + 1) / L) j) ∈ O
              rw [hω]
            rw [hZ1] at hc
            have hev' := Filter.eventually_lt_of_lt_liminf (lt_of_lt_of_le hc hlim)
            filter_upwards [hev'] with n hn
            refine hn.le.trans (le_of_eq ?_)
            change (Pr.map (fun ω (i : Fin M) (j : Fin J) => X n ω ((((i : ℕ) : ℝ) + 1) / L) j)) O = _
            rw [Measure.map_apply (hfM n) hms]
            exact Measure.map_apply_of_aemeasurable ((hfidi L M hL).forall_aemeasurable n)
              hO.measurableSet
          obtain ⟨Ω₀, mΩ₀, Q, Y, Y', hQ, hY, hY', hYl, hYl', hcl⟩ := lemA (Pr'.map Zt)
            (fun n => Pr.map (fun ω => (⟨X n ω, hXc n ω⟩ :
                {x : ℝ → Fin J → ℝ // ContinuousOn x (Set.Ici 0)})))
            (fun k x y => ∀ t ∈ Set.Icc (0 : ℝ) k, ∀ j, |x.1 t j - y.1 t j| ≤ (1 / 2) ^ k)
            (fun k => lemG1 _ _ hatom' htight' hfidi' k)
          refine ⟨Ω₀, mΩ₀, Q, fun n ω => (Y n ω).1, fun ω => (Y' ω).1, hQ,
            fun n => measurable_subtype_coe.comp (hY n), measurable_subtype_coe.comp hY',
            Eventually.of_forall fun n => ?_, ?_, ?_⟩
          · have h1 := Measure.map_map (μ := Q) measurable_subtype_coe (hY n)
            rw [hYl n, Measure.map_map measurable_subtype_coe (hfM n)] at h1
            exact h1.symm
          · have h1 := Measure.map_map (μ := Q) measurable_subtype_coe hY'
            rw [hYl', Measure.map_map measurable_subtype_coe hZtM] at h1
            refine h1.symm.trans (Measure.map_congr ?_)
            filter_upwards [hae] with ω hω
            exact hω
          · filter_upwards [hcl] with ω hω
            intro T ε hε
            obtain ⟨K1, hK1⟩ := exists_nat_ge T
            obtain ⟨K2, hK2⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
            filter_upwards [hω (max K1 K2)] with n hn t ht
            obtain ⟨k, hk, hkc⟩ := hn
            have hk1 : (K1 : ℝ) ≤ k := by exact_mod_cast (le_max_left K1 K2).trans hk
            have hk2 : ((1 : ℝ) / 2) ^ k ≤ (1 / 2) ^ K2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) ((le_max_right K1 K2).trans hk)
            rw [pi_norm_lt_iff hε]
            intro j
            rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
            exact (hkc t ⟨ht.1, ht.2.trans (hK1.trans hk1)⟩ j).trans_lt (hk2.trans_lt hK2)
        have lemI {ι κ : Type} {Ω : Type u_1} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
            (X : ι → κ → Ω → ℝ) (hX : ∀ i j, Measurable (X i j))
            (h : iIndepFun (fun (q : ι × κ) => X q.1 q.2) Pr) :
            iIndepFun (fun i ω j => X i j ω) Pr := by
          have hpr : ∀ i j, IsProbabilityMeasure (Pr.map (X i j)) :=
            fun i j ↦ Measure.isProbabilityMeasure_map (hX i j).aemeasurable
          have h' : iIndepFun (fun (q : (_ : ι) × κ) => X q.1 q.2) Pr :=
            h.precomp (Equiv.sigmaEquivProd ι κ).injective
          have hrow : ∀ i, iIndepFun (fun j => X i j) Pr := fun i =>
            h.precomp (g := fun j => (i, j)) (fun a b hab => by simpa using hab)
          rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_lambda _ (hX i))]
          replace h' := (iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun (q : (_ : ι) × κ) => X q.1 q.2) (fun q => hX q.1 q.2)).1 h'
          have e : (fun ω i j => X i j ω) =
              (MeasurableEquiv.piCurry (fun (_ : ι) (_ : κ) => ℝ)) ∘ (fun ω (p : (_ : ι) × κ) => X p.1 p.2 ω) := by
            ext; simp [Sigma.curry]
          have hmm : Measurable (fun ω (p : (_ : ι) × κ) => X p.1 p.2 ω) :=
            measurable_pi_lambda _ (fun q => hX q.1 q.2)
          have hpi := Measure.infinitePi_map_piCurry (fun i j ↦ Pr.map (X i j))
          rw [e, ← Measure.map_map (by fun_prop) hmm, h']
          refine hpi.trans ?_
          congr 1
          funext i
          exact ((iIndepFun_iff_map_fun_eq_infinitePi_map (hX i)).1 (hrow i)).symm
        obtain ⟨hnn, hmeas, hind, hid, hmom⟩ := hI
        have hWW := hW
        obtain ⟨hWmeas, hWcont, hWinc⟩ := hW
        have hpos : ∀ j, 0 < u j ∧ 0 < d j := by
          intro j
          obtain ⟨hUL, hUm, hUv, hUp, hDL, hDm, hDv, hDp⟩ := hmom j
          constructor
          · by_contra hneg
            rw [not_lt] at hneg
            have h0 : Pr[fun ω => (I ω).up j 0] = 0 :=
              le_antisymm (hUm ▸ hneg) (integral_nonneg fun ω => (hnn ω j 0).1)
            have hae := (integral_eq_zero_iff_of_nonneg (fun ω => (hnn ω j 0).1)
              (hUL.integrable one_le_two)).1 h0
            have : variance (fun ω => (I ω).up j 0) Pr = 0 := by
              rw [variance_congr hae]; simp [variance]
            linarith
          · by_contra hneg
            rw [not_lt] at hneg
            have h0 : Pr[fun ω => (I ω).down j 0] = 0 :=
              le_antisymm (hDm ▸ hneg) (integral_nonneg fun ω => (hnn ω j 0).2)
            have hae := (integral_eq_zero_iff_of_nonneg (fun ω => (hnn ω j 0).2)
              (hDL.integrable one_le_two)).1 h0
            have : variance (fun ω => (I ω).down j 0) Pr = 0 := by
              rw [variance_congr hae]; simp [variance]
            linarith
        -- pairs
        have hpairInd : iIndepFun (fun (q : Fin J × ℕ) ω (b : Bool) =>
            if b then (I ω).up q.1 q.2 else (I ω).down q.1 q.2) Pr := by
          refine lemI (ι := Fin J × ℕ) (κ := Bool) Pr (fun q b ω =>
            if b then (I ω).up q.1 q.2 else (I ω).down q.1 q.2) ?_ ?_
          · rintro ⟨j, k⟩ b
            cases b
            · simpa using (hmeas j k).2
            · simpa using (hmeas j k).1
          · exact hind.precomp (g := fun (q : (Fin J × ℕ) × Bool) => (q.1.1, q.1.2, q.2)) (by
              rintro ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩ h
              simp only [Prod.mk.injEq] at h
              simp [h.1, h.2.1, h.2.2])
        have hUD : ∀ j k, IndepFun (fun ω => (I ω).up j k) (fun ω => (I ω).down j k) Pr := by
          intro j k
          have := hind.indepFun (i := (j, k, true)) (j := (j, k, false)) (by simp)
          simpa using this
        have hpairId : ∀ j k, IdentDistrib (fun ω => ((I ω).up j k, (I ω).down j k))
            (fun ω => ((I ω).up j 0, (I ω).down j 0)) Pr Pr := fun j k =>
          IdentDistrib.prodMk (hid j k).1 (hid j k).2 (hUD j k) (hUD j 0)
        set p : Fin J → ℝ := fun j => 1 - upFraction u d j with hp
        have hpe : ∀ j, p j = d j / (u j + d j) := by
          intro j
          have := hpos j
          have h2 : u j + d j ≠ 0 := by linarith
          simp only [hp, upFraction]
          field_simp
          ring
        set lam : Fin J → ℝ := fun j => cycleRate u d j with hlamdef
        have hlame : ∀ j, lam j = 1 / (u j + d j) := by
          intro j; simp only [hlamdef, cycleRate]; rw [add_comm]
        have hlam : ∀ j, 0 < lam j := by
          intro j; rw [hlame]; have := hpos j; exact one_div_pos.2 (by linarith)
        have hp0 : ∀ j, 0 ≤ p j := by
          intro j; rw [hpe]; have := hpos j; exact div_nonneg this.2.le (by linarith)
        have hp1 : ∀ j, p j ≤ 1 := by
          intro j; rw [hpe]; have := hpos j
          rw [div_le_one (by linarith)]; linarith
        set ξ : Fin J → ℕ → Ω → ℝ := fun j k ω =>
          (I ω).down j k - p j * ((I ω).up j k + (I ω).down j k) with hξ
        have hξm : ∀ j k, Measurable (ξ j k) := fun j k =>
          (hmeas j k).2.sub (((hmeas j k).1.add (hmeas j k).2).const_mul _)
        have hξind : iIndepFun (fun (q : Fin J × ℕ) => ξ q.1 q.2) Pr := by
          have := hpairInd.comp (fun (q : Fin J × ℕ) (v : Bool → ℝ) =>
            v false - p q.1 * (v true + v false)) (fun q => by fun_prop)
          simpa [Function.comp_def, hξ] using this
        have hξid : ∀ j k, IdentDistrib (ξ j k) (ξ j 0) Pr Pr := fun j k =>
          (hpairId j k).comp (u := fun x : ℝ × ℝ => x.2 - p j * (x.1 + x.2)) (by fun_prop)
        have hξL2 : ∀ j, MemLp (ξ j 0) 2 Pr := by
          intro j
          obtain ⟨hUL, hUm, hUv, hUp, hDL, hDm, hDv, hDp⟩ := hmom j
          exact hDL.sub ((hUL.add hDL).const_mul _)
        have hξ0 : ∀ j, ∫ ω, ξ j 0 ω ∂Pr = 0 := by
          intro j
          obtain ⟨hUL, hUm, hUv, hUp, hDL, hDm, hDv, hDp⟩ := hmom j
          have iU := hUL.integrable one_le_two
          have iD := hDL.integrable one_le_two
          have e : ∫ ω, ξ j 0 ω ∂Pr = d j - p j * (u j + d j) := by
            have e1 : ∫ ω, ξ j 0 ω ∂Pr = ∫ ω, (1 - p j) * (I ω).down j 0 - p j * (I ω).up j 0 ∂Pr := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
              simp only [hξ]; ring
            rw [e1, integral_sub (iD.const_mul _) (iU.const_mul _), integral_const_mul, integral_const_mul]
            rw [show ∫ ω, (I ω).down j 0 ∂Pr = d j from hDm, show ∫ ω, (I ω).up j 0 ∂Pr = u j from hUm]
            ring
          rw [e, hpe]
          have := hpos j
          have h2 : u j + d j ≠ 0 := by linarith
          field_simp
          ring
        set s2 : Fin J → ℝ := fun j => (1 - p j) ^ 2 * varD j + p j ^ 2 * varU j with hs2def
        have hs : ∀ j, variance (ξ j 0) Pr = s2 j := by
          intro j
          obtain ⟨hUL, hUm, hUv, hUp, hDL, hDm, hDv, hDp⟩ := hmom j
          have e : ξ j 0 = (fun ω => (1 - p j) * (I ω).down j 0) + (fun ω => (- p j) * (I ω).up j 0) := by
            funext ω; simp only [hξ, Pi.add_apply]; ring
          have hi : IndepFun (fun ω => (1 - p j) * (I ω).down j 0) (fun ω => (- p j) * (I ω).up j 0) Pr :=
            (hUD j 0).symm.comp (φ := fun x : ℝ => (1 - p j) * x) (ψ := fun x : ℝ => (- p j) * x)
              (by fun_prop) (by fun_prop)
          rw [e, hi.variance_add (hDL.const_mul _) (hUL.const_mul _), variance_const_mul,
            variance_const_mul, hUv, hDv]
          simp only [hs2def]
          ring
        have hs2 : ∀ j, 0 < s2 j := by
          intro j
          obtain ⟨hUL, hUm, hUv, hUp, hDL, hDm, hDv, hDp⟩ := hmom j
          have h1 : 0 < 1 - p j := by
            rw [hpe]; have := hpos j
            rw [sub_pos, div_lt_one (by linarith)]; linarith
          have : 0 < (1 - p j) ^ 2 * varD j := by positivity
          have h3 : 0 ≤ p j ^ 2 * varU j := by positivity
          simp only [hs2def]; linarith
        have hdv : ∀ j, downVarConst u d varU varD j = lam j * s2 j := by
          intro j
          have e : p j = lam j * d j := by rw [hpe, hlame]; ring
          simp only [downVarConst, hs2def, e]
          ring
        have hσ : ∀ j, 0 < downVarConst u d varU varD j := fun j => by
          rw [hdv]; exact mul_pos (hlam j) (hs2 j)
        -- increments of D
        have hdowndef : ∀ ω j x, (I ω).downTime j x = volume.real (Set.Icc 0 x ∩ {s : ℝ | ∃ l : ℕ,
                  (∑ k ∈ Finset.range l, ((I ω).up j k + (I ω).down j k)) + (I ω).up j l ≤ s ∧
                    s < ∑ k ∈ Finset.range (l + 1), ((I ω).up j k + (I ω).down j k)}) :=
          fun ω j x => rfl
        have hdownLip : ∀ ω j x y, x ≤ y → (I ω).downTime j x ≤ (I ω).downTime j y ∧
            (I ω).downTime j y ≤ (I ω).downTime j x + (y - x) := by
          intro ω j x y hxy
          simp only [Interruptions.downTime]
          constructor
          · refine measureReal_mono ?_ ?_
            · exact Set.inter_subset_inter_left _ (Set.Icc_subset_Icc_right hxy)
            · exact ((measure_mono Set.inter_subset_left).trans_lt (by simp)).ne
          · have hsub : Set.Icc 0 y ∩ {s | (I ω).IsDown j s} ⊆
                (Set.Icc 0 x ∩ {s | (I ω).IsDown j s}) ∪ Set.Ioc x y := by
              rintro s ⟨⟨h1, h2⟩, h3⟩
              by_cases hsx : s ≤ x
              · exact Or.inl ⟨⟨h1, hsx⟩, h3⟩
              · exact Or.inr ⟨not_le.1 hsx, h2⟩
            have h1 : volume.real (Set.Icc 0 y ∩ {s | (I ω).IsDown j s}) ≤ volume.real
                ((Set.Icc 0 x ∩ {s | (I ω).IsDown j s}) ∪ Set.Ioc x y) := by
              refine measureReal_mono hsub ?_
              refine ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)).ne
              · exact (measure_mono Set.inter_subset_left).trans_lt (by simp)
              · simp
            refine h1.trans ((measureReal_union_le _ _).trans ?_)
            have : volume.real (Set.Ioc x y) = y - x := by
              simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hxy)]
            rw [this]
        have hdownCont : ∀ ω j, Continuous ((I ω).downTime j) := by
          intro ω j
          have : LipschitzWith 1 ((I ω).downTime j) := by
            refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
            rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
            rcases le_total x y with h | h
            · have := hdownLip ω j x y h
              rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm, abs_of_nonneg] <;> linarith
            · have := hdownLip ω j y x h
              rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg] <;> linarith
          exact this.continuous
        have hdownMeas : ∀ j x, Measurable (fun ω => (I ω).downTime j x) := by
          intro j x
          have hset : MeasurableSet {q : Ω × ℝ | q.2 ∈ Set.Icc 0 x ∩ {s | (I q.1).IsDown j s}} := by
            have e : {q : Ω × ℝ | q.2 ∈ Set.Icc 0 x ∩ {s | (I q.1).IsDown j s}} =
                (Prod.snd ⁻¹' Set.Icc (0 : ℝ) x) ∩ ⋃ l : ℕ,
                  ({q : Ω × ℝ | (∑ k ∈ Finset.range l, ((I q.1).up j k + (I q.1).down j k))
                      + (I q.1).up j l ≤ q.2} ∩
                   {q : Ω × ℝ | q.2 < ∑ k ∈ Finset.range (l + 1), ((I q.1).up j k + (I q.1).down j k)}) := by
              ext q
              simp only [Interruptions.IsDown, Interruptions.cycleStart, Set.mem_ofPred_eq, Set.mem_inter_iff,
                Set.mem_preimage, Set.mem_iUnion]
            rw [e]
            have hS : ∀ l, Measurable (fun q : Ω × ℝ =>
                ∑ k ∈ Finset.range l, ((I q.1).up j k + (I q.1).down j k)) := fun l =>
              Finset.measurable_fun_sum _ fun k _ =>
                ((hmeas j k).1.comp measurable_fst).add ((hmeas j k).2.comp measurable_fst)
            refine (measurable_snd measurableSet_Icc).inter (MeasurableSet.iUnion fun l => ?_)
            exact (measurableSet_le ((hS l).add ((hmeas j l).1.comp measurable_fst)) measurable_snd).inter
              (measurableSet_lt measurable_snd (hS (l + 1)))
          have := measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hset
          exact this.ennreal_toReal
        set X : ℕ → Ω → ℝ → Fin J → ℝ := fun n ω => centredDown (I ω) (upFraction u d) n with hX
        have hXval : ∀ n ω t j, 0 ≤ t → X n ω t j =
            ((I ω).downTime j (n * t) - p j * (n * t)) / Real.sqrt n := by
          intro n ω t j ht
          simp only [hX, centredDown, not_lt.2 ht, if_false, hp]
          ring
        set Z : Ω' → ℝ → Fin J → ℝ := fun ω' t j =>
          if t < 0 then 0 else Real.sqrt (downVarConst u d varU varD j) * W ω' t j with hZ
        have hZval : ∀ ω t j, 0 ≤ t → Z ω t j = Real.sqrt (lam j * s2 j) * W ω t j := by
          intro ω t j ht
          simp only [hZ, not_lt.2 ht, if_false, hdv]
        -- per-station facts
        have hosc : ∀ j, ∀ (K : ℕ) (δ ε : ℝ), 0 < δ → 0 < ε →
            ∃ L0 : ℕ, 0 < L0 ∧ ∀ L ≥ L0, ∀ᶠ n : ℕ in atTop,
            Pr {ω | ∃ l < L * K, ∃ m : ℕ, ⌊lam j * n * ((l : ℝ) / L)⌋₊ ≤ m ∧
              m ≤ ⌊lam j * n * (((l : ℝ) + 1) / L)⌋₊ ∧
              δ * Real.sqrt n < |∑ k ∈ Finset.range m, ξ j k ω
                - ∑ k ∈ Finset.range ⌊lam j * n * ((l : ℝ) / L)⌋₊, ξ j k ω|} ≤ ENNReal.ofReal ε := by
          intro j K δ ε hδ hε
          refine lemC Pr (ξ j) (hξm j) ?_ (hξid j) (hξL2 j) (hξ0 j) (s2 j) (hs j) (hs2 j) (lam j) (hlam j)
            K δ ε hδ hε
          exact hξind.precomp (g := fun k : ℕ => (j, k)) (fun a b h => by simpa using h)
        have hren : ∀ j, ∀ K η ε : ℝ, 0 < η → 0 < ε → ∀ᶠ n : ℕ in atTop,
            Pr {ω | ¬ ∀ t ∈ Set.Icc (0 : ℝ) K, ∃ m : ℕ, |(m : ℝ) - lam j * n * t| ≤ η * n ∧
              |X n ω t j - (∑ k ∈ Finset.range m, ξ j k ω) / Real.sqrt n| ≤ η} ≤ ENNReal.ofReal ε := by
          intro j K η ε hη hε
          obtain ⟨η', hη', hB⟩ := lemB (p j) (lam j) (hp0 j) (hp1 j) (hlam j) K η hη
          obtain ⟨hUL, hUm, hUv, hUp, hDL, hDm, hDv, hDp⟩ := hmom j
          have hVind : iIndepFun (fun k ω => (I ω).up j k + (I ω).down j k) Pr := by
            have := (hpairInd.precomp (g := fun k : ℕ => (j, k)) (fun a b h => by simpa using h)).comp
              (fun _ (v : Bool → ℝ) => v true + v false) (fun q => by fun_prop)
            simpa [Function.comp_def] using this
          obtain ⟨N, hN⟩ := lemH Pr (fun k ω => (I ω).up j k + (I ω).down j k)
            (fun k => (hmeas j k).1.add (hmeas j k).2)
            (fun k ω => add_nonneg (hnn ω j k).1 (hnn ω j k).2) hVind
            (fun k => (hpairId j k).comp (u := fun x : ℝ × ℝ => x.1 + x.2) (by fun_prop))
            (hUL.add hDL) (1 / lam j) (by
              rw [integral_add (hUL.integrable one_le_two) (hDL.integrable one_le_two), hUm, hDm, hlame]
              simp) η' ε hη' hε
          obtain ⟨n0, hn0⟩ := hB N
          filter_upwards [eventually_ge_atTop n0] with n hn
          refine le_trans (measure_mono ?_) hN
          intro ω hω hgood
          refine hω ?_
          intro t ht
          obtain ⟨m, hm1, hm2⟩ := hn0 n hn (fun k => (I ω).up j k) (fun k => (I ω).down j k)
            (fun k => (hnn ω j k).1) (fun k => (hnn ω j k).2) hgood.1 hgood.2 t ht
          refine ⟨m, hm1, ?_⟩
          rw [hXval n ω t j ht.1]
          exact hm2
        have hF := fun j => lemF Pr (ξ j) (lam j) (hlam j) (hosc j) (fun n ω t => X n ω t j) (hren j)
        have hXm : ∀ n t j, Measurable (fun ω => X n ω t j) := by
          intro n t j
          by_cases ht : t < 0
          · simp only [hX, centredDown, ht, if_true]; exact measurable_const
          · simp only [hX, centredDown, ht, if_false]
            exact ((hdownMeas j _).sub measurable_const).div_const _
        have hZm : ∀ t j, Measurable (fun ω => Z ω t j) := by
          intro t j
          by_cases ht : t < 0
          · simp only [hZ, ht, if_true]; exact measurable_const
          · simp only [hZ, ht, if_false]; exact (hWmeas t j).const_mul _
        refine lemG2 Pr Pr' X Z hXm hZm ?_ ?_ ?_ ?_ ?_
        · intro n ω
          refine continuousOn_pi.2 fun j => ?_
          refine ContinuousOn.congr (f := fun t =>
            ((I ω).downTime j (n * t) - p j * (n * t)) / Real.sqrt n) ?_ (fun t ht => hXval n ω t j ht)
          refine Continuous.continuousOn ?_
          exact (((hdownCont ω j).comp (continuous_const.mul continuous_id)).sub
            (continuous_const.mul (continuous_const.mul continuous_id))).div_const _
        · filter_upwards [hWcont] with ω hω
          refine continuousOn_pi.2 fun j => ?_
          refine ContinuousOn.congr (f := fun t => Real.sqrt (lam j * s2 j) * W ω t j) ?_
            (fun t ht => hZval ω t j ht)
          exact continuousOn_const.mul (hω j).2
        · intro t ht j c
          obtain ⟨-, hg⟩ := hWinc 1 (fun i : Fin 2 => if i = 0 then 0 else t) (by simp) (by
            refine Fin.strictMono_iff_lt_succ.2 (fun i => ?_)
            have hi : i = 0 := Subsingleton.elim _ _
            subst hi
            simpa using ht)
          have hg := hg 0 j
          simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, one_ne_zero, if_false, if_true, sub_zero] at hg
          have hsq : 0 < Real.sqrt (lam j * s2 j) := Real.sqrt_pos.2 (mul_pos (hlam j) (hs2 j))
          have hna : NullSingletonClass (gaussianReal 0 t.toNNReal) := by
            refine nullSingletonClass_gaussianReal ?_
            simpa using ht
          have h1 : Pr' {ω | W ω t j - W ω 0 j = c / Real.sqrt (lam j * s2 j)} = 0 := by
            have := hna.measure_singleton (c / Real.sqrt (lam j * s2 j))
            rw [← hg, Measure.map_apply (f := fun ω => W ω t j - W ω 0 j)
              ((hWmeas t j).sub (hWmeas 0 j)) (measurableSet_singleton _)] at this
            exact this
          have h2 : {ω | Z ω t j = c} ≤ᵐ[Pr'] {ω | W ω t j - W ω 0 j = c / Real.sqrt (lam j * s2 j)} := by
            filter_upwards [hWcont] with ω hω hh
            have hh' : Z ω t j = c := hh
            change W ω t j - W ω 0 j = _
            rw [(hω j).1, sub_zero, eq_div_iff hsq.ne', ← hh', hZval ω t j ht.le, mul_comm]
          exact measure_mono_null_ae h2 h1
        · intro K δ ε hδ hε
          have hε' : 0 < ε / (J + 1) := by positivity
          choose L0 hL0 hL using fun j => (hF j).2 K δ (ε / (J + 1)) hδ hε'
          refine ⟨∑ j, L0 j + 1, by positivity, fun L hLL => ?_⟩
          have hLj : ∀ j, L0 j ≤ L := fun j =>
            (Finset.single_le_sum (f := L0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (by omega)
          filter_upwards [eventually_all.2 fun j => hL j L (hLj j)] with n hn
          have hsub : {ω | ∃ l < L * K, ∃ t ∈ Set.Icc ((l : ℝ) / L) (((l : ℝ) + 1) / L), ∃ j,
              δ < |X n ω t j - X n ω (((l : ℝ) + 1) / L) j|} ⊆ ⋃ j,
              {ω | ∃ l < L * K, ∃ t ∈ Set.Icc ((l : ℝ) / L) (((l : ℝ) + 1) / L),
              δ < |X n ω t j - X n ω (((l : ℝ) + 1) / L) j|} := by
            rintro ω ⟨l, hl, t, ht, j, hj⟩
            exact Set.mem_iUnion.2 ⟨j, l, hl, t, ht, hj⟩
          refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
          rw [tsum_fintype]
          refine (Finset.sum_le_sum fun j _ => hn j).trans ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
        · intro L M hL
          have hE := lemE Pr Pr' ξ hξm hξind hξid hξL2 hξ0 s2 lam hs hs2 hlam W hWW L M hL
          have hgr : ∀ i : Fin M, (0 : ℝ) ≤ (((i : ℕ) : ℝ) + 1) / L := fun i => by positivity
          have hE' : TendstoInDistribution (fun (n : ℕ) ω (i : Fin M) (j : Fin J) =>
              (∑ k ∈ Finset.range ⌊lam j * n * ((((i : ℕ) : ℝ) + 1) / L)⌋₊, ξ j k ω) / Real.sqrt n)
            atTop (fun ω' (i : Fin M) (j : Fin J) => Z ω' ((((i : ℕ) : ℝ) + 1) / L) j) (fun _ => Pr) Pr' := by
            have e : (fun ω' (i : Fin M) (j : Fin J) => Z ω' ((((i : ℕ) : ℝ) + 1) / L) j) =
              (fun ω' (i : Fin M) (j : Fin J) =>
                Real.sqrt (lam j * s2 j) * W ω' ((((i : ℕ) : ℝ) + 1) / L) j) := by
              funext ω i j; exact hZval ω _ j (hgr i)
            rw [e]; exact hE
          refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hE' ?_ ?_
          · rw [tendstoInMeasure_iff_norm]
            intro ε hε
            rw [ENNReal.tendsto_nhds_zero]
            intro η hη
            obtain ⟨η1, hη1, hη1'⟩ : ∃ η1 : ℝ, 0 < η1 ∧ ENNReal.ofReal η1 ≤ η := by
              by_cases htop : η = ⊤
              · exact ⟨1, one_pos, by simp [htop]⟩
              · exact ⟨η.toReal, ENNReal.toReal_pos hη.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
            have hη2 : 0 < η1 / (J + 1) := by positivity
            filter_upwards [eventually_all.2 fun j =>
              (hF j).1 (M + 1) (ε / 2) (η1 / (J + 1)) (by positivity) hη2] with n hn
            refine le_trans ?_ hη1'
            have hsub : {ω | ε ≤ ‖((fun (n : ℕ) ω (i : Fin M) (j : Fin J) =>
                X n ω ((((i : ℕ) : ℝ) + 1) / L) j) n - (fun (n : ℕ) ω (i : Fin M) (j : Fin J) =>
              (∑ k ∈ Finset.range ⌊lam j * n * ((((i : ℕ) : ℝ) + 1) / L)⌋₊, ξ j k ω) / Real.sqrt n) n) ω
                - 0‖} ⊆ ⋃ j, {ω | ∃ t ∈ Set.Icc (0 : ℝ) ((M + 1 : ℕ) : ℝ), ε / 2 < |X n ω t j
              - (∑ k ∈ Finset.range ⌊lam j * n * t⌋₊, ξ j k ω) / Real.sqrt n|} := by
              intro ω hω
              by_contra hcon
              simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_and, not_lt] at hcon
              have hω' : ε ≤ _ := hω
              have : ‖((fun (n : ℕ) ω (i : Fin M) (j : Fin J) =>
                X n ω ((((i : ℕ) : ℝ) + 1) / L) j) n - (fun (n : ℕ) ω (i : Fin M) (j : Fin J) =>
              (∑ k ∈ Finset.range ⌊lam j * n * ((((i : ℕ) : ℝ) + 1) / L)⌋₊, ξ j k ω) / Real.sqrt n) n) ω
                - 0‖ ≤ ε / 2 := by
                rw [sub_zero]
                refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
                refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
                rw [Real.norm_eq_abs]
                refine hcon j _ ⟨hgr i, ?_⟩
                have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
                rw [div_le_iff₀ (by linarith)]
                have hi : ((i : ℕ) : ℝ) ≤ M := by exact_mod_cast i.2.le
                have hM0 : (0 : ℝ) ≤ M := by positivity
                push_cast
                nlinarith
              linarith
            refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
            rw [tsum_fintype]
            refine (Finset.sum_le_sum fun j _ => hn j).trans ?_
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
          · intro n
            exact (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => hXm n _ j).aemeasurable)
