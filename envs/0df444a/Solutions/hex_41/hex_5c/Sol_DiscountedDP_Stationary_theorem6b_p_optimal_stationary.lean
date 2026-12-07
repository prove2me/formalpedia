-- Prove2me | solution 1 for DiscountedDP.Stationary.theorem6b_p_optimal_stationary
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:09:51.70192+00:00
-- url     : https://prove2.me/submissions/42fb373b-895d-4fe6-925b-75757e3bd782

import Mathlib
import Definitions.hex_8f.hex_c7.Def_DiscountedDP_Stationary_Operators

open DiscountedDP
open DiscountedDP.Stationary

open MeasureTheory ProbabilityTheory

/-- Blackwell (1965), Theorem 6(b), p. 232. -/
theorem solution
    {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    (P : Problem S A) (p : Measure S) [IsProbabilityMeasure p]
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f : {g : S → A // Measurable g},
      IsPOptimal P p ε (stationary f).toPlan := by
        obtain ⟨C, hC⟩ := P.r_bounded
        have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Classical.arbitrary _))
        obtain ⟨Φ, hΦ⟩ : ∃ Φ : (S → ℝ) → S × A → ℝ,
            ∀ u x, Φ u x = ∫ s', P.r (x.1, x.2, s') + P.β * u s' ∂P.q x := ⟨_, fun _ _ => rfl⟩
        have L_phi : (∀ u, IsBM u → Measurable (Φ u)) ∧
          (∀ u D, IsBM u → (∀ s, |u s| ≤ D) → ∀ x, |Φ u x| ≤ C + P.β * D) ∧
          (∀ u v c, IsBM u → IsBM v → (∀ s, u s ≤ v s + c) → ∀ x, Φ u x ≤ Φ v x + P.β * c) := by

          have := P.q_markov
          have hint : ∀ u, IsBM u → ∀ x, Integrable (fun s' => P.r (x.1, x.2, s') + P.β * u s') (P.q x) := by
            intro u hu x
            obtain ⟨D, hD⟩ := hu.2
            refine Integrable.of_bound (C := C + |P.β| * D) ?_ ?_
            · exact ((P.r_measurable.comp (by fun_prop)).add (hu.1.const_mul _)).aestronglyMeasurable
            · refine Filter.Eventually.of_forall (fun s' => ?_)
              rw [Real.norm_eq_abs]
              calc |P.r (x.1, x.2, s') + P.β * u s'| ≤ |P.r (x.1, x.2, s')| + |P.β * u s'| := abs_add_le _ _
                _ ≤ C + |P.β| * D := by
                  rw [abs_mul]; gcongr
                  · exact hC _
                  · exact hD _
          refine ⟨?_, ?_, ?_⟩
          · intro u hu
            have hm : Measurable (fun z : (S × A) × S => P.r (z.1.1, z.1.2, z.2) + P.β * u z.2) :=
              (P.r_measurable.comp (by fun_prop)).add (hu.1.comp measurable_snd |>.const_mul _)
            have := (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := P.q)).measurable
            convert this using 1
            funext x; rw [hΦ]
          · intro u D hu hD x
            rw [hΦ]
            have hb := P.β_nonneg
            calc |∫ s', P.r (x.1, x.2, s') + P.β * u s' ∂P.q x|
                ≤ ∫ s', |P.r (x.1, x.2, s') + P.β * u s'| ∂P.q x := abs_integral_le_integral_abs
              _ ≤ ∫ s', (C + P.β * D) ∂P.q x := by
                  apply integral_mono (hint u hu x).abs (integrable_const _)
                  intro s'
                  calc |P.r (x.1, x.2, s') + P.β * u s'| ≤ |P.r (x.1, x.2, s')| + |P.β * u s'| := abs_add_le _ _
                    _ ≤ C + P.β * D := by
                      rw [abs_mul, abs_of_nonneg hb]; gcongr
                      · exact hC _
                      · exact hD _
              _ = C + P.β * D := by simp
          · intro u v c hu hv huv x
            rw [hΦ, hΦ]
            have hb := P.β_nonneg
            calc ∫ s', P.r (x.1, x.2, s') + P.β * u s' ∂P.q x
                ≤ ∫ s', (P.r (x.1, x.2, s') + P.β * v s') + P.β * c ∂P.q x := by
                  apply integral_mono (hint u hu x) ((hint v hv x).add (integrable_const _))
                  intro s'
                  have := huv s'
                  have : P.β * u s' ≤ P.β * (v s' + c) := mul_le_mul_of_nonneg_left this hb
                  simp only [Pi.add_apply]; nlinarith
              _ = _ := by rw [integral_add (hint v hv x) (integrable_const _)]; simp
        obtain ⟨hΦm, hΦb, hΦc⟩ := L_phi
        have L_fix : ∀ F : ℕ → {g : S → A // Measurable g},
          ∃ w : S → ℝ, IsBM w ∧ (∀ s, |w s| ≤ C / (1 - P.β)) ∧
            (∀ s, w s = ⨆ n, Φ w (s, (F n).1 s)) ∧
            (∀ v, IsBM v → (∀ s, (⨆ n, Φ v (s, (F n).1 s)) ≤ v s) → ∀ s, w s ≤ v s) := by
          intro F

          have hb0 := P.β_nonneg
          have hb1 := P.β_lt_one
          set D := C / (1 - P.β) with hD
          have hD0 : 0 ≤ D := div_nonneg hC0 (by linarith)
          have hDeq : C + P.β * D = D := by
            have h1 : (1 - P.β) ≠ 0 := (by linarith : (0:ℝ) < 1 - P.β).ne'
            rw [hD]; field_simp; ring
          let U : (S → ℝ) → S → ℝ := fun u s => ⨆ n, Φ u (s, (F n).1 s)
          have hUbdd : ∀ u E, IsBM u → (∀ s, |u s| ≤ E) → ∀ s, BddAbove (Set.range fun n => Φ u (s, (F n).1 s)) := by
            intro u E hu hE s
            refine ⟨C + P.β * E, ?_⟩
            rintro _ ⟨n, rfl⟩
            exact (abs_le.mp (hΦb u E hu hE _)).2
          have hUm : ∀ u, IsBM u → Measurable (U u) := by
            intro u hu
            exact Measurable.iSup (fun n => (hΦm u hu).comp (measurable_id.prodMk (F n).2))
          have hUb : ∀ u E, IsBM u → (∀ s, |u s| ≤ E) → ∀ s, |U u s| ≤ C + P.β * E := by
            intro u E hu hE s
            rw [abs_le]
            constructor
            · have := (abs_le.mp (hΦb u E hu hE (s, (F 0).1 s))).1
              exact this.trans (le_ciSup (hUbdd u E hu hE s) 0)
            · exact ciSup_le (fun n => (abs_le.mp (hΦb u E hu hE _)).2)
          have hUc : ∀ u v c E, IsBM u → IsBM v → (∀ s, |v s| ≤ E) → (∀ s, u s ≤ v s + c) →
              ∀ s, U u s ≤ U v s + P.β * c := by
            intro u v c E hu hv hE huv s
            apply ciSup_le
            intro n
            have := hΦc u v c hu hv huv (s, (F n).1 s)
            have h2 := le_ciSup (hUbdd v E hv hE s) n
            change Φ v (s, (F n).1 s) ≤ U v s at h2
            linarith
          -- iterates
          let it : ℕ → S → ℝ := fun k => U^[k] (fun _ => 0)
          have hit_succ : ∀ k, it (k+1) = U (it k) := by
            intro k; simp only [it]; rw [Function.iterate_succ_apply']
          have hitBM : ∀ k, IsBM (it k) ∧ ∀ s, |it k s| ≤ D := by
            intro k
            induction k with
            | zero => exact ⟨⟨measurable_const, 0, fun s => by simp [it]⟩, fun s => by simp [it, hD0]⟩
            | succ k ih =>
              rw [hit_succ]
              refine ⟨⟨hUm _ ih.1, D, fun s => ?_⟩, fun s => ?_⟩
              · have := hUb _ D ih.1 ih.2 s; rwa [hDeq] at this
              · have := hUb _ D ih.1 ih.2 s; rwa [hDeq] at this
          have hstep : ∀ k s, |it (k+1) s - it k s| ≤ D * P.β ^ k := by
            intro k
            induction k with
            | zero =>
              intro s
              have := (hitBM 1).2 s
              have h0 : it 0 s = 0 := rfl
              rw [h0, sub_zero, pow_zero, mul_one]; exact this
            | succ k ih =>
              intro s
              have e1 : it (k+1+1) s = U (it (k+1)) s := congrFun (hit_succ (k+1)) s
              have e2 : it (k+1) s = U (it k) s := congrFun (hit_succ k) s
              rw [e1, e2, abs_le]
              constructor
              · have := hUc (it k) (it (k+1)) (D * P.β ^ k) D (hitBM k).1 (hitBM (k+1)).1 (hitBM (k+1)).2
                  (fun s => by have := ih s; rw [abs_le] at this; linarith) s
                rw [pow_succ]; nlinarith
              · have := hUc (it (k+1)) (it k) (D * P.β ^ k) D (hitBM (k+1)).1 (hitBM k).1 (hitBM k).2
                  (fun s => by have := ih s; rw [abs_le] at this; linarith) s
                rw [pow_succ]; nlinarith
          have hcauchy : ∀ s, CauchySeq (fun k => it k s) := by
            intro s
            refine cauchySeq_of_le_geometric P.β D hb1 (fun k => ?_)
            rw [Real.dist_eq, abs_sub_comm]; exact hstep k s
          choose w hw using fun s => cauchySeq_tendsto_of_complete (hcauchy s)
          have hwk : ∀ k s, |it k s - w s| ≤ D * P.β ^ k / (1 - P.β) := by
            intro k s
            have := dist_le_of_le_geometric_of_tendsto P.β D hb1
              (fun k => by rw [Real.dist_eq, abs_sub_comm]; exact hstep k s) (hw s) k
            rwa [Real.dist_eq] at this
          have hwb : ∀ s, |w s| ≤ D := by
            intro s
            have := (hw s).abs
            exact le_of_tendsto this (Filter.Eventually.of_forall (fun k => (hitBM k).2 s))
          have hwBM : IsBM w := ⟨measurable_of_tendsto_metrizable (fun k => (hitBM k).1.1)
              (tendsto_pi_nhds.mpr hw), D, hwb⟩
          have hgeo : Filter.Tendsto (fun k => D * P.β ^ k / (1 - P.β)) Filter.atTop (nhds 0) := by
            have := (tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1).const_mul D |>.div_const (1 - P.β)
            simpa using this
          have hfix : ∀ s, w s = U w s := by
            intro s
            have h1 : Filter.Tendsto (fun k => it (k+1) s) Filter.atTop (nhds (U w s)) := by
              have : ∀ k, |it (k+1) s - U w s| ≤ P.β * (D * P.β ^ k / (1 - P.β)) := by
                intro k
                rw [hit_succ, abs_le]
                constructor
                · have := hUc w (it k) (D * P.β ^ k / (1 - P.β)) D hwBM (hitBM k).1 (hitBM k).2
                    (fun s => by have := hwk k s; rw [abs_le] at this; linarith) s
                  linarith
                · have := hUc (it k) w (D * P.β ^ k / (1 - P.β)) D (hitBM k).1 hwBM hwb
                    (fun s => by have := hwk k s; rw [abs_le] at this; linarith) s
                  linarith
              rw [tendsto_iff_norm_sub_tendsto_zero]
              refine squeeze_zero (fun k => norm_nonneg _) (fun k => (this k)) ?_
              simpa using hgeo.const_mul P.β
            exact tendsto_nhds_unique ((hw s).comp (Filter.tendsto_add_atTop_nat 1)) h1
          refine ⟨w, hwBM, hwb, hfix, ?_⟩
          intro v hv hUv s
          obtain ⟨E, hE⟩ := hv.2
          have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE s)
          have hk : ∀ k s, it k s ≤ v s + (D + E) * P.β ^ k := by
            intro k
            induction k with
            | zero =>
              intro s
              have h0 : it 0 s = 0 := rfl
              rw [h0, pow_zero, mul_one]
              have := hE s; rw [abs_le] at this; linarith
            | succ k ih =>
              intro s
              rw [congrFun (hit_succ k) s]
              have := hUc (it k) v ((D + E) * P.β ^ k) E (hitBM k).1 hv hE ih s
              have := hUv s
              rw [pow_succ]; nlinarith
          have hlim : Filter.Tendsto (fun k => v s + (D + E) * P.β ^ k) Filter.atTop (nhds (v s)) := by
            have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1).const_mul (D + E)).const_add (v s)
            simpa using this
          exact le_of_tendsto_of_tendsto (hw s) hlim (Filter.Eventually.of_forall (fun k => hk k s))
        choose wF hwBM hwb hwfix hwcmp using L_fix
        set D := C / (1 - P.β) with hDdef
        have L_comb : (∀ F (η : ℝ), 0 < η → ∃ f : {g : S → A // Measurable g}, ∀ x, wF F x - η ≤ Φ (wF F) (x, f.1 x)) ∧
          (∀ (ν : Measure S) [IsFiniteMeasure ν] (F0 : ℕ → {g : S → A // Measurable g}),
            ∃ F : ℕ → {g : S → A // Measurable g}, (∀ n, ∃ m, F m = F0 n) ∧
              (∀ G : ℕ → {g : S → A // Measurable g}, (∀ n, ∃ m, G m = F n) → ∀ᵐ x ∂ν, wF G x ≤ wF F x) ∧
              (∀ g : {g : S → A // Measurable g}, ∀ᵐ x ∂ν, Φ (wF F) (x, g.1 x) ≤ wF F x)) := by

          have hbdd : ∀ (G : ℕ → {g : S → A // Measurable g}) s,
              BddAbove (Set.range fun n => Φ (wF G) (s, (G n).1 s)) := by
            intro G s
            refine ⟨C + P.β * D, ?_⟩
            rintro _ ⟨n, rfl⟩
            exact (abs_le.mp (hΦb _ D (hwBM G) (hwb G) _)).2
          have hmono : ∀ F G : ℕ → {g : S → A // Measurable g}, (∀ n, ∃ m, G m = F n) →
              ∀ s, wF F s ≤ wF G s := by
            intro F G hFG
            apply hwcmp F (wF G) (hwBM G)
            intro s
            rw [hwfix G s]
            apply ciSup_le
            intro n
            obtain ⟨m, hm⟩ := hFG n
            have := le_ciSup (hbdd G s) m
            simp only [hm] at this
            rw [← hwfix G s] at this ⊢
            exact this
          refine ⟨?_, ?_⟩
          · intro F η hη
            have hex : ∀ x, ∃ n, wF F x - η < Φ (wF F) (x, (F n).1 x) := by
              intro x
              have : wF F x - η < ⨆ n, Φ (wF F) (x, (F n).1 x) := by rw [← hwfix]; linarith
              exact exists_lt_of_lt_ciSup this
            classical
            let N : S → ℕ := fun x => Nat.find (hex x)
            have hmeasP : ∀ n, MeasurableSet {x | wF F x - η < Φ (wF F) (x, (F n).1 x)} := by
              intro n
              exact measurableSet_lt ((hwBM F).1.sub_const _)
                ((hΦm _ (hwBM F)).comp (measurable_id.prodMk (F n).2))
            have hNm : Measurable N := by
              apply measurable_to_countable'
              intro k
              have : N ⁻¹' {k} = {x | wF F x - η < Φ (wF F) (x, (F k).1 x)} ∩
                  ⋂ j ∈ Finset.range k, {x | wF F x - η < Φ (wF F) (x, (F j).1 x)}ᶜ := by
                ext x
                simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
                  Finset.mem_range, Set.mem_compl_iff, Set.mem_setOf_eq, N]
                rw [Nat.find_eq_iff]
              rw [this]
              exact (hmeasP k).inter (Finset.measurableSet_biInter _ (fun j _ => (hmeasP j).compl))
            have hfm : Measurable (fun x => (F (N x)).1 x) := by
              have h2 : Measurable (fun q : ℕ × S => (F q.1).1 q.2) := by
                apply measurable_from_prod_countable_right
                intro n; exact (F n).2
              exact h2.comp (hNm.prodMk measurable_id)
            refine ⟨⟨fun x => (F (N x)).1 x, hfm⟩, fun x => ?_⟩
            exact (Nat.find_spec (hex x)).le
          · intro ν _ F0
            let Sup : (ℕ → {g : S → A // Measurable g}) → (ℕ → {g : S → A // Measurable g}) → Prop :=
              fun G F => ∀ n, ∃ m, G m = F n
            have htrans : ∀ F G H, Sup G F → Sup H G → Sup H F := by
              intro F G H h1 h2 n
              obtain ⟨m, hm⟩ := h1 n
              obtain ⟨k, hk⟩ := h2 m
              exact ⟨k, hk.trans hm⟩
            let val : (ℕ → {g : S → A // Measurable g}) → ℝ := fun G => ∫ x, wF G x ∂ν
            have hint : ∀ G, Integrable (wF G) ν := fun G =>
              Integrable.of_bound (C := D) (hwBM G).1.aestronglyMeasurable
                (Filter.Eventually.of_forall (fun x => hwb G x))
            have hvalb : ∀ G, val G ≤ D * ν.real Set.univ := by
              intro G
              have := norm_integral_le_of_norm_le_const (μ := ν) (f := wF G) (C := D)
                (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hwb G x))
              rw [Real.norm_eq_abs] at this
              have := (le_abs_self _).trans this
              simpa [val, mul_comm] using this
            let M := sSup (val '' {G | Sup G F0})
            have hne : (val '' {G | Sup G F0}).Nonempty := ⟨val F0, F0, fun n => ⟨n, rfl⟩, rfl⟩
            have hbddM : BddAbove (val '' {G | Sup G F0}) := ⟨D * ν.real Set.univ, by
              rintro _ ⟨G, _, rfl⟩; exact hvalb G⟩
            have hseq : ∀ k : ℕ, ∃ G, Sup G F0 ∧ M - 1 / (k + 1) < val G := by
              intro k
              have : M - 1 / (k + 1) < M := by
                have : (0:ℝ) < 1 / (k + 1) := by positivity
                linarith
              obtain ⟨_, ⟨G, hG, rfl⟩, h⟩ := exists_lt_of_lt_csSup hne this
              exact ⟨G, hG, h⟩
            choose Gs hGs hGv using hseq
            let F : ℕ → {g : S → A // Measurable g} := fun n => Gs (Nat.unpair n).1 (Nat.unpair n).2
            have hFGk : ∀ k, Sup F (Gs k) := by
              intro k m
              exact ⟨Nat.pair k m, by simp [F]⟩
            have hF0 : Sup F F0 := htrans F0 (Gs 0) F (hGs 0) (hFGk 0)
            have hvalF : M ≤ val F := by
              apply le_of_forall_pos_lt_add
              intro δ hδ
              obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
              have h1 := hGv k
              have h2 : val (Gs k) ≤ val F :=
                integral_mono (hint _) (hint _) (fun x => hmono _ _ (hFGk k) x)
              linarith
            have hmax : ∀ G, Sup G F → ∀ᵐ x ∂ν, wF G x ≤ wF F x := by
              intro G hG
              have hGM : val G ≤ M := le_csSup hbddM ⟨G, htrans F0 F G hF0 hG, rfl⟩
              have hle : ∀ x, wF F x ≤ wF G x := hmono F G hG
              have hGF' : ∫ x, wF G x ∂ν ≤ ∫ x, wF F x ∂ν := hGM.trans hvalF
              have hz : ∫ x, (wF G - wF F) x ∂ν = 0 := by
                apply le_antisymm
                · rw [show (∫ x, (wF G - wF F) x ∂ν) = ∫ x, (wF G x - wF F x) ∂ν from rfl,
                    integral_sub (hint G) (hint F)]
                  linarith
                · exact integral_nonneg (fun x => sub_nonneg.mpr (hle x))
              have := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (hle x))
                ((hint G).sub (hint F))).mp hz
              filter_upwards [this] with x hx
              have hx' : wF G x - wF F x = 0 := hx
              linarith
            refine ⟨F, hF0, hmax, ?_⟩
            intro g
            let G : ℕ → {g : S → A // Measurable g} := fun n => if n = 0 then g else F (n - 1)
            have hGF : Sup G F := fun n => ⟨n + 1, by simp [G]⟩
            filter_upwards [hmax G hGF] with x hx
            have h1 := hΦc (wF F) (wF G) 0 (hwBM F) (hwBM G) (fun s => by
              have := hmono F G hGF s; linarith) (x, g.1 x)
            have h2 := le_ciSup (hbdd G x) 0
            have h3 : (G 0).1 x = g.1 x := by simp [G]
            simp only [h3] at h2
            rw [← hwfix G x] at h2
            linarith
        have L_kern : ∀ (π : Plan (S := S) (A := A)),
            ∀ n, ∃ K : Kernel S (Hist S A n), IsMarkovKernel K ∧ ∀ s, K s = historyLaw P π s n := by
          intro π

          have := P.q_markov
          have hcp : ∀ {X Y : Type _} [MeasurableSpace X] [MeasurableSpace Y]
              (K : Kernel S X) [IsSFiniteKernel K] (η : Kernel X Y) [IsSFiniteKernel η] (s : S),
              (K ⊗ₖ Kernel.prodMkLeft S η) s = K s ⊗ₘ η := by
            intro X Y _ _ K _ η _ s
            ext t ht
            rw [Kernel.compProd_apply ht, Measure.compProd_apply ht]
            simp [Kernel.prodMkLeft_apply]
          have hcp' : ∀ {X Y : Type _} [MeasurableSpace X] [MeasurableSpace Y]
              (K : Kernel S X) [IsSFiniteKernel K] (η : Kernel X Y) [IsSFiniteKernel η] (s : S),
              (K ⊗ₖ Kernel.prodMkLeft S η) s = K s ⊗ₘ η := by
            intro X Y _ _ K _ η _ s
            ext t ht
            rw [Kernel.compProd_apply ht, Measure.compProd_apply ht]
            simp [Kernel.prodMkLeft_apply]
          intro n
          induction n with
          | zero =>
            let f0 : S → Hist S A 0 := fun s => ((fun i : Fin 0 => Fin.elim0 i), s)
            have hf0 : Measurable f0 := by
              change Measurable (fun s : S => (((fun i : Fin 0 => Fin.elim0 i) : Fin 0 → S × A), s))
              fun_prop
            refine ⟨Kernel.deterministic f0 hf0, inferInstance, fun s => ?_⟩
            rw [Kernel.deterministic_apply]; rfl
          | succ n ih =>
            obtain ⟨K, hK, hKs⟩ := ih
            have := π.κ_markov n
            have hnk : IsMarkovKernel (nextKernel P n) := by unfold nextKernel; infer_instance
            let e : (Hist S A n × A) × S → Hist S A (n+1) := fun x =>
                    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => S × A)
                        (Fin.last n)).symm ((x.1.1.2, x.1.2), x.1.1.1), x.2)
            have happend : Measurable e := by
              change Measurable (fun x : (Hist S A n × A) × S =>
                    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => S × A)
                        (Fin.last n)).symm ((x.1.1.2, x.1.2), x.1.1.1), x.2))
              fun_prop
            refine ⟨((K ⊗ₖ Kernel.prodMkLeft S (π.κ n)) ⊗ₖ Kernel.prodMkLeft S (nextKernel P n)).map e,
              Kernel.IsMarkovKernel.map _ happend, fun s => ?_⟩
            rw [Kernel.map_apply _ happend, hcp, hcp', hKs, historyLaw]
        have L_tel : ∀ (π : Plan (S := S) (A := A))
          (hprob : ∀ n s, IsProbabilityMeasure (historyLaw P π s n))
          (w : S → ℝ) (hw : IsBM w) (Dw : ℝ) (hDw : ∀ s, |w s| ≤ Dw) (s : S),
          I P π s = w s + ∑' n, P.β ^ n * ((∫ z, Φ w (z.1.2, z.2) ∂(historyLaw P π s n ⊗ₘ π.κ n))
              - ∫ h, w h.2 ∂historyLaw P π s n) ∧
          ∀ n, |(∫ z, Φ w (z.1.2, z.2) ∂(historyLaw P π s n ⊗ₘ π.κ n))
              - ∫ h, w h.2 ∂historyLaw P π s n| ≤ C + P.β * Dw + Dw := by
          intro π hprob w hw Dw hDw s

          have := P.q_markov
          have hb0 := P.β_nonneg
          have hb1 := P.β_lt_one
          set Y : ℕ → ℝ := fun n => ∫ h, w h.2 ∂historyLaw P π s n with hYdef
          set X : ℕ → ℝ := fun n => ∫ z, Φ w (z.1.2, z.2) ∂(historyLaw P π s n ⊗ₘ π.κ n) with hXdef
          have hY0 : Y 0 = w s := by
            simp only [Y]
            rw [historyLaw]
            exact integral_dirac' (fun h : Hist S A 0 => w h.2) _
              ((hw.1.comp measurable_snd).stronglyMeasurable)
          have hYb : ∀ n, |Y n| ≤ Dw := by
            intro n
            haveI := hprob n s
            simp only [Y]
            calc |∫ h, w h.2 ∂historyLaw P π s n| ≤ ∫ h, |w h.2| ∂historyLaw P π s n :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ h, Dw ∂historyLaw P π s n := by
                  apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
                    (integrable_const _) (Filter.Eventually.of_forall (fun h => hDw _))
              _ = Dw := by simp
          have hXb : ∀ n, |X n| ≤ C + P.β * Dw := by
            intro n
            haveI := hprob n s
            haveI := π.κ_markov n
            simp only [X]
            calc |∫ z, Φ w (z.1.2, z.2) ∂(historyLaw P π s n ⊗ₘ π.κ n)|
                  ≤ ∫ z, |Φ w (z.1.2, z.2)| ∂(historyLaw P π s n ⊗ₘ π.κ n) :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ z, (C + P.β * Dw) ∂(historyLaw P π s n ⊗ₘ π.κ n) := by
                  apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
                    (integrable_const _) (Filter.Eventually.of_forall (fun h => hΦb w Dw hw hDw _))
              _ = C + P.β * Dw := by simp
          have hstep : ∀ n, stageReward P π s n + P.β * Y (n+1) = X n := by
            intro n
            haveI := hprob n s
            haveI := π.κ_markov n
            have hnk : IsMarkovKernel (nextKernel P n) := by unfold nextKernel; infer_instance
            have hSL : stageLaw P π s n = (historyLaw P π s n ⊗ₘ π.κ n) ⊗ₘ nextKernel P n := rfl
            have hint1 : Integrable (fun x : (Hist S A n × A) × S => P.r (x.1.1.2, x.1.2, x.2))
                ((historyLaw P π s n ⊗ₘ π.κ n) ⊗ₘ nextKernel P n) := by
              refine Integrable.of_bound (C := C) ?_ (Filter.Eventually.of_forall (fun x => hC _))
              exact (P.r_measurable.comp (by fun_prop)).aestronglyMeasurable
            have hint2 : Integrable (fun x : (Hist S A n × A) × S => P.β * w x.2)
                ((historyLaw P π s n ⊗ₘ π.κ n) ⊗ₘ nextKernel P n) := by
              refine Integrable.of_bound (C := P.β * Dw) ?_ (Filter.Eventually.of_forall (fun x => ?_))
              · exact ((hw.1.comp measurable_snd).const_mul _).aestronglyMeasurable
              · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb0]
                exact mul_le_mul_of_nonneg_left (hDw _) hb0
            have hY1 : Y (n+1) = ∫ x, w x.2 ∂stageLaw P π s n := by
              let e : (Hist S A n × A) × S → Hist S A (n+1) := fun x =>
                    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => S × A)
                        (Fin.last n)).symm ((x.1.1.2, x.1.2), x.1.1.1), x.2)
              have happend : Measurable e := by
                change Measurable (fun x : (Hist S A n × A) × S =>
                    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => S × A)
                        (Fin.last n)).symm ((x.1.1.2, x.1.2), x.1.1.1), x.2))
                fun_prop
              have := integral_map (μ := (historyLaw P π s n ⊗ₘ π.κ n) ⊗ₘ nextKernel P n) (φ := e)
                happend.aemeasurable (f := fun h : Hist S A (n+1) => w h.2)
                ((hw.1.comp measurable_snd).aestronglyMeasurable)
              simp only [Y]
              rw [historyLaw]
              exact this
            rw [hY1, stageReward, ← integral_const_mul, hSL, ← integral_add hint1 hint2,
              Measure.integral_compProd]
            · simp only [X]
              congr 1
              funext z
              rw [hΦ]
              congr 1
              simp [nextKernel, Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]
            · exact hint1.add hint2
          -- summation
          have hsX : Summable (fun n => P.β ^ n * X n) := by
            refine Summable.of_norm_bounded (g := fun n => (C + P.β * Dw) * P.β ^ n)
              ((summable_geometric_of_lt_one hb0 hb1).mul_left _) (fun n => ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hb0 n), mul_comm]
            exact mul_le_mul_of_nonneg_right (hXb n) (pow_nonneg hb0 n)
          have hsY : Summable (fun n => P.β ^ n * Y n) := by
            refine Summable.of_norm_bounded (g := fun n => Dw * P.β ^ n)
              ((summable_geometric_of_lt_one hb0 hb1).mul_left _) (fun n => ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hb0 n), mul_comm]
            exact mul_le_mul_of_nonneg_right (hYb n) (pow_nonneg hb0 n)
          have hI : I P π s = ∑' n, (P.β ^ n * X n - P.β ^ (n+1) * Y (n+1)) := by
            rw [I]
            congr 1
            funext n
            rw [← hstep n, pow_succ]; ring
          have hsY1 : Summable (fun n => P.β ^ (n+1) * Y (n+1)) :=
            (summable_nat_add_iff 1).mpr hsY
          refine ⟨?_, fun n => ?_⟩
          swap
          · have := abs_sub (X n) (Y n)
            have := hXb n
            have := hYb n
            simp only [X, Y] at *
            linarith
          rw [hI, hsX.tsum_sub hsY1]
          have : ∑' n, (P.β ^ n * (X n - Y n)) = ∑' n, P.β ^ n * X n - ∑' n, P.β ^ n * Y n := by
            rw [← hsX.tsum_sub hsY]; congr 1; funext n; ring
          rw [this, hsY.tsum_eq_zero_add, hY0]
          simp only [pow_zero, one_mul]
          ring
        have L_selint : ∀ (w : S → ℝ) (hw : IsBM w) (hΦm : Measurable (Φ w))
          (K : ℝ) (hK : ∀ x, |Φ w x| ≤ K)
          (ν : Measure S)
          (hsel : ∀ g : {g : S → A // Measurable g}, ∀ᵐ x ∂ν, Φ w (x, g.1 x) ≤ w x)
          (Λ : Measure (S × A)) [IsFiniteMeasure Λ] (hΛ : Λ.fst ≪ ν),
          ∫ x, Φ w x ∂Λ ≤ ∫ x, w x.1 ∂Λ := by
          intro w hw hΦm K hK ν hsel Λ _ hΛ

          obtain ⟨Dw, hDw⟩ := hw.2
          have hdis : Λ.fst ⊗ₘ Λ.condKernel = Λ := Λ.disintegrate Λ.condKernel
          obtain ⟨ψ, hψ, hψk⟩ := Kernel.exists_measurable_map_eq_unitInterval Λ.condKernel
          have hFm : Measurable (fun q : S × unitInterval => Φ w (q.1, ψ q.1 q.2)) :=
            hΦm.comp (measurable_fst.prodMk hψ)
          have hFint : Integrable (fun q : S × unitInterval => Φ w (q.1, ψ q.1 q.2))
              (Λ.fst.prod volume) :=
            Integrable.of_bound (C := K) hFm.aestronglyMeasurable
              (Filter.Eventually.of_forall (fun q => by rw [Real.norm_eq_abs]; exact hK _))
          have h1 : ∫ x, Φ w x ∂Λ = ∫ x, ∫ u, Φ w (x, ψ x u) ∂volume ∂Λ.fst := by
            conv_lhs => rw [← hdis]
            rw [Measure.integral_compProd]
            · congr 1
              funext x
              have hψx : Measurable (ψ x) := hψ.comp measurable_prodMk_left
              rw [← hψk x, integral_map (μ := volume) (φ := ψ x) (f := fun a => Φ w (x, a))
                hψx.aemeasurable ((hΦm.comp measurable_prodMk_left).aestronglyMeasurable)]
            · rw [hdis]
              exact Integrable.of_bound (C := K) hΦm.aestronglyMeasurable
                (Filter.Eventually.of_forall (fun q => by rw [Real.norm_eq_abs]; exact hK _))
          have h2 : ∫ x, ∫ u, Φ w (x, ψ x u) ∂volume ∂Λ.fst
              = ∫ u, ∫ x, Φ w (x, ψ x u) ∂Λ.fst ∂volume :=
            integral_integral_swap (f := fun x u => Φ w (x, ψ x u)) hFint
          have hint3 : Integrable (fun u => ∫ x, Φ w (x, ψ x u) ∂Λ.fst) (volume : Measure unitInterval) :=
            hFint.integral_prod_right
          obtain ⟨u0, hu0⟩ := exists_integral_le hint3
          let g : {g : S → A // Measurable g} := ⟨fun x => ψ x u0, hψ.comp (measurable_id.prodMk measurable_const)⟩
          have h3 : ∫ x, Φ w (x, ψ x u0) ∂Λ.fst ≤ ∫ x, w x ∂Λ.fst := by
            apply integral_mono_ae
            · exact Integrable.of_bound (C := K) (hΦm.comp (measurable_id.prodMk g.2)).aestronglyMeasurable
                (Filter.Eventually.of_forall (fun q => by rw [Real.norm_eq_abs]; exact hK _))
            · exact Integrable.of_bound (C := Dw) hw.1.aestronglyMeasurable
                (Filter.Eventually.of_forall (fun q => by rw [Real.norm_eq_abs]; exact hDw _))
            · exact hΛ.ae_le (hsel g)
          have h4 : ∫ x, w x ∂Λ.fst = ∫ x, w x.1 ∂Λ := by
            rw [Measure.fst, integral_map measurable_fst.aemeasurable hw.1.aestronglyMeasurable]
          rw [h1, h2, ← h4]
          exact hu0.trans h3
        have L_stat : ∀ (f : {g : S → A // Measurable g})
          (hprob : ∀ n s, IsProbabilityMeasure (historyLaw P (stationary f).toPlan s n))
          (w : S → ℝ) (hw : IsBM w) (Dw : ℝ) (hDw : ∀ s, |w s| ≤ Dw) (η : ℝ)
          (hf : ∀ x, w x - η ≤ Φ w (x, f.1 x)),
          ∀ s, w s - η / (1 - P.β) ≤ I P (stationary f).toPlan s := by
          intro f hprob w hw Dw hDw η hf

          intro s
          have hb0 := P.β_nonneg
          have hb1 := P.β_lt_one
          obtain ⟨hI, hbd⟩ := L_tel _ hprob w hw Dw hDw s
          rw [hI]
          have hd : ∀ n, -η ≤ (∫ z, Φ w (z.1.2, z.2) ∂(historyLaw P (stationary f).toPlan s n ⊗ₘ
              (stationary f).toPlan.κ n)) - ∫ h, w h.2 ∂historyLaw P (stationary f).toPlan s n := by
            intro n
            have := hprob n s
            have := (stationary f).toPlan.κ_markov n
            have e : ∫ z, Φ w (z.1.2, z.2) ∂(historyLaw P (stationary f).toPlan s n ⊗ₘ
                (stationary f).toPlan.κ n) = ∫ h, Φ w (h.2, f.1 h.2) ∂historyLaw P (stationary f).toPlan s n := by
              rw [Measure.integral_compProd]
              · congr 1
                funext h
                rw [show (stationary f).toPlan.κ n h = Measure.dirac (f.1 h.2) from rfl]
                exact integral_dirac' (fun b : A => Φ w (h.2, b)) _
                  (hΦm w hw |>.comp measurable_prodMk_left).stronglyMeasurable
              · exact Integrable.of_bound (C := C + P.β * Dw)
                  ((hΦm w hw).comp (by fun_prop)).aestronglyMeasurable
                  (Filter.Eventually.of_forall (fun q => by rw [Real.norm_eq_abs]; exact hΦb w Dw hw hDw _))
            rw [e]
            have hi1 : Integrable (fun h : Hist S A n => w h.2) (historyLaw P (stationary f).toPlan s n) :=
              Integrable.of_bound (C := Dw) (hw.1.comp measurable_snd).aestronglyMeasurable
                  (Filter.Eventually.of_forall (fun q => by rw [Real.norm_eq_abs]; exact hDw _))
            have hi2 : Integrable (fun h : Hist S A n => Φ w (h.2, f.1 h.2))
                (historyLaw P (stationary f).toPlan s n) :=
              Integrable.of_bound (C := C + P.β * Dw)
                  ((hΦm w hw).comp (measurable_snd.prodMk (f.2.comp measurable_snd))).aestronglyMeasurable
                  (Filter.Eventually.of_forall (fun q => by rw [Real.norm_eq_abs]; exact hΦb w Dw hw hDw _))
            have : ∫ h, (w h.2 - η) ∂historyLaw P (stationary f).toPlan s n ≤
                ∫ h, Φ w (h.2, f.1 h.2) ∂historyLaw P (stationary f).toPlan s n :=
              integral_mono (hi1.sub (integrable_const _)) hi2 (fun h => hf h.2)
            rw [integral_sub hi1 (integrable_const _)] at this
            simp at this
            linarith
          have hs1 : Summable (fun n => P.β ^ n * ((∫ z, Φ w (z.1.2, z.2) ∂(historyLaw P (stationary f).toPlan s n ⊗ₘ
              (stationary f).toPlan.κ n)) - ∫ h, w h.2 ∂historyLaw P (stationary f).toPlan s n)) := by
            refine Summable.of_norm_bounded (g := fun n => (C + P.β * Dw + Dw) * P.β ^ n)
              ((summable_geometric_of_lt_one hb0 hb1).mul_left _) (fun n => ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hb0 n), mul_comm]
            exact mul_le_mul_of_nonneg_right (hbd n) (pow_nonneg hb0 n)
          have hs2 : Summable (fun n => P.β ^ n * (-η)) :=
            (summable_geometric_of_lt_one hb0 hb1).mul_right _
          have := hs2.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hd n) (pow_nonneg hb0 n)) hs1
          rw [tsum_mul_right, tsum_geometric_of_lt_one hb0 hb1] at this
          have e : (1 - P.β)⁻¹ * -η = - (η / (1 - P.β)) := by ring
          linarith
        have L_pi : ∀ (π : Plan (S := S) (A := A)),
          ∃ ν : Measure S, IsFiniteMeasure ν ∧ ∀ w, IsBM w →
            (∀ g : {g : S → A // Measurable g}, ∀ᵐ x ∂ν, Φ w (x, g.1 x) ≤ w x) →
            ∀ᵐ s ∂p, I P π s ≤ w s := by
          intro π

          have := P.q_markov
          have hb0 := P.β_nonneg
          have hb1 := P.β_lt_one
          choose HK hHKm hHK using L_kern π
          have hprob : ∀ n s, IsProbabilityMeasure (historyLaw P π s n) := by
            intro n s; have := hHKm n; rw [← hHK n s]; infer_instance
          have hcp : ∀ {X Y : Type _} [MeasurableSpace X] [MeasurableSpace Y]
              (K : Kernel S X) [IsSFiniteKernel K] (η : Kernel X Y) [IsSFiniteKernel η] (s : S),
              (K ⊗ₖ Kernel.prodMkLeft S η) s = K s ⊗ₘ η := by
            intro X Y _ _ K _ η _ s
            ext t ht
            rw [Kernel.compProd_apply ht, Measure.compProd_apply ht]
            simp [Kernel.prodMkLeft_apply]
          let K2 : ∀ n, Kernel S (Hist S A n × A) := fun n => HK n ⊗ₖ Kernel.prodMkLeft S (π.κ n)
          have hK2m : ∀ n, IsMarkovKernel (K2 n) := by
            intro n; have := hHKm n; have := π.κ_markov n
            show IsMarkovKernel (HK n ⊗ₖ Kernel.prodMkLeft S (π.κ n)); infer_instance
          have hK2 : ∀ n s, K2 n s = historyLaw P π s n ⊗ₘ π.κ n := by
            intro n s; have := hHKm n; have := π.κ_markov n
            rw [← hHK n s]; exact hcp _ _ s
          have hmapm : ∀ n, Measurable (fun z : S × (Hist S A n × A) => (z.2.1.2, z.2.2)) := by
            intro n
            exact (measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk
              (measurable_snd.comp measurable_snd)
          let Λp : ℕ → Measure (S × A) := fun n => (p ⊗ₘ K2 n).map (fun z => (z.2.1.2, z.2.2))
          have hΛprob : ∀ n, IsProbabilityMeasure (Λp n) := fun n => by
            have := hK2m n; exact Measure.isProbabilityMeasure_map (hmapm n).aemeasurable
          let ν : Measure S := Measure.sum (fun n => ((1:ENNReal)/2)^n • (Λp n).fst)
          have hνfin : IsFiniteMeasure ν := by
            constructor
            rw [Measure.sum_apply _ MeasurableSet.univ]
            have : ∀ n, (((1:ENNReal)/2)^n • (Λp n).fst) Set.univ = ((1:ENNReal)/2)^n := by
              intro n; have := hΛprob n; simp
            simp only [this]
            rw [ENNReal.tsum_geometric]
            norm_num
          refine ⟨ν, hνfin, ?_⟩
          intro w hw hsel
          obtain ⟨Dw, hDw⟩ := hw.2
          have htel := fun s => L_tel π hprob w hw Dw hDw s
          set Kb := C + P.β * Dw + Dw with hKb
          let X : ℕ → S → ℝ := fun n s => ∫ z, Φ w (z.1.2, z.2) ∂(historyLaw P π s n ⊗ₘ π.κ n)
          let Y : ℕ → S → ℝ := fun n s => ∫ h, w h.2 ∂historyLaw P π s n
          have hX : ∀ n s, X n s = ∫ z, Φ w (z.1.2, z.2) ∂(K2 n s) := by
            intro n s; rw [hK2]
          have hY : ∀ n s, Y n s = ∫ z, w z.1.2 ∂(K2 n s) := by
            intro n s
            have := hprob n s; have := π.κ_markov n
            rw [hK2, Measure.integral_compProd]
            · simp [Y]
            · exact Integrable.of_bound (C := Dw) (hw.1.comp (by fun_prop)).aestronglyMeasurable
                (Filter.Eventually.of_forall (fun q => by rw [Real.norm_eq_abs]; exact hDw _))
          have hXm : ∀ n, Measurable (X n) := by
            intro n
            have : X n = fun s => ∫ z, Φ w (z.1.2, z.2) ∂(K2 n s) := funext (hX n)
            rw [this]
            exact (StronglyMeasurable.integral_kernel (κ := K2 n) (f := fun z => Φ w (z.1.2, z.2))
              ((hΦm w hw).comp (by fun_prop)).stronglyMeasurable).measurable
          have hYm : ∀ n, Measurable (Y n) := by
            intro n
            have : Y n = fun s => ∫ z, w z.1.2 ∂(K2 n s) := funext (hY n)
            rw [this]
            exact (StronglyMeasurable.integral_kernel (κ := K2 n) (f := fun z => w z.1.2)
              (hw.1.comp (by fun_prop)).stronglyMeasurable).measurable
          have hdb : ∀ n s, |P.β ^ n * (X n s - Y n s)| ≤ Kb * P.β ^ n := by
            intro n s
            rw [abs_mul, abs_of_nonneg (pow_nonneg hb0 n), mul_comm]
            exact mul_le_mul_of_nonneg_right ((htel s).2 n) (pow_nonneg hb0 n)
          have hsum : ∀ s, Summable (fun n => P.β ^ n * (X n s - Y n s)) := by
            intro s
            exact Summable.of_norm_bounded (g := fun n => Kb * P.β ^ n)
              ((summable_geometric_of_lt_one hb0 hb1).mul_left _) (fun n => by
                rw [Real.norm_eq_abs]; exact hdb n s)
          have hIeq : ∀ s, I P π s - w s = ∑' n, P.β ^ n * (X n s - Y n s) := by
            intro s; rw [(htel s).1]; ring
          have hIm : Measurable (fun s => I P π s) := by
            have hm2 : Measurable (fun s => ∑' n, P.β ^ n * (X n s - Y n s)) := by
              refine measurable_of_tendsto_metrizable (f := fun N s => ∑ n ∈ Finset.range N,
                P.β ^ n * (X n s - Y n s)) (fun N => ?_) ?_
              · exact Finset.measurable_sum _ (fun n _ => ((hXm n).sub (hYm n)).const_mul _)
              · rw [tendsto_pi_nhds]; intro s; exact (hsum s).hasSum.tendsto_sum_nat
            have : (fun s => I P π s) = fun s => w s + ∑' n, P.β ^ n * (X n s - Y n s) := by
              funext s; linarith [hIeq s]
            rw [this]; exact hw.1.add hm2
          have hIwb : ∀ s, |I P π s - w s| ≤ Kb * (1 - P.β)⁻¹ := by
            intro s
            rw [hIeq s, ← Real.norm_eq_abs]
            exact tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hb0 hb1).mul_left Kb)
              (fun n => by rw [Real.norm_eq_abs]; exact hdb n s)
          set B := {s | w s < I P π s} with hBdef
          have hB : MeasurableSet B := measurableSet_lt hw.1 hIm
          set μ := p.restrict B with hμ
          have hstep : ∀ n, ∫ s, (X n s - Y n s) ∂μ ≤ 0 := by
            intro n
            have := hK2m n
            set Λ := (μ ⊗ₘ K2 n).map (fun z => (z.2.1.2, z.2.2)) with hΛ
            have hΛfst : Λ.fst ≪ ν := by
              have h0 : μ ⊗ₘ K2 n ≤ p ⊗ₘ K2 n := by
                rw [Measure.le_iff]
                intro t ht
                rw [Measure.compProd_apply ht, Measure.compProd_apply ht]
                exact lintegral_mono' Measure.restrict_le_self le_rfl
              have h1 : Λ ≤ Λp n := Measure.map_mono h0 (hmapm n)
              have h2 : Λ.fst ≤ (Λp n).fst := Measure.map_mono h1 measurable_fst
              have h3 : (Λp n).fst ≪ ν := by
                have : ((1:ENNReal)/2)^n • (Λp n).fst ≤ ν := Measure.le_sum _ n
                exact (Measure.absolutelyContinuous_smul (by simp)).trans
                  (Measure.absolutelyContinuous_of_le this)
              exact (Measure.absolutelyContinuous_of_le h2).trans h3
            have hsl := L_selint w hw (hΦm w hw) (C + P.β * Dw) (hΦb w Dw hw hDw) ν hsel Λ hΛfst
            have e1 : ∫ s, X n s ∂μ = ∫ x, Φ w x ∂Λ := by
              rw [hΛ, integral_map (hmapm n).aemeasurable (hΦm w hw).aestronglyMeasurable,
                Measure.integral_compProd]
              · congr 1; funext s; rw [hX]
              · exact Integrable.of_bound (C := C + P.β * Dw)
                  ((hΦm w hw).comp (hmapm n)).aestronglyMeasurable
                  (Filter.Eventually.of_forall (fun q => by rw [Real.norm_eq_abs]; exact hΦb w Dw hw hDw _))
            have e2 : ∫ s, Y n s ∂μ = ∫ x, w x.1 ∂Λ := by
              rw [hΛ, integral_map (μ := μ ⊗ₘ K2 n) (φ := fun z => (z.2.1.2, z.2.2))
                (f := fun x : S × A => w x.1) (hmapm n).aemeasurable
                (hw.1.comp measurable_fst).aestronglyMeasurable, Measure.integral_compProd]
              · congr 1; funext s; rw [hY]
              · exact Integrable.of_bound (C := Dw)
                  ((hw.1.comp measurable_fst).comp (hmapm n)).aestronglyMeasurable
                  (Filter.Eventually.of_forall (fun q => by rw [Real.norm_eq_abs]; exact hDw _))
            have hiX : Integrable (X n) μ := Integrable.of_bound (C := C + P.β * Dw)
              (hXm n).aestronglyMeasurable (Filter.Eventually.of_forall (fun s => by
                rw [Real.norm_eq_abs, hX]
                have := hK2m n
                calc |∫ z, Φ w (z.1.2, z.2) ∂(K2 n s)| ≤ ∫ z, |Φ w (z.1.2, z.2)| ∂(K2 n s) :=
                      abs_integral_le_integral_abs
                  _ ≤ ∫ z, (C + P.β * Dw) ∂(K2 n s) := by
                      apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
                        (integrable_const _) (Filter.Eventually.of_forall (fun h => hΦb w Dw hw hDw _))
                  _ = C + P.β * Dw := by simp))
            have hiY : Integrable (Y n) μ := Integrable.of_bound (C := Dw)
              (hYm n).aestronglyMeasurable (Filter.Eventually.of_forall (fun s => by
                rw [Real.norm_eq_abs, hY]
                have := hK2m n
                calc |∫ z, w z.1.2 ∂(K2 n s)| ≤ ∫ z, |w z.1.2| ∂(K2 n s) :=
                      abs_integral_le_integral_abs
                  _ ≤ ∫ z, Dw ∂(K2 n s) := by
                      apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
                        (integrable_const _) (Filter.Eventually.of_forall (fun h => hDw _))
                  _ = Dw := by simp))
            rw [integral_sub hiX hiY, e1, e2]
            linarith
          have hμfin : IsFiniteMeasure μ := inferInstance
          have hintF : ∀ n, Integrable (fun s => P.β ^ n * (X n s - Y n s)) μ := fun n =>
            Integrable.of_bound (C := Kb * P.β ^ n)
              (((hXm n).sub (hYm n)).const_mul _).aestronglyMeasurable
              (Filter.Eventually.of_forall (fun s => by rw [Real.norm_eq_abs]; exact hdb n s))
          have hsumF : Summable (fun n => ∫ s, ‖P.β ^ n * (X n s - Y n s)‖ ∂μ) := by
            refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun s => norm_nonneg _))
              (fun n => ?_) ((summable_geometric_of_lt_one hb0 hb1).mul_left (Kb * μ.real Set.univ))
            calc ∫ s, ‖P.β ^ n * (X n s - Y n s)‖ ∂μ ≤ ∫ s, Kb * P.β ^ n ∂μ :=
                  integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
                    (integrable_const _) (Filter.Eventually.of_forall (fun s => by
                      simp only [Real.norm_eq_abs]; exact hdb n s))
              _ = Kb * μ.real Set.univ * P.β ^ n := by simp; ring
          have hint_le : ∫ s, (I P π s - w s) ∂μ ≤ 0 := by
            have : (fun s => I P π s - w s) = fun s => ∑' n, P.β ^ n * (X n s - Y n s) := funext hIeq
            rw [this, ← integral_tsum_of_summable_integral_norm hintF hsumF]
            refine tsum_nonpos (fun n => ?_)
            rw [integral_const_mul]
            exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hb0 n) (hstep n)
          have hpos : ∀ᵐ s ∂μ, 0 < I P π s - w s :=
            (ae_restrict_mem hB).mono (fun s hs => sub_pos.mpr hs)
          have hintIw : Integrable (fun s => I P π s - w s) μ :=
            Integrable.of_bound (C := Kb * (1 - P.β)⁻¹) (hIm.sub hw.1).aestronglyMeasurable
              (Filter.Eventually.of_forall (fun s => by rw [Real.norm_eq_abs]; exact hIwb s))
          have h0 : ∫ s, (I P π s - w s) ∂μ = 0 :=
            le_antisymm hint_le (integral_nonneg_of_ae (hpos.mono (fun s h => h.le)))
          have hz := (integral_eq_zero_iff_of_nonneg_ae (hpos.mono fun s h => h.le) hintIw).mp h0
          have hfalse : ∀ᵐ s ∂μ, False := by
            filter_upwards [hz, hpos] with s h1 h2
            have h1' : I P π s - w s = 0 := h1
            linarith
          have hμ0 : μ = 0 := by
            rw [← ae_eq_bot]
            exact Filter.eventually_false_iff_eq_bot.mp hfalse
          have hpB : p B = 0 := by
            have : μ Set.univ = 0 := by rw [hμ0]; rfl
            rwa [hμ, Measure.restrict_apply_univ] at this
          rw [ae_iff]
          refine measure_mono_null (fun s hs => ?_) hpB
          simp only [Set.mem_setOf_eq, not_le] at hs ⊢
          exact hs
        have hb0 := P.β_nonneg
        have hb1 := P.β_lt_one
        obtain ⟨hgen, hess⟩ := L_comb
        let F0 : ℕ → {g : S → A // Measurable g} :=
          fun _ => ⟨fun _ => Classical.arbitrary A, measurable_const⟩
        obtain ⟨Fm, -, hFm, -⟩ := hess p F0
        have hb : 0 < 1 - P.β := by linarith
        obtain ⟨f, hf⟩ := hgen Fm (ε * (1 - P.β) / 2) (by positivity)
        refine ⟨f, ?_⟩
        intro π
        have hprobf : ∀ n s, IsProbabilityMeasure (historyLaw P (stationary f).toPlan s n) := by
          intro n s
          obtain ⟨K, hK, hKs⟩ := L_kern (stationary f).toPlan n
          rw [← hKs s]; infer_instance
        have hfl := L_stat f hprobf (wF Fm) (hwBM Fm) _ (hwb Fm)
          (ε * (1 - P.β) / 2) hf
        obtain ⟨ν, hν, hνπ⟩ := L_pi π
        obtain ⟨F', hF'0, -, hF'sel⟩ := hess ν Fm
        have h1 := hνπ (wF F') (hwBM F') hF'sel
        have h2 := hFm F' hF'0
        have he : ε * (1 - P.β) / 2 / (1 - P.β) = ε / 2 := by field_simp
        have : ∀ᵐ s ∂p, ¬ (I P (stationary f).toPlan s + ε < I P π s) := by
          filter_upwards [h1, h2] with s ha hb'
          have := hfl s
          rw [he] at this
          linarith
        have := ae_iff.mp this
        simpa using this
