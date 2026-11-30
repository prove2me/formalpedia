-- Prove2me | solution 1 for RegMT.Classif.Supplement.theorem_3_26
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:29:41.28861+00:00
-- url     : https://prove2.me/submissions/e28b5872-1d67-47fc-9262-889d46b24eb8

import Mathlib
import Definitions.hex_4e.hex_18.Def_RegMT_Classif_Supplement_Kernels

open scoped ENNReal

open RegMT
open RegMT.Classif
open RegMT.Classif.Supplement

theorem solution {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] (R : RKHSData (Set.univ : Set V) H)
    {N : ℕ} (hN : 0 < N) (x : Fin N → (Set.univ : Set V)) (y : Fin N → ℝ)
    (L : ℝ → ℝ) (hconvex : ConvexOn ℝ Set.univ L) (hnonneg : ∀ t, 0 ≤ L t)
    (hlip : ∃ K, LipschitzWith K L) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (⨅ h : H, liftedReg (fun i => R.feature (x i)) y Set.univ (fun s t => L (s - t)) ρ h) =
      (⨅ β : Fin N → ℝ, kernelRegObjective (gram R x) y L ρ β) ∧
    (0 < ρ → ∃ β : Fin N → ℝ,
      kernelRegObjective (gram R x) y L ρ β = (⨅ b : Fin N → ℝ, kernelRegObjective (gram R x) y L ρ b)) ∧
    (∀ β : Fin N → ℝ,
      kernelRegObjective (gram R x) y L ρ β = (⨅ b : Fin N → ℝ, kernelRegObjective (gram R x) y L ρ b) →
      liftedReg (fun i => R.feature (x i)) y Set.univ (fun s t => L (s - t)) ρ (kernelHyp R x β) =
        (⨅ h : H, liftedReg (fun i => R.feature (x i)) y Set.univ (fun s t => L (s - t)) ρ h) ∧
      ∀ t : (Set.univ : Set V), R.eval (kernelHyp R x β) t = ∑ i, β i * R.kernel t (x i)) := by
        open MeasureTheory WassersteinDRO.Duality in (
        classical
        obtain ⟨M, hMdef⟩ : ∃ M, M = lipschitzModulus L := ⟨_, rfl⟩
        have hMfin : M ≠ ⊤ := by
          obtain ⟨K, hK⟩ := hlip
          refine ne_top_of_le_ne_top (b := (K : ℝ≥0∞)) ENNReal.coe_ne_top ?_
          rw [hMdef]
          refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
          rw [← ENNReal.ofReal_coe_nnreal]
          apply ENNReal.ofReal_le_ofReal
          have h1 := hK.dist_le_mul a b
          rw [Real.dist_eq, Real.dist_eq] at h1
          rw [Real.norm_eq_abs]
          have hpos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
          rw [div_le_iff₀ hpos]; exact h1
        obtain ⟨m, hmdef⟩ : ∃ m, m = M.toReal := ⟨_, rfl⟩
        have hm0 : 0 ≤ m := hmdef ▸ ENNReal.toReal_nonneg
        have hmM : ENNReal.ofReal m = M := by rw [hmdef, ENNReal.ofReal_toReal hMfin]
        have hLm : ∀ a b, |L a - L b| ≤ m * |a - b| := by
          intro a b
          rcases eq_or_ne a b with rfl | hab
          · simp
          have hpos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
          have h1 : ENNReal.ofReal (|L a - L b| / ‖a - b‖) ≤ M := by
            rw [hMdef]
            exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hab le_rfl))
          rw [← hmM, ENNReal.ofReal_le_ofReal_iff hm0, Real.norm_eq_abs, div_le_iff₀ hpos] at h1
          exact h1
        have hslope : ∀ c, 0 ≤ c → (c = 0 ∨ c < m) → ∃ σ D : ℝ, (σ = 1 ∨ σ = -1) ∧
            ∀ t, c * (σ * t) - D ≤ L t := by
          intro c hc0 hc
          rcases hc with rfl | hc
          · exact ⟨1, 0, Or.inl rfl, fun t => by simpa using hnonneg t⟩
          have aux : ∀ a b, a < b → c < |L a - L b| / |a - b| → ∃ σ D : ℝ, (σ = 1 ∨ σ = -1) ∧
              ∀ t, c * (σ * t) - D ≤ L t := by
            intro a b hab hq
            have hba : 0 < b - a := by linarith
            have habs : |a - b| = b - a := by rw [abs_sub_comm, abs_of_pos hba]
            rw [habs, abs_sub_comm] at hq
            have hq2 : c < |(L b - L a) / (b - a)| := by rw [abs_div, abs_of_pos hba]; exact hq
            rcases lt_abs.mp hq2 with hq | hq
            · refine ⟨1, c * b, Or.inl rfl, fun t => ?_⟩
              rcases le_or_gt t b with htb | htb
              · nlinarith [hnonneg t]
              · have := hconvex.slope_mono_adjacent (Set.mem_univ a) (Set.mem_univ t) hab htb
                have htb' : 0 < t - b := by linarith
                rw [div_le_div_iff₀ hba htb'] at this
                have h2 : (L b - L a) / (b - a) * (t - b) ≤ L t - L b := by
                  rw [div_mul_eq_mul_div, div_le_iff₀ hba]; linarith
                nlinarith [hnonneg b]
            · refine ⟨-1, -(c * a), Or.inr rfl, fun t => ?_⟩
              rcases le_or_gt a t with hat | hat
              · nlinarith [hnonneg t]
              · have := hconvex.slope_mono_adjacent (Set.mem_univ t) (Set.mem_univ b) hat hab
                have hat' : 0 < a - t := by linarith
                have h2 : L a - L t ≤ (L b - L a) / (b - a) * (a - t) := by
                  have := (div_le_iff₀ hat').mp this
                  linarith
                nlinarith [hnonneg a]
          have hlt : ENNReal.ofReal c < M := by
            rw [← hmM]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hc
          rw [hMdef] at hlt
          obtain ⟨a, ha⟩ := lt_iSup_iff.mp hlt
          obtain ⟨b, hb⟩ := lt_iSup_iff.mp ha
          obtain ⟨hab, hq⟩ := lt_iSup_iff.mp hb
          rw [Real.norm_eq_abs] at hq
          have hq' : c < |L a - L b| / |a - b| := (ENNReal.ofReal_lt_ofReal_iff'.mp hq).1
          rcases lt_or_gt_of_ne hab with h | h
          · exact aux a b h hq'
          · exact aux b a h (by rwa [abs_sub_comm (L b), abs_sub_comm b])
        have hlim : ∀ A T v : ℝ, 0 ≤ T → (∀ c, 0 ≤ c → (c = 0 ∨ c < m) → ∃ E0 : ℝ,
            ∀ ε, 0 < ε → ε < 1 → (1 - ε) * A + c * T + ε * E0 ≤ v) → A + m * T ≤ v := by
          intro A T v hT hE
          have hc : ∀ c, 0 ≤ c → (c = 0 ∨ c < m) → A + c * T ≤ v := by
            intro c hc0 hc
            obtain ⟨E0, hE0⟩ := hE c hc0 hc
            by_contra hlt
            push Not at hlt
            set g := A + c * T - v with hg
            have hgpos : 0 < g := by linarith
            set ε := min (1/2 : ℝ) (g / (2 * (|E0 - A| + 1))) with hε
            have hεpos : 0 < ε := lt_min (by norm_num) (by positivity)
            have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
            have hεg : ε * (|E0 - A| + 1) ≤ g / 2 := by
              have := min_le_right (1/2 : ℝ) (g / (2 * (|E0 - A| + 1)))
              rw [← hε, le_div_iff₀ (by positivity)] at this
              linarith
            have h1 : ε * |E0 - A| ≤ g / 2 := by nlinarith
            have h2 : -(ε * |E0 - A|) ≤ ε * (E0 - A) := by
              have := neg_abs_le (E0 - A)
              nlinarith
            have := hE0 ε hεpos hε1
            nlinarith
          rcases eq_or_lt_of_le hm0 with hm | hm
          · have := hc 0 le_rfl (Or.inl rfl); rw [← hm]; linarith
          · by_contra hlt
            push Not at hlt
            set g := A + m * T - v with hg
            have hgpos : 0 < g := by linarith
            have hT1 : 0 < T + 1 := by linarith
            have hgT : 0 < g / (T+1) := by positivity
            have := hc (max 0 (m - g / (T + 1))) (le_max_left _ _)
              (Or.inr (max_lt hm (by linarith)))
            have h3 : (m - g / (T + 1)) * T ≤ max 0 (m - g / (T + 1)) * T :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hT
            have h4 : g / (T + 1) * T < g := by
              rw [div_mul_eq_mul_div, div_lt_iff₀ hT1]; nlinarith
            nlinarith
        have hLc : Continuous L := by obtain ⟨K, hK⟩ := hlip; exact hK.continuous
        have key : ∀ (u : Fin N → H) (h : H), liftedReg u y Set.univ (fun s t => L (s - t)) ρ h =
            ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i, L (inner ℝ h (u i) - y i) +
              m * (ρ * Real.sqrt (‖h‖ ^ 2 + 1))) := by
          intro u h
          obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (‖h‖ ^ 2 + 1) := ⟨_, rfl⟩
          rw [← hr]
          have hr0 : 0 < r := by rw [hr]; positivity
          have hr2 : r ^ 2 = ‖h‖ ^ 2 + 1 := by rw [hr, Real.sq_sqrt (by positivity)]
          obtain ⟨A, hA⟩ : ∃ A, A = (N : ℝ)⁻¹ * ∑ i, L (inner ℝ h (u i) - y i) := ⟨_, rfl⟩
          rw [← hA]
          obtain ⟨f, hf⟩ : ∃ f : HP H → ℝ, f = fun z => L (inner ℝ h z.ofLp.1 - z.ofLp.2) := ⟨_, rfl⟩
          have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
          have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
          have hNt : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
          have hNinv : ENNReal.ofReal ((N : ℝ)⁻¹) = (N : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.ofReal_inv_of_pos hNpos, ENNReal.ofReal_natCast]
          have hf0 : ∀ z, 0 ≤ f z := fun z => by rw [hf]; exact hnonneg _
          have hfc : Continuous f := by
            rw [hf]; fun_prop
          have hfm : Measurable (fun z => ENNReal.ofReal (f z)) :=
            ENNReal.measurable_ofReal.comp hfc.measurable
          have hfLip : ∀ a b : HP H, f a ≤ f b + m * r * ‖a - b‖ := by
            intro a b
            have key : |(inner ℝ h a.ofLp.1 - a.ofLp.2) - (inner ℝ h b.ofLp.1 - b.ofLp.2)| ≤ r * ‖a - b‖ := by
              have e1 : (inner ℝ h a.ofLp.1 - a.ofLp.2) - (inner ℝ h b.ofLp.1 - b.ofLp.2) =
                  inner ℝ h (a - b).ofLp.1 - (a - b).ofLp.2 := by
                simp [inner_sub_right]; ring
              rw [e1]
              set w := a - b
              have hw : ‖w‖ = Real.sqrt (‖w.ofLp.1‖ ^ 2 + ‖w.ofLp.2‖ ^ 2) := WithLp.prod_norm_eq_of_L2 w
              have h1 : |inner ℝ h w.ofLp.1 - w.ofLp.2| ≤ ‖h‖ * ‖w.ofLp.1‖ + ‖w.ofLp.2‖ := by
                refine (abs_sub _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (le_of_eq ?_))
                rfl
              refine h1.trans ?_
              rw [hw, hr, ← Real.sqrt_mul (by positivity)]
              apply Real.le_sqrt_of_sq_le
              nlinarith [sq_nonneg (‖h‖ * ‖w.ofLp.2‖ - ‖w.ofLp.1‖), norm_nonneg h, norm_nonneg w.ofLp.1,
                norm_nonneg w.ofLp.2]
            have := hLm (inner ℝ h a.ofLp.1 - a.ofLp.2) (inner ℝ h b.ofLp.1 - b.ofLp.2)
            rw [hf]; simp only
            have h3 := mul_le_mul_of_nonneg_left key hm0
            have h4 := le_abs_self (L (inner ℝ h a.ofLp.1 - a.ofLp.2) - L (inner ℝ h b.ofLp.1 - b.ofLp.2))
            nlinarith
          have hfξ : ∀ i, f (pairSample u y i) = L (inner ℝ h (u i) - y i) := fun i => by
            rw [hf]; simp [pairSample]
          have hAe : ENNReal.ofReal A = (N : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (f (pairSample u y i)) := by
            rw [hA, ENNReal.ofReal_mul (by positivity), hNinv,
              ENNReal.ofReal_sum_of_nonneg (fun i _ => hnonneg _)]
            simp_rw [hfξ]
          have hEP : expected (empiricalDistribution (pairSample u y)) f = ENNReal.ofReal A := by
            rw [hAe]; unfold expected empiricalDistribution
            rw [lintegral_smul_measure, lintegral_finsetSum_measure]
            simp_rw [lintegral_dirac]
            rfl
          have hset : jointSupport (Set.univ : Set H) (Set.univ : Set ℝ) = Set.univ := by
            ext z; simp [jointSupport]
          have hW : ∀ Q P : Measure (HP H), wassersteinDistance 1 Q P =
              ⨅ (π : Measure (HP H × HP H)) (_ : π.map Prod.fst = Q ∧ π.map Prod.snd = P),
                ∫⁻ x, ENNReal.ofReal ‖x.1 - x.2‖ ∂π := by
            intro Q P; unfold wassersteinDistance; simp only [Real.rpow_one, ne_eq, one_ne_zero,
              not_false_eq_true, div_self, ENNReal.rpow_one]
          have hcoup : ∀ Q (π : Measure (HP H × HP H)), π.map Prod.fst = Q →
              π.map Prod.snd = empiricalDistribution (pairSample u y) →
              expected Q f ≤ ENNReal.ofReal A + ENNReal.ofReal (m * r) * ∫⁻ x, ENNReal.ofReal ‖x.1 - x.2‖ ∂π := by
            intro Q π h1 h2
            have hfm2 : Measurable fun x : HP H × HP H => ENNReal.ofReal (f x.2) := hfm.comp measurable_snd
            unfold expected
            rw [← h1, lintegral_map hfm measurable_fst, ← hEP, ← h2]
            unfold expected
            rw [lintegral_map hfm measurable_snd, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ← lintegral_add_left hfm2 (fun x => ENNReal.ofReal (m*r) * ENNReal.ofReal ‖x.1-x.2‖)]
            refine lintegral_mono fun x => ?_
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (hf0 _) (by positivity)]
            exact ENNReal.ofReal_le_ofReal (hfLip x.1 x.2)
          have hup : ∀ Q ∈ ambiguitySet ρ 1 (jointSupport (Set.univ : Set H) (Set.univ : Set ℝ))
              (empiricalDistribution (pairSample u y)), expected Q f ≤ ENNReal.ofReal (A + m * (ρ * r)) := by
            intro Q hQ
            obtain ⟨-, -, hQW⟩ := hQ
            rw [hW] at hQW
            refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
            set ρ' := ρ + δ / (m * r + 1) with hρ'
            have hδ' : (0:ℝ) < δ := hδ
            have hmr : 0 ≤ m * r := by positivity
            have hlt : ENNReal.ofReal ρ < ENNReal.ofReal ρ' :=
              (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by rw [hρ']; linarith [show (0:ℝ) < δ/(m*r+1) by positivity])
            obtain ⟨π, hπ⟩ := iInf_lt_iff.mp (lt_of_le_of_lt hQW hlt)
            obtain ⟨⟨h1, h2⟩, hπ⟩ := iInf_lt_iff.mp hπ
            refine (hcoup Q π h1 h2).trans ?_
            calc ENNReal.ofReal A + ENNReal.ofReal (m * r) * ∫⁻ x, ENNReal.ofReal ‖x.1 - x.2‖ ∂π
                ≤ ENNReal.ofReal A + ENNReal.ofReal (m * r) * ENNReal.ofReal ρ' := by gcongr
              _ = ENNReal.ofReal (A + m * (ρ * r)) + ENNReal.ofReal (m * r * (δ / (m * r + 1))) := by
                  have hA0 : 0 ≤ A := by rw [hA]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hnonneg _)
                  rw [← ENNReal.ofReal_mul hmr, ← ENNReal.ofReal_add hA0 (by positivity),
                    ← ENNReal.ofReal_add (by positivity) (by positivity)]
                  congr 1; rw [hρ']; ring
              _ ≤ ENNReal.ofReal (A + m * (ρ * r)) + δ := by
                  gcongr
                  rw [← ENNReal.ofReal_coe_nnreal]
                  apply ENNReal.ofReal_le_ofReal
                  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
                  nlinarith
          have hV := iSup₂_le hup
          unfold liftedReg normRisk
          have hfe : (fun z : HP H => (fun s t => L (s - t)) (inner ℝ h z.ofLp.1) z.ofLp.2) = f := by rw [hf]
          rw [hfe]
          apply le_antisymm hV
          have hVt := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hV
          rw [ENNReal.ofReal_le_iff_le_toReal hVt]
          apply hlim A (ρ*r) _ (by positivity)
          intro c hc0 hc
          obtain ⟨σ, D, hσ, hL⟩ := hslope c hc0 hc
          refine ⟨(N:ℝ)⁻¹ * ∑ i, (c * (σ * (inner ℝ h (u i) - y i)) - D), fun ε hε hε1 => ?_⟩
          rw [← ENNReal.ofReal_le_iff_le_toReal hVt]
          have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
          obtain ⟨d, hd⟩ : ∃ d : HP H, d = WithLp.toLp 2 ((σ / r) • h, -(σ / r)) := ⟨_, rfl⟩
          have hdn : ‖d‖ = 1 := by
            rw [WithLp.prod_norm_eq_of_L2, hd]
            simp only [WithLp.fst, WithLp.snd, norm_smul, norm_neg, Real.norm_eq_abs]
            have : (σ / r) ^ 2 * ‖h‖ ^ 2 + (σ / r) ^ 2 = 1 := by
              rw [div_pow, hσ2]; field_simp; linarith [hr2]
            simp only [mul_pow, sq_abs, this, Real.sqrt_one]
          obtain ⟨δv, hδv⟩ : ∃ δv : HP H, δv = (ρ / ε) • d := ⟨_, rfl⟩
          have hδn : ‖δv‖ = ρ / ε := by
            rw [hδv, norm_smul, hdn, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_one]
          have hfδ : ∀ i, f (pairSample u y i + δv) = L (inner ℝ h (u i) - y i + ρ / ε * (σ * r)) := by
            intro i
            rw [hf, hδv, hd]
            simp only [pairSample, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_toLp, Prod.fst_add,
              Prod.snd_add, Prod.smul_fst, Prod.smul_snd, inner_add_right, inner_smul_right,
              real_inner_self_eq_norm_sq, smul_eq_mul]
            congr 1
            have : ‖h‖ ^ 2 = r ^ 2 - 1 := by linarith
            rw [this]; field_simp; ring
          obtain ⟨Q, hQ⟩ : ∃ Q : Measure (HP H), Q = ∑ i, (N:ℝ≥0∞)⁻¹ • (ENNReal.ofReal (1 - ε) •
              Measure.dirac (pairSample u y i) + ENNReal.ofReal ε • Measure.dirac (pairSample u y i + δv)) :=
            ⟨_, rfl⟩
          obtain ⟨π, hπ⟩ : ∃ π : Measure (HP H × HP H), π = ∑ i, (N:ℝ≥0∞)⁻¹ • (ENNReal.ofReal (1 - ε) •
              Measure.dirac (pairSample u y i, pairSample u y i) +
              ENNReal.ofReal ε • Measure.dirac (pairSample u y i + δv, pairSample u y i)) := ⟨_, rfl⟩
          have hsum1 : ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε = 1 := by
            rw [← ENNReal.ofReal_add (by linarith) hε.le]; simp
          have hNsum : ∑ _i : Fin N, (N:ℝ≥0∞)⁻¹ = 1 := by
            simp [Finset.sum_const, ENNReal.mul_inv_cancel hN0 hNt]
          have hfst : π.map Prod.fst = Q := by
            ext s hs
            rw [Measure.map_apply measurable_fst hs, hπ, hQ]
            simp [Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (measurable_fst hs), Set.indicator] <;> rfl
          have hsnd : π.map Prod.snd = empiricalDistribution (pairSample u y) := by
            ext s hs
            rw [Measure.map_apply measurable_snd hs, hπ, empiricalDistribution]
            simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, Measure.add_apply,
              Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (measurable_snd hs), smul_eq_mul]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : pairSample u y i ∈ s <;> simp [Set.indicator, hi, ← mul_add, hsum1]
          have hQmem : Q ∈ ambiguitySet ρ 1 (jointSupport (Set.univ : Set H) (Set.univ : Set ℝ))
              (empiricalDistribution (pairSample u y)) := by
            refine ⟨?_, ?_, ?_⟩
            · rw [hQ]
              simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, Measure.add_apply,
                measure_univ, smul_eq_mul, mul_one, hsum1, hNsum]
            · rw [hset, Set.compl_univ, measure_empty]
            · rw [hW]
              refine iInf₂_le_of_le π ⟨hfst, hsnd⟩ (le_of_eq ?_)
              rw [hπ, lintegral_finsetSum_measure]
              simp_rw [lintegral_smul_measure, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
              simp only [smul_eq_mul, sub_self, norm_zero, ENNReal.ofReal_zero, mul_zero, zero_add, add_sub_cancel_left, hδn]
              rw [← ENNReal.ofReal_mul hε.le, mul_div_cancel₀ _ hε.ne', ← Finset.sum_mul, hNsum, one_mul]
          refine le_trans ?_ (le_iSup₂ (f := fun Q _ => expected Q f) Q hQmem)
          have hEQ : expected Q f = ∑ i, ENNReal.ofReal ((N:ℝ)⁻¹ * ((1 - ε) * L (inner ℝ h (u i) - y i) +
              ε * L (inner ℝ h (u i) - y i + ρ / ε * (σ * r)))) := by
            rw [hQ]; unfold expected; rw [lintegral_finsetSum_measure]
            simp_rw [lintegral_smul_measure, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hfξ, hfδ, ENNReal.ofReal_mul (by positivity), hNinv,
              ENNReal.ofReal_add (mul_nonneg (by linarith) (hnonneg _)) (mul_nonneg hε.le (hnonneg _)),
              ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul hε.le]
            rfl
          rw [hEQ, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (by positivity)
            (add_nonneg (mul_nonneg (by linarith) (hnonneg _)) (mul_nonneg hε.le (hnonneg _))))]
          apply ENNReal.ofReal_le_ofReal
          have hLHS : (1 - ε) * A + c * (ρ * r) + ε * ((N:ℝ)⁻¹ * ∑ i, (c * (σ * (inner ℝ h (u i) - y i)) - D)) =
              ∑ i, (N:ℝ)⁻¹ * ((1 - ε) * L (inner ℝ h (u i) - y i) + c * (ρ * r) +
                ε * (c * (σ * (inner ℝ h (u i) - y i)) - D)) := by
            rw [hA]
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            field_simp
          rw [hLHS]
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 := hL (inner ℝ h (u i) - y i + ρ / ε * (σ * r))
          have h2 : ε * (c * (σ * (inner ℝ h (u i) - y i + ρ / ε * (σ * r))) - D) =
              ε * (c * (σ * (inner ℝ h (u i) - y i)) - D) + c * (ρ * r) := by
            have : ε * (ρ / ε) = ρ := mul_div_cancel₀ _ hε.ne'
            calc _ = ε * (c * (σ * (inner ℝ h (u i) - y i)) - D) + c * (ε * (ρ / ε)) * σ ^ 2 * r := by ring
              _ = _ := by rw [this, hσ2]; ring
          have h3 := mul_le_mul_of_nonneg_left h1 hε.le
          linarith
        obtain ⟨G, hG⟩ : ∃ G : H → ℝ, G = fun h => (N : ℝ)⁻¹ * ∑ i, L (inner ℝ h (R.feature (x i)) - y i) +
            m * (ρ * Real.sqrt (‖h‖ ^ 2 + 1)) := ⟨_, rfl⟩
        have hkey : ∀ h, liftedReg (fun i => R.feature (x i)) y Set.univ (fun s t => L (s - t)) ρ h =
            ENNReal.ofReal (G h) := fun h => by rw [key, hG]
        have hinner : ∀ (β : Fin N → ℝ) i, inner ℝ (kernelHyp R x β) (R.feature (x i)) =
            ∑ j, gram R x i j * β j := by
          intro β i
          unfold kernelHyp gram
          rw [sum_inner]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [real_inner_smul_left, R.rkhs.1, real_inner_comm, mul_comm]
        have hnorm : ∀ β : Fin N → ℝ, ‖kernelHyp R x β‖ ^ 2 = kernelQuadratic (gram R x) β := by
          intro β
          rw [← real_inner_self_eq_norm_sq]
          unfold kernelQuadratic kernelHyp
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [real_inner_smul_right, gram, R.rkhs.1]; ring
        have hobj : ∀ β, kernelRegObjective (gram R x) y L ρ β = ENNReal.ofReal (G (kernelHyp R x β)) := by
          intro β
          unfold kernelRegObjective
          rw [hG, ← hMdef, ← hmM, ← ENNReal.ofReal_mul hρ, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hnonneg _))
              (by positivity)]
          congr 1
          simp only [hinner, hnorm]
          ring
        have hGmono : ∀ h h' : H, (∀ i, inner ℝ h (R.feature (x i)) = inner ℝ h' (R.feature (x i))) →
            ‖h‖ ≤ ‖h'‖ → G h ≤ G h' := by
          intro h h' hi hn
          rw [hG]; simp only [hi]
          have : Real.sqrt (‖h‖ ^ 2 + 1) ≤ Real.sqrt (‖h'‖ ^ 2 + 1) := by
            apply Real.sqrt_le_sqrt; nlinarith [norm_nonneg h]
          have := mul_le_mul_of_nonneg_left this hρ
          have := mul_le_mul_of_nonneg_left this hm0
          linarith
        obtain ⟨S, hS⟩ : ∃ S : Submodule ℝ H, S = Submodule.span ℝ (Set.range fun i => R.feature (x i)) :=
          ⟨_, rfl⟩
        haveI hSfin : FiniteDimensional ℝ S := by
          rw [hS]; exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
        haveI hSproj : S.HasOrthogonalProjection := inferInstance
        haveI hSprop : ProperSpace S := FiniteDimensional.proper_real S
        have hmemS : ∀ β, kernelHyp R x β ∈ S := fun β =>
          Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hS ▸ Submodule.subset_span ⟨i, rfl⟩)
        have hproj : ∀ h : H, ∃ β, G (kernelHyp R x β) ≤ G h := by
          intro h
          obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
            (by rw [← hS]; exact S.starProjection_apply_mem h)
          have hk : kernelHyp R x β = S.starProjection h := hβ
          refine ⟨β, hGmono _ _ (fun i => ?_) ?_⟩
          · have := S.starProjection_inner_eq_zero h (R.feature (x i)) (hS ▸ Submodule.subset_span ⟨i, rfl⟩)
            rw [inner_sub_left] at this
            rw [hk]; linarith
          · rw [hk]; exact S.norm_starProjection_apply_le h
        have part1 : (⨅ h : H, liftedReg (fun i => R.feature (x i)) y Set.univ (fun s t => L (s - t)) ρ h) =
            (⨅ β : Fin N → ℝ, kernelRegObjective (gram R x) y L ρ β) := by
          apply le_antisymm
          · exact le_iInf fun β => (iInf_le _ (kernelHyp R x β)).trans (by rw [hkey, hobj])
          · refine le_iInf fun h => ?_
            obtain ⟨β, hβ⟩ := hproj h
            exact (iInf_le _ β).trans (by rw [hobj, hkey]; exact ENNReal.ofReal_le_ofReal hβ)
        refine ⟨part1, ?_, ?_⟩
        · intro hρpos
          have hmin : ∃ β, ∀ b, G (kernelHyp R x β) ≤ G (kernelHyp R x b) := by
            rcases eq_or_lt_of_le hm0 with hm | hm
            · refine ⟨0, fun b => le_of_eq ?_⟩
              have hconst : ∀ t, L t = L 0 := fun t => by
                have := hLm t 0; rw [← hm, zero_mul] at this
                exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
              rw [hG]; simp only [hconst, ← hm, zero_mul]
            · have hGc : Continuous G := by rw [hG]; fun_prop
              have hGlow : ∀ h, m * ρ * ‖h‖ ≤ G h := by
                intro h
                have h1 : ‖h‖ ≤ Real.sqrt (‖h‖ ^ 2 + 1) := Real.le_sqrt_of_sq_le (by linarith)
                have h2 : 0 ≤ (N : ℝ)⁻¹ * ∑ i, L (inner ℝ h (R.feature (x i)) - y i) :=
                  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hnonneg _)
                rw [hG]; simp only
                have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hm0 hρ)
                nlinarith
              have hG0 : 0 ≤ G 0 := le_trans (by simp) (hGlow 0)
              set R0 := G 0 / (m * ρ) with hR0
              have hmρ : 0 < m * ρ := mul_pos hm hρpos
              have hR0nn : 0 ≤ R0 := div_nonneg hG0 hmρ.le
              obtain ⟨p, hpK, hpmin⟩ := (isCompact_closedBall (0 : S) R0).exists_isMinOn
                ⟨0, Metric.mem_closedBall_self hR0nn⟩ (hGc.comp continuous_subtype_val).continuousOn
              obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
                (by rw [← hS]; exact p.2)
              have hk : kernelHyp R x β = (p : H) := hβ
              refine ⟨β, fun b => ?_⟩
              rw [hk]
              set q : S := ⟨kernelHyp R x b, hmemS b⟩
              by_cases hq : ‖q‖ ≤ R0
              · exact hpmin (Metric.mem_closedBall.mpr (by simpa using hq))
              · push Not at hq
                have h0 : G (p : H) ≤ G 0 := hpmin (Metric.mem_closedBall_self hR0nn)
                have h1 := hGlow (kernelHyp R x b)
                have h2 : ‖kernelHyp R x b‖ = ‖q‖ := rfl
                have h3 : m * ρ * R0 = G 0 := by rw [hR0]; field_simp
                have h4 : m * ρ * R0 < m * ρ * ‖q‖ := mul_lt_mul_of_pos_left hq hmρ
                rw [h2] at h1
                linarith
          obtain ⟨β, hβ⟩ := hmin
          refine ⟨β, le_antisymm (le_iInf fun b => ?_) (iInf_le _ β)⟩
          rw [hobj, hobj]; exact ENNReal.ofReal_le_ofReal (hβ b)
        · intro β hβ
          refine ⟨?_, fun t => ?_⟩
          · rw [hkey, ← hobj, hβ, part1]
          · rw [R.rkhs.2, kernelHyp, sum_inner]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [real_inner_smul_left, R.rkhs.1, real_inner_comm])
