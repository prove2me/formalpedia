-- Prove2me | solution 1 for NonlinSSD.DualFunctional.Supplement.theorem_3_strong_duality
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:41:00.179509+00:00
-- url     : https://prove2.me/submissions/eb332be5-4207-46ee-9f23-ad5b5939d503

import Mathlib
import Definitions.hex_39.hex_2e.Def_NonlinSSD_DualFunctional_Supplement_TotalDual

open NonlinSSD
open NonlinSSD.DualFunctional
open NonlinSSD.DualFunctional.Supplement

open MeasureTheory
open NonlinSSD.Optimality
set_option maxHeartbeats 0

/-- Theorem 3, pp. 11–12: dual attainment, equality of attained optimal values,
and conditional recovery from every dual optimizer. The arbitrary primal optimizer
(z₀,X₀) names the finite common value; no gap or dual attainment is assumed.
The utility class inherits the published correction c ≥ 0 on p. 7. -/
theorem solution
    {Ω 𝒵 : Type*} [MeasurableSpace Ω]
    [AddCommGroup 𝒵] [Module ℝ 𝒵] [TopologicalSpace 𝒵]
    [IsTopologicalAddGroup 𝒵] [ContinuousSMul ℝ 𝒵]
    [LocallyConvexSpace ℝ 𝒵] [T2Space 𝒵]
    [TopologicalSpace.SeparableSpace 𝒵]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    (pr : Problem Ω 𝒵 P m) (hdom : pr.UniformDominance)
    (z₀ : 𝒵) (X₀ : Fin m → Ω → ℝ) (hopt : pr.IsOptimal z₀ X₀) :
    (∃ (u : Fin m → ℝ → ℝ) (θ : Fin m → Ω → ℝ),
      IsDualOptimal pr u θ) ∧
    (∀ (u : Fin m → ℝ → ℝ) (θ : Fin m → Ω → ℝ),
      IsDualOptimal pr u θ →
      totalDual pr u θ = ((∫ ω, pr.H z₀ ω ∂P : ℝ) : EReal)) ∧
    (∀ (u : Fin m → ℝ → ℝ) (θ : Fin m → Ω → ℝ),
      IsDualOptimal pr u θ →
      ∀ (z : 𝒵) (X : Fin m → Ω → ℝ),
      pr.MaximizesL z X u θ → pr.Dominates X →
      (∀ i, X i ≤ᵐ[P] pr.G i z) →
      pr.Complementary z X u θ → pr.IsOptimal z X) := by
          exact (by
          have hslope : ∀ (a b : ℝ) (v : ℝ → ℝ), v ∈ U1 a b →
              ∃ c : ℝ, 0 ≤ c ∧ (∀ s t : ℝ, s ≤ t → 0 ≤ v t - v s ∧ v t - v s ≤ c * (t - s)) ∧
                ∀ t ≤ a, v t = v a + c * (t - a) := by
            intro a b v hv
            obtain ⟨hconc, hmono, -, c, hc0, hlin⟩ := hv
            refine ⟨c, hc0, fun s t hst => ⟨sub_nonneg.mpr (hmono hst), ?_⟩, hlin⟩
            rcases eq_or_lt_of_le hst with h | h
            · subst h; simp
            set r := min s a - 1 with hr
            have hrs : r < s := by have := min_le_left s a; linarith
            have hra : r ≤ a := by have := min_le_right s a; linarith
            have h1 := hconc.slope_anti_adjacent (Set.mem_univ (r - 1)) (Set.mem_univ s)
              (by linarith : r - 1 < r) hrs
            have h2 := hconc.slope_anti_adjacent (Set.mem_univ r) (Set.mem_univ t) hrs h
            have e1 : v r = v a + c * (r - a) := hlin r hra
            have e2 : v (r - 1) = v a + c * (r - 1 - a) := hlin (r - 1) (by linarith)
            have hc : (v r - v (r - 1)) / (r - (r - 1)) = c := by
              rw [e1, e2]; field_simp; ring
            rw [hc] at h1
            have h3 : (v t - v s) / (t - s) ≤ c := le_trans h2 h1
            rwa [div_le_iff₀ (by linarith)] at h3
          have hint1 : ∀ (a b : ℝ) (w : ℝ → ℝ), w ∈ U1 a b → ∀ (X : Ω → ℝ),
              Integrable X P → Integrable (fun ω => w (X ω)) P := by
            intro a b w hw X hX
            obtain ⟨c, hc0, hc, -⟩ := hslope _ _ _ hw
            have hlip : ∀ s t, |w s - w t| ≤ c * |s - t| := by
              intro s t
              rcases le_total s t with h | h
              · obtain ⟨h1, h2⟩ := hc s t h
                rw [abs_sub_comm (w s), abs_of_nonneg h1, abs_sub_comm s, abs_of_nonneg (by linarith)]
                exact h2
              · obtain ⟨h1, h2⟩ := hc t s h
                rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]
                exact h2
            have hcont : Continuous (w) := by
              have : LipschitzWith (Real.toNNReal c) (w) := by
                apply LipschitzWith.of_dist_le_mul
                intro s t
                rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hc0]
                exact hlip s t
              exact this.continuous
            refine Integrable.mono' ((integrable_const |w 0|).add (hX.norm.const_mul c))
              (hcont.comp_aestronglyMeasurable hX.aestronglyMeasurable) ?_
            refine Filter.Eventually.of_forall (fun ω => ?_)
            simp only [Real.norm_eq_abs, Pi.add_apply]
            have := hlip (X ω) 0
            have h' : |w (X ω)| ≤ |w 0| + |w (X ω) - w 0| := by
              have := abs_add_le (w 0) (w (X ω) - w 0); simp at this; linarith [this]
            simp only [sub_zero] at this
            linarith
          have hint : ∀ (u : Fin m → ℝ → ℝ), pr.UtilityAdmissible u → ∀ i (X : Ω → ℝ),
              Integrable X P → Integrable (fun ω => u i (X ω)) P :=
            fun u hu i X hX => hint1 _ _ _ (hu i) X hX
          have hθint : ∀ (θ : Fin m → Ω → ℝ), pr.MultiplierAdmissible θ → ∀ i (f : Ω → ℝ),
              Integrable f P → Integrable (fun ω => θ i ω * f ω) P := by
            intro θ hθ i f hf
            have := hf.mul_of_top_left (hθ.1 i)
            exact this.congr (Filter.Eventually.of_forall fun ω => by simp [mul_comm])
          have hLcomp : ∀ u θ z X, pr.UtilityAdmissible u → pr.MultiplierAdmissible θ →
              (∀ i, Integrable (X i) P) → pr.Complementary z X u θ →
              pr.L z X u θ = ∫ ω, pr.H z ω ∂P := by
            intro u θ z X hu hθ hX hc
            unfold Problem.L
            have hae : (fun ω => pr.H z ω + ∑ i : Fin m,
                (u i (X i ω) - u i (pr.Y i ω) + θ i ω * (pr.G i z ω - X i ω))) =ᵐ[P]
                (fun ω => pr.H z ω + ∑ i : Fin m, (u i (X i ω) - u i (pr.Y i ω))) := by
              have : ∀ᵐ ω ∂P, ∀ i, θ i ω * (X i ω - pr.G i z ω) = 0 :=
                ae_all_iff.mpr (fun i => hc.2 i)
              filter_upwards [this] with ω hω
              congr 1
              refine Finset.sum_congr rfl (fun i _ => ?_)
              have := hω i
              have : θ i ω * (pr.G i z ω - X i ω) = 0 := by linarith [this, mul_sub (θ i ω) (X i ω) (pr.G i z ω), mul_sub (θ i ω) (pr.G i z ω) (X i ω)]
              rw [this, add_zero]
            rw [integral_congr_ae hae, integral_add (pr.H_integrable z)]
            · rw [integral_finsetSum]
              · have : ∀ i ∈ (Finset.univ : Finset (Fin m)),
                    ∫ ω, (u i (X i ω) - u i (pr.Y i ω)) ∂P = 0 := by
                  intro i _
                  rw [integral_sub (hint u hu i _ (hX i)) (hint u hu i _ (pr.Y_integrable i)), hc.1 i, sub_self]
                rw [Finset.sum_eq_zero this, add_zero]
              · intro i _
                exact (hint u hu i _ (hX i)).sub (hint u hu i _ (pr.Y_integrable i))
            · exact integrable_finsetSum _ (fun i _ =>
                (hint u hu i _ (hX i)).sub (hint u hu i _ (pr.Y_integrable i)))
          have hTD : ∀ u θ z X, pr.MaximizesL z X u θ → totalDual pr u θ = ((pr.L z X u θ : ℝ) : EReal) := by
            intro u θ z X hmax
            apply le_antisymm
            · unfold totalDual
              refine iSup₂_le (fun z' hz' => iSup₂_le (fun X' hX' => ?_))
              exact EReal.coe_le_coe_iff.mpr (hmax.2.2 z' hz' X' hX')
            · unfold totalDual
              exact le_iSup₂_of_le (f := fun z' (_ : z' ∈ pr.Z) => ⨆ (X' : Fin m → Ω → ℝ)
                (_ : ∀ i, Integrable (X' i) P), ((pr.L z' X' u θ : ℝ) : EReal)) z hmax.1
                (le_iSup₂_of_le (f := fun (X' : Fin m → Ω → ℝ) (_ : ∀ i, Integrable (X' i) P) =>
                  ((pr.L z X' u θ : ℝ) : EReal)) X hmax.2.1 le_rfl)
          have hTDge : ∀ u θ z X, (∀ i, Integrable (X i) P) → z ∈ pr.Z →
              ((pr.L z X u θ : ℝ) : EReal) ≤ totalDual pr u θ := by
            intro u θ z X hX hz
            unfold totalDual
            exact le_iSup₂_of_le (f := fun z' (_ : z' ∈ pr.Z) => ⨆ (X' : Fin m → Ω → ℝ)
                (_ : ∀ i, Integrable (X' i) P), ((pr.L z' X' u θ : ℝ) : EReal)) z hz
                (le_iSup₂_of_le (f := fun (X' : Fin m → Ω → ℝ) (_ : ∀ i, Integrable (X' i) P) =>
                  ((pr.L z X' u θ : ℝ) : EReal)) X hX le_rfl)
          have hF2 : ∀ X : Ω → ℝ, Integrable X P → ∀ η : ℝ, F2 P X η = ∫ ω, max (η - X ω) 0 ∂P := by
            intro X hX η
            have hint : Integrable (fun ω => max (η - X ω) 0) P :=
              ((integrable_const η).sub hX).sup (integrable_const 0)
            rw [hint.integral_eq_integral_meas_le (Filter.Eventually.of_forall fun ω => le_max_right _ _)]
            have h1 : ∫ t in Set.Ioi (0:ℝ), P.real {a | t ≤ max (η - X a) 0}
                = ∫ t in Set.Ioi (0:ℝ), P.real {a | X a ≤ η - t} := by
              refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
              congr 1
              ext ω
              simp only [Set.mem_ofPred_eq]
              have ht' : (0:ℝ) < t := ht
              constructor
              · intro h
                rcases le_total (η - X ω) 0 with h' | h'
                · rw [max_eq_right h'] at h; linarith
                · rw [max_eq_left h'] at h; linarith
              · intro h
                exact le_trans (by linarith) (le_max_left _ _)
            rw [h1, F2, integral_Iic_eq_integral_Iio]
            rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio]
            rw [← integral_sub_left_eq_self (fun ξ => (Set.Iio η).indicator (fun ξ => P.real {ω | X ω ≤ ξ}) ξ) volume η]
            congr 1
            ext t
            simp only [Set.indicator, Set.mem_Ioi, Set.mem_Iio]
            by_cases h : 0 < t
            · simp [h, show η - t < η by linarith]
            · simp [h, show ¬ (η - t < η) by intro h'; apply h; linarith]
          have hU1 : ∀ (a b : ℝ), a ≤ b → ∀ v ∈ U1 a b, ∀ (X Y : Ω → ℝ), Integrable X P → Integrable Y P →
              (∀ η ∈ Set.Icc a b, F2 P X η ≤ F2 P Y η) →
              ∫ ω, v (Y ω) ∂P ≤ ∫ ω, v (X ω) ∂P := by
            intro a b hab v hv X Y hX hY hd
            obtain ⟨c, hc0, hc, hlin⟩ := hslope a b v hv
            have hconc := hv.1
            have hvb : ∀ t, b ≤ t → v t = 0 := hv.2.2.1
            have hvX := hint1 a b v hv X hX
            have hvY := hint1 a b v hv Y hY
            have hmin : ∀ (Z : Ω → ℝ), Integrable Z P → ∀ η, Integrable (fun ω => min (Z ω) η) P :=
              fun Z hZ η => hZ.inf (integrable_const η)
            have hEmin : ∀ (Z : Ω → ℝ), Integrable Z P → ∀ η,
                ∫ ω, min (Z ω) η ∂P = η - F2 P Z η := by
              intro Z hZ η
              rw [hF2 Z hZ η]
              have : (fun ω => min (Z ω) η) = fun ω => η - max (η - Z ω) 0 := by
                ext ω; rcases le_total (Z ω) η with h | h
                · rw [min_eq_left h, max_eq_left (by linarith)]; ring
                · rw [min_eq_right h, max_eq_right (by linarith)]; ring
              have hi2 : Integrable (fun ω => max (η - Z ω) 0) P :=
                ((integrable_const η).sub hZ).sup (integrable_const 0)
              rw [this, integral_sub (integrable_const η) hi2]
              simp
            apply le_of_forall_pos_le_add
            intro ε hε
            obtain ⟨N, hN⟩ := exists_nat_gt (c * (b - a) * 2 / ε)
            have hNpos : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
            obtain ⟨h, hhdef⟩ : ∃ h : ℝ, h = (b - a) / N := ⟨_, rfl⟩
            have hh0 : 0 ≤ h := by rw [hhdef]; exact div_nonneg (by linarith) hNpos.le
            have hch : 2 * (c * h) ≤ ε := by
              have e : 2 * (c * h) = (c * (b - a) * 2) / N := by rw [hhdef]; ring
              rw [e, div_le_iff₀ hNpos]
              rw [div_lt_iff₀ hε] at hN
              linarith
            obtain ⟨tt, htt⟩ : ∃ tt : ℕ → ℝ, ∀ k, tt k = a + k * h := ⟨_, fun _ => rfl⟩
            obtain ⟨σ, hσd⟩ : ∃ σ : ℕ → ℝ, ∀ k, σ k = (v (tt (k+1)) - v (tt k)) / h :=
              ⟨_, fun _ => rfl⟩
            have hstep : ∀ k, tt (k+1) - tt k = h := by intro k; rw [htt, htt]; push_cast; ring
            have httN : tt N = b := by
              rw [htt, hhdef]; field_simp; ring
            have htt_mem : ∀ k, k ≤ N → tt k ∈ Set.Icc a b := by
              intro k hk
              rw [htt]
              constructor
              · have : (0:ℝ) ≤ k * h := mul_nonneg (Nat.cast_nonneg k) hh0
                linarith
              · have h1 : (k:ℝ) * h ≤ N * h :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh0
                have h2 : (N:ℝ) * h = b - a := by rw [hhdef]; field_simp
                linarith
            have hσ : ∀ k, 0 ≤ σ k ∧ σ k ≤ c := by
              intro k
              rcases hh0.eq_or_lt with h0 | hpos
              · rw [hσd, ← h0, div_zero]; exact ⟨le_rfl, hc0⟩
              · obtain ⟨h1, h2⟩ := hc (tt k) (tt (k+1)) (by linarith [hstep k])
                rw [hstep k] at h2
                rw [hσd]
                exact ⟨div_nonneg h1 hpos.le, by rw [div_le_iff₀ hpos]; exact h2⟩
            have hσmono : ∀ k, σ (k+1) ≤ σ k := by
              intro k
              rcases hh0.eq_or_lt with h0 | hpos
              · rw [hσd, hσd, ← h0, div_zero, div_zero]
              · have := hconc.slope_anti_adjacent (Set.mem_univ (tt k)) (Set.mem_univ (tt (k+1+1)))
                  (by linarith [hstep k] : tt k < tt (k+1)) (by linarith [hstep (k+1)])
                rw [hstep (k+1), hstep k] at this
                rw [hσd, hσd]; exact this
            obtain ⟨W, hW⟩ : ∃ W : ℕ → ℝ → ℝ, ∀ j t, W j t = v a + c * (min t a - a) +
                ∑ k ∈ Finset.range j, σ k * (min t (tt (k+1)) - min t (tt k)) := ⟨_, fun _ _ => rfl⟩
            have hWind : ∀ j, j ≤ N → (∀ t, t ≤ tt j → |W j t - v t| ≤ c * h) ∧
                (∀ t, tt j ≤ t → W j t = v (tt j)) := by
              intro j
              induction j with
              | zero =>
                intro _
                have ht0 : tt 0 = a := by rw [htt]; simp
                rw [ht0]
                refine ⟨fun t ht => ?_, fun t ht => ?_⟩
                · rw [hW, Finset.sum_range_zero, min_eq_left ht, hlin t ht]
                  simp; positivity
                · rw [hW, Finset.sum_range_zero, min_eq_right ht]; ring
              | succ j ih =>
                intro hj
                obtain ⟨h1, h2⟩ := ih (by omega)
                have hrec : ∀ t, W (j+1) t = W j t + σ j * (min t (tt (j+1)) - min t (tt j)) := by
                  intro t; rw [hW, hW, Finset.sum_range_succ]; ring
                have hs := hstep j
                obtain ⟨hσ0, hσc⟩ := hσ j
                refine ⟨fun t ht => ?_, fun t ht => ?_⟩
                · rcases le_total t (tt j) with htj | htj
                  · rw [hrec, min_eq_left ht, min_eq_left htj, sub_self, mul_zero, add_zero]
                    exact h1 t htj
                  · rw [hrec, min_eq_left ht, min_eq_right htj, h2 t htj]
                    obtain ⟨k1, k2⟩ := hc (tt j) t htj
                    have e1 : σ j * (t - tt j) ≤ c * (t - tt j) :=
                      mul_le_mul_of_nonneg_right hσc (by linarith)
                    have e2 : c * (t - tt j) ≤ c * h :=
                      mul_le_mul_of_nonneg_left (by linarith) hc0
                    have e3 : 0 ≤ σ j * (t - tt j) := mul_nonneg hσ0 (by linarith)
                    rw [abs_le]; constructor <;> linarith
                · have htj : tt j ≤ t := by linarith
                  rw [hrec, min_eq_right ht, min_eq_right htj, h2 t htj, hs]
                  rcases hh0.eq_or_lt with h0 | hpos
                  · have : tt (j+1) = tt j := by linarith
                    rw [this, ← h0]; ring
                  · rw [hσd, div_mul_cancel₀ _ hpos.ne']; ring
            have hWerr : ∀ t, |W N t - v t| ≤ c * h := by
              intro t
              obtain ⟨h1, h2⟩ := hWind N le_rfl
              rcases le_total t (tt N) with ht | ht
              · exact h1 t ht
              · rw [h2 t ht, httN, hvb b le_rfl, hvb t (httN ▸ ht)]; simp; positivity
            have hWint : ∀ Z : Ω → ℝ, Integrable Z P → Integrable (fun ω => W N (Z ω)) P := by
              intro Z hZ
              simp_rw [hW]
              exact ((integrable_const _).add (((hmin Z hZ a).sub (integrable_const a)).const_mul c)).add
                (integrable_finsetSum _ fun k _ => ((hmin Z hZ _).sub (hmin Z hZ _)).const_mul _)
            have hEW : ∀ Z : Ω → ℝ, Integrable Z P → ∫ ω, W N (Z ω) ∂P =
                v a + c * ((a - F2 P Z a) - a) + ∑ k ∈ Finset.range N,
                  σ k * ((tt (k+1) - F2 P Z (tt (k+1))) - (tt k - F2 P Z (tt k))) := by
              intro Z hZ
              simp_rw [hW]
              have hi : ∀ k, Integrable (fun ω => σ k * (min (Z ω) (tt (k+1)) - min (Z ω) (tt k))) P :=
                fun k => ((hmin Z hZ _).sub (hmin Z hZ _)).const_mul _
              have i3 : Integrable (fun ω => c * (min (Z ω) a - a)) P :=
                ((hmin Z hZ a).sub (integrable_const a)).const_mul c
              have i1 : Integrable (fun ω => v a + c * (min (Z ω) a - a)) P :=
                (integrable_const _).add i3
              have i2 : Integrable (fun ω => ∑ k ∈ Finset.range N,
                  σ k * (min (Z ω) (tt (k+1)) - min (Z ω) (tt k))) P :=
                integrable_finsetSum _ fun k _ => hi k
              rw [integral_add i1 i2, integral_finsetSum _ (fun k _ => hi k),
                integral_add (integrable_const _) i3,
                integral_const_mul, integral_sub (hmin Z hZ a) (integrable_const a), hEmin Z hZ a]
              congr 1
              · simp
              · refine Finset.sum_congr rfl (fun k _ => ?_)
                rw [integral_const_mul, integral_sub (hmin Z hZ _) (hmin Z hZ _), hEmin Z hZ, hEmin Z hZ]
            obtain ⟨D, hDd⟩ : ∃ D : ℕ → ℝ, ∀ k, D k = F2 P Y (tt k) - F2 P X (tt k) := ⟨_, fun _ => rfl⟩
            have hD0 : ∀ k, k ≤ N → 0 ≤ D k := by
              intro k hk; rw [hDd]; linarith [hd (tt k) (htt_mem k hk)]
            have hsum : ∀ j, j + 1 ≤ N → σ j * D (j+1) ≤
                c * D 0 + ∑ k ∈ Finset.range (j+1), σ k * (D (k+1) - D k) := by
              intro j
              induction j with
              | zero =>
                intro hj
                rw [Finset.sum_range_one]
                nlinarith [mul_nonneg (sub_nonneg.2 (hσ 0).2) (hD0 0 (by omega))]
              | succ j ih =>
                intro hj
                rw [Finset.sum_range_succ]
                have := ih (by omega)
                nlinarith [mul_nonneg (sub_nonneg.2 (hσmono j)) (hD0 (j+1) (by omega))]
            have hWXY : ∫ ω, W N (Y ω) ∂P ≤ ∫ ω, W N (X ω) ∂P := by
              rw [hEW X hX, hEW Y hY]
              have hS : (∑ k ∈ Finset.range N,
                  σ k * ((tt (k+1) - F2 P X (tt (k+1))) - (tt k - F2 P X (tt k)))) -
                  (∑ k ∈ Finset.range N,
                  σ k * ((tt (k+1) - F2 P Y (tt (k+1))) - (tt k - F2 P Y (tt k)))) =
                  ∑ k ∈ Finset.range N, σ k * (D (k+1) - D k) := by
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl (fun k _ => by rw [hDd, hDd]; ring)
              have hN1 : N ≠ 0 := by rintro rfl; simp at hNpos
              obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
              have h1 := hsum M le_rfl
              have h2 : 0 ≤ σ M * D (M+1) := mul_nonneg (hσ M).1 (hD0 _ le_rfl)
              have h3 : D 0 = F2 P Y a - F2 P X a := by
                rw [hDd]; congr 2 <;> rw [htt] <;> simp
              have h4 : c * (a - F2 P X a - a) - c * (a - F2 P Y a - a) = c * D 0 := by rw [h3]; ring
              linarith
            have hYle : ∫ ω, v (Y ω) ∂P ≤ ∫ ω, W N (Y ω) ∂P + c * h := by
              have := integral_mono (f := fun ω => v (Y ω)) (g := fun ω => W N (Y ω) + c * h) hvY ((hWint Y hY).add (integrable_const (c * h))) (fun ω => by
                  have := hWerr (Y ω); rw [abs_le] at this; simp only; linarith)
              rw [integral_add (hWint Y hY) (integrable_const _)] at this
              simpa using this
            have hXle : ∫ ω, W N (X ω) ∂P ≤ ∫ ω, v (X ω) ∂P + c * h := by
              have := integral_mono (f := fun ω => W N (X ω)) (g := fun ω => v (X ω) + c * h) (hWint X hX) (hvX.add (integrable_const (c * h))) (fun ω => by
                  have := hWerr (X ω); rw [abs_le] at this; simp only; linarith)
              rw [integral_add hvX (integrable_const _)] at this
              simpa using this
            linarith
          have hA : ∀ u θ, DualFeasible pr u θ → ∀ z X, pr.Feasible z X →
              (∫ ω, pr.H z ω ∂P) ≤ pr.L z X u θ := by
            intro u θ hd z X hf
            obtain ⟨hu, hθ⟩ := hd
            obtain ⟨hz, hX, hdX, hle⟩ := hf
            have hterm : ∀ i, Integrable (fun ω => u i (X i ω) - u i (pr.Y i ω) +
                θ i ω * (pr.G i z ω - X i ω)) P := fun i =>
              ((hint u hu i _ (hX i)).sub (hint u hu i _ (pr.Y_integrable i))).add
                (hθint θ hθ i _ ((pr.G_integrable i z).sub (hX i)))
            unfold Problem.L
            rw [integral_add (pr.H_integrable z) (integrable_finsetSum _ (fun i _ => hterm i)),
              integral_finsetSum _ (fun i _ => hterm i)]
            have hsum : 0 ≤ ∑ i : Fin m, ∫ ω, (u i (X i ω) - u i (pr.Y i ω) +
                θ i ω * (pr.G i z ω - X i ω)) ∂P := by
              refine Finset.sum_nonneg (fun i _ => ?_)
              have hA1 : Integrable (fun ω => u i (X i ω) - u i (pr.Y i ω)) P :=
                (hint u hu i _ (hX i)).sub (hint u hu i _ (pr.Y_integrable i))
              have hA2 : Integrable (fun ω => θ i ω * (pr.G i z ω - X i ω)) P :=
                hθint θ hθ i _ ((pr.G_integrable i z).sub (hX i))
              rw [integral_add hA1 hA2,
                integral_sub (hint u hu i _ (hX i)) (hint u hu i _ (pr.Y_integrable i))]
              have h1 : 0 ≤ ∫ ω, θ i ω * (pr.G i z ω - X i ω) ∂P := by
                apply integral_nonneg_of_ae
                filter_upwards [hθ.2 i, hle i] with ω h1 h2
                exact mul_nonneg h1 (sub_nonneg.mpr h2)
              have h2 : ∫ ω, u i (pr.Y i ω) ∂P ≤ ∫ ω, u i (X i ω) ∂P :=
                hU1 (pr.a i) (pr.b i) (pr.interval_nonempty i) (u i) (hu i) (X i) (pr.Y i)
                  (hX i) (pr.Y_integrable i) (fun η hη => hdX i η hη)
              linarith
            linarith
          have hB : ∃ u θ, DualFeasible pr u θ ∧
              totalDual pr u θ ≤ ((∫ ω, pr.H z₀ ω ∂P : ℝ) : EReal) := by
            classical
            let K := fun i : Fin m => ↥(Set.Icc (pr.a i) (pr.b i))
            let E := (i : Fin m) → C(K i, ℝ)
            let V := Fin m → Lp ℝ 2 P
            let R : (i : Fin m) → ℝ → C(K i, ℝ) := fun i t =>
              ⟨fun η => max ((η : ℝ) - t) 0, (continuous_subtype_val.sub continuous_const).max continuous_const⟩
            have hRlip : ∀ i, LipschitzWith 1 (R i) := by
              intro i
              apply LipschitzWith.of_dist_le_mul
              intro s t
              simp only [NNReal.coe_one, one_mul]
              apply (ContinuousMap.dist_le (by positivity)).2
              intro η
              change |max ((η : ℝ) - s) 0 - max ((η : ℝ) - t) 0| ≤ |s - t|
              have h1 : max ((η : ℝ) - s) 0 ≤ max ((η : ℝ) - t) 0 + |s - t| := by
                apply max_le
                · linarith [le_max_left ((η : ℝ) - t) 0, le_abs_self (t-s), abs_sub_comm s t]
                · positivity
              have h2 : max ((η : ℝ) - t) 0 ≤ max ((η : ℝ) - s) 0 + |s - t| := by
                apply max_le
                · linarith [le_max_left ((η : ℝ) - s) 0, le_abs_self (s-t)]
                · positivity
              exact abs_le.mpr ⟨by linarith, by linarith⟩
            have hRint : ∀ i (X : Ω → ℝ), Integrable X P → Integrable (fun ω => R i (X ω)) P := by
              intro i X hX
              apply Integrable.mono' ((integrable_const ‖R i 0‖).add hX.norm)
                ((hRlip i).continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable)
              apply Filter.Eventually.of_forall
              intro ω
              have h := (hRlip i).norm_sub_le (X ω) 0
              simp only [NNReal.coe_one, one_mul, sub_zero] at h
              calc
                ‖R i (X ω)‖ ≤ ‖R i 0‖ + ‖R i (X ω) - R i 0‖ := norm_le_insert' _ _
                _ ≤ ‖R i 0‖ + ‖X ω‖ := by linarith
            let Q : (i : Fin m) → (Ω → ℝ) → C(K i, ℝ) := fun i X => ∫ ω, R i (X ω) ∂P
            have hQeval : ∀ i X, Integrable X P → ∀ η : K i, Q i X η = F2 P X η := by
              intro i X hX η
              rw [hF2 X hX]
              exact ((ContinuousMap.evalCLM ℝ η).integral_comp_comm (hRint i X hX)).symm
            have hQdiff : ∀ i X Y, Integrable X P → Integrable Y P →
                ‖Q i X - Q i Y‖ ≤ ∫ ω, |X ω - Y ω| ∂P := by
              intro i X Y hX hY
              dsimp only [Q]
              rw [← integral_sub (hRint i X hX) (hRint i Y hY)]
              apply norm_integral_le_of_norm_le (hX.sub hY).norm
              exact Filter.Eventually.of_forall fun ω => by
                simpa [Real.norm_eq_abs] using (hRlip i).norm_sub_le (X ω) (Y ω)
            have hLint : ∀ f : Lp ℝ 2 P, Integrable f P := by
              intro f
              exact (Lp.memLp f).integrable (by norm_num)
            have hLnorm : ∀ f : Lp ℝ 2 P, (∫ ω, |f ω| ∂P) ≤ ‖f‖ := by
              intro f
              change (∫ ω, ‖f ω‖ ∂P) ≤ ‖f‖
              rw [Lp.norm_def, integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f)]
              apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
              rw [← eLpNorm_one_eq_lintegral_enorm]
              exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable f)
            have hQc : ∀ i z, Continuous (fun f : Lp ℝ 2 P => Q i (fun ω => pr.G i z ω + f ω)) := by
              intro i z
              apply LipschitzWith.continuous (K := 1)
              apply LipschitzWith.of_dist_le_mul
              intro f g
              simp only [NNReal.coe_one, one_mul, dist_eq_norm]
              rw [show dist (Q i (fun ω => pr.G i z ω + f ω)) (Q i (fun ω => pr.G i z ω + g ω)) =
                ‖Q i (fun ω => pr.G i z ω + f ω) - Q i (fun ω => pr.G i z ω + g ω)‖ from dist_eq_norm _ _]
              apply (hQdiff i (fun ω => pr.G i z ω + f ω) (fun ω => pr.G i z ω + g ω) ((pr.G_integrable i z).add (hLint f))
                ((pr.G_integrable i z).add (hLint g))).trans
              have he : (fun ω => |pr.G i z ω + f ω - (pr.G i z ω + g ω)|) =ᵐ[P]
                  (fun ω => |(f-g) ω|) := by
                filter_upwards [Lp.coeFn_sub f g] with ω hω
                rw [hω]; simp only [Pi.sub_apply]; congr 1; ring
              rw [integral_congr_ae he]
              exact hLnorm (f-g)
            let T : 𝒵 → V → E := fun z v i => Q i (fun ω => pr.G i z ω + v i ω)
            let B : E := fun i => Q i (pr.Y i)
            let J : 𝒵 → ℝ := fun z => ∫ ω, pr.H z ω ∂P
            have hHconc : ConcaveOn ℝ Set.univ J := by
              refine ⟨convex_univ, ?_⟩
              intro z _ w _ α β hα hβ hab
              change α * J z + β * J w ≤ J (α • z + β • w)
              dsimp only [J]
              rw [← integral_const_mul, ← integral_const_mul,
                ← integral_add ((pr.H_integrable z).const_mul α) ((pr.H_integrable w).const_mul β)]
              apply integral_mono_ae (((pr.H_integrable z).const_mul α).add ((pr.H_integrable w).const_mul β))
                (pr.H_integrable _)
              filter_upwards [pr.H_sample] with ω hω
              exact hω.1.2 (Set.mem_univ z) (Set.mem_univ w) hα hβ hab
            have hTconv : ∀ z w (f g : V) (α β : ℝ), 0 ≤ α → 0 ≤ β → α+β=1 →
                ∀ i η, T (α • z + β • w) (α • f + β • g) i η ≤
                  α * T z f i η + β * T w g i η := by
              intro z w f g α β hα hβ hab i η
              dsimp only [T]
              rw [hQeval i (fun ω => pr.G i (α • z + β • w) ω + (α • f + β • g) i ω)
                  ((pr.G_integrable i _).add (hLint _)),
                hQeval i (fun ω => pr.G i z ω + f i ω) ((pr.G_integrable i _).add (hLint _)),
                hQeval i (fun ω => pr.G i w ω + g i ω) ((pr.G_integrable i _).add (hLint _))]
              rw [hF2 (fun ω => pr.G i (α • z + β • w) ω + (α • f + β • g) i ω)
                  ((pr.G_integrable i _).add (hLint _)),
                hF2 (fun ω => pr.G i z ω + f i ω) ((pr.G_integrable i _).add (hLint _)),
                hF2 (fun ω => pr.G i w ω + g i ω) ((pr.G_integrable i _).add (hLint _))]
              have hi : ∀ z (f : V), Integrable (fun ω => max ((η:ℝ) - (pr.G i z ω + f i ω)) 0) P :=
                fun z f => ((integrable_const _).sub ((pr.G_integrable i z).add (hLint (f i)))).sup (integrable_const 0)
              rw [← integral_const_mul, ← integral_const_mul,
                ← integral_add ((hi z f).const_mul α) ((hi w g).const_mul β)]
              apply integral_mono_ae (hi _ _) (((hi z f).const_mul α).add ((hi w g).const_mul β))
              filter_upwards [pr.G_sample i, Lp.coeFn_add (α • f i) (β • g i),
                Lp.coeFn_smul α (f i), Lp.coeFn_smul β (g i)] with ω hω hadd hf hg
              change max ((η:ℝ) - (pr.G i (α • z + β • w) ω + ((α • f i + β • g i) ω))) 0 ≤ _
              rw [hadd]
              simp only [Pi.add_apply]
              rw [hf, hg]
              simp only [Pi.smul_apply]
              simp only [smul_eq_mul]
              have hc := hω.1.2 (Set.mem_univ z) (Set.mem_univ w) hα hβ hab
              change α * pr.G i z ω + β * pr.G i w ω ≤ pr.G i (α • z + β • w) ω at hc
              have he : α*(η:ℝ)+β*(η:ℝ)=(η:ℝ) := by rw [← add_mul, hab, one_mul]
              apply max_le
              · nlinarith [mul_nonneg hα (sub_nonneg.mpr (le_max_left ((η:ℝ)-(pr.G i z ω + f i ω)) 0)),
                  mul_nonneg hβ (sub_nonneg.mpr (le_max_left ((η:ℝ)-(pr.G i w ω + g i ω)) 0))]
              · positivity
            have hTc : ∀ z, Continuous (T z) := by
              intro z
              exact continuous_pi fun i => (hQc i z).comp (continuous_apply i)
            let S : Set (E × V × ℝ) := {x | ∃ z ∈ pr.Z, ∃ ε : ℝ, 0 < ε ∧
              x.2.2 + ε ≤ J z ∧ ∀ i η, x.1 i η + ε ≤ B i η - T z x.2.1 i η}
            have hSc : Convex ℝ S := by
              intro x hx y hy α β hα hβ hab
              obtain ⟨z, hz, ε, hε, hr, hf⟩ := hx
              obtain ⟨w, hw, δ, hδ, hs, hg⟩ := hy
              refine ⟨α • z + β • w, pr.Z_convex hz hw hα hβ hab,
                α*ε+β*δ, ?_, ?_, ?_⟩
              · rcases lt_or_eq_of_le hα with ha | ha
                · exact add_pos_of_pos_of_nonneg (mul_pos ha hε) (mul_nonneg hβ hδ.le)
                · have hb : β = 1 := by linarith
                  simp [← ha, hb, hδ]
              · change α*x.2.2 + β*y.2.2 + (α*ε+β*δ) ≤ J (α • z + β • w)
                have hc := hHconc.2 (Set.mem_univ z) (Set.mem_univ w) hα hβ hab
                change α * J z + β * J w ≤ _ at hc
                nlinarith [mul_nonneg hα (sub_nonneg.mpr hr), mul_nonneg hβ (sub_nonneg.mpr hs)]
              · intro i η
                change α*x.1 i η + β*y.1 i η + (α*ε+β*δ) ≤
                  B i η - T (α • z + β • w) (α • x.2.1 + β • y.2.1) i η
                have hc := hTconv z w x.2.1 y.2.1 α β hα hβ hab i η
                have he : α * B i η + β * B i η = B i η := by rw [← add_mul, hab, one_mul]
                nlinarith [mul_nonneg hα (sub_nonneg.mpr (hf i η)),
                  mul_nonneg hβ (sub_nonneg.mpr (hg i η))]
            have hSo : IsOpen S := by
              rw [isOpen_iff_mem_nhds]
              rintro x ⟨z, hz, ε, hε, hr, hf⟩
              let F : E × V × ℝ → E × ℝ := fun y => (y.1 + T z y.2.1, y.2.2)
              have hFc : Continuous F := (continuous_fst.add ((hTc z).comp continuous_snd.fst)).prodMk continuous_snd.snd
              have hU : {y | dist (F y) (F x) < ε/2} ∈ nhds x :=
                (isOpen_lt (hFc.dist continuous_const) continuous_const).mem_nhds (by simp [hε])
              apply Filter.mem_of_superset hU
              intro y hy
              refine ⟨z, hz, ε/2, by positivity, ?_, fun i η => ?_⟩
              · have h1 : dist y.2.2 x.2.2 < ε/2 :=
                  (le_max_right (dist (F y).1 (F x).1) (dist (F y).2 (F x).2)).trans_lt hy
                rw [Real.dist_eq] at h1
                linarith [le_abs_self (y.2.2-x.2.2)]
              · have h1 : dist (F y).1 (F x).1 < ε/2 :=
                  (le_max_left (dist (F y).1 (F x).1) (dist (F y).2 (F x).2)).trans_lt hy
                have h2 : dist ((F y).1 i) ((F x).1 i) ≤ dist (F y).1 (F x).1 :=
                  (dist_pi_le_iff dist_nonneg).mp le_rfl i
                have h3 := (ContinuousMap.dist_apply_le_dist (f := (F y).1 i) (g := (F x).1 i) η).trans h2
                rw [Real.dist_eq] at h3
                change |(y.1 i η + T z y.2.1 i η) - (x.1 i η + T z x.2.1 i η)| ≤ _ at h3
                linarith [hf i η, le_abs_self ((y.1 i η + T z y.2.1 i η) - (x.1 i η + T z x.2.1 i η))]
            let p : E × V × ℝ := (0, 0, J z₀)
            have hTzero : ∀ z i η, T z 0 i η = F2 P (pr.G i z) η := by
              intro z i η
              dsimp only [T]
              have he : (fun ω => pr.G i z ω + (0 : V) i ω) =ᵐ[P] pr.G i z := by
                filter_upwards [Lp.coeFn_zero (α := Ω) (E := ℝ) (p := 2) (μ := P)] with ω hω
                change pr.G i z ω + (0 : Lp ℝ 2 P) ω = pr.G i z ω
                rw [hω]; simp
              have he' : Q i (fun ω => pr.G i z ω + (0 : V) i ω) = Q i (pr.G i z) := by
                apply integral_congr_ae
                exact he.fun_comp (R i)
              rw [he', hQeval i _ (pr.G_integrable i z)]
            have hp : p ∉ S := by
              rintro ⟨z, hz, ε, hε, hr, hf⟩
              have hfeas : pr.Feasible z (fun i => pr.G i z) := by
                refine ⟨hz, fun i => pr.G_integrable i z, ?_, fun i => Filter.Eventually.of_forall (fun _ => le_rfl)⟩
                intro i η hη
                have hh := hf i ⟨η,hη⟩
                change 0 + ε ≤ B i ⟨η,hη⟩ - T z 0 i ⟨η,hη⟩ at hh
                rw [hTzero, hQeval i _ (pr.Y_integrable i)] at hh
                linarith
              have hh := hopt.2 z (fun i => pr.G i z) hfeas
              change J z ≤ J z₀ at hh
              change J z₀ + ε ≤ J z at hr
              linarith
            obtain ⟨l, hl⟩ := geometric_hahn_banach_open_point hSc hSo hp
            let μ : E →L[ℝ] ℝ := l.comp (ContinuousLinearMap.inl ℝ E (V × ℝ))
            let τ : V →L[ℝ] ℝ := l.comp ((ContinuousLinearMap.inr ℝ E (V × ℝ)).comp (ContinuousLinearMap.inl ℝ V ℝ))
            let κ : ℝ := l (0, 0, 1)
            have hform : ∀ (f : E) (v : V) (r : ℝ), l (f,v,r) = μ f + τ v + κ*r := by
              intro f v r
              have he : (f,v,r) = (f,0,0) + (0,v,0) + r • ((0,0,1) : E × V × ℝ) := by
                ext <;> simp
              rw [he, map_add, map_add, map_smul]
              change μ f + τ v + r*κ = μ f + τ v + κ*r
              ring
            let e : E := fun i => ContinuousMap.const (K i) (1:ℝ)
            have hb : ∀ z ∈ pr.Z, ∀ (v : V) (f : E) (r : ℝ), r ≤ J z →
                (∀ i η, f i η ≤ B i η - T z v i η) → μ f + τ v + κ*r ≤ κ*J z₀ := by
              intro z hz v f r hr hf
              let F : ℝ → E × V × ℝ := fun δ => (f - δ • e, v, r-δ)
              have hFc : Continuous F := by fun_prop
              have hev : ∀ᶠ δ in nhdsWithin (0:ℝ) (Set.Ioi 0), l (F δ) ≤ l p := by
                filter_upwards [self_mem_nhdsWithin] with δ hδ
                apply le_of_lt (hl _ ?_)
                refine ⟨z,hz,δ,hδ,?_,fun i η => ?_⟩
                · change r - δ + δ ≤ J z
                  linarith
                · change f i η - δ*1 + δ ≤ B i η - T z v i η
                  linarith [hf i η]
              have hh := le_of_tendsto ((l.continuous.comp hFc).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
              simpa [F, p, hform] using hh
            obtain ⟨zt,hzt,hsl⟩ := hdom
            choose δ hδ hδsl using hsl
            have hsmall : ∀ s : Finset (Fin m), ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε ≤ δ i := by
              intro s
              induction s using Finset.induction_on with
              | empty => exact ⟨1,zero_lt_one,by simp⟩
              | @insert i s hi ih =>
                obtain ⟨ε,hε,he⟩ := ih
                refine ⟨min ε (δ i), lt_min hε (hδ i), ?_⟩
                intro j hj
                rcases Finset.mem_insert.mp hj with rfl | hj
                · exact min_le_right _ _
                · exact (min_le_left _ _).trans (he j hj)
            obtain ⟨ε,hε,he⟩ := hsmall Finset.univ
            have hsl' : ∀ i η, ε ≤ B i η - T zt 0 i η := by
              intro i η
              rw [hTzero, hQeval i _ (pr.Y_integrable i)]
              exact (he i (Finset.mem_univ i)).trans (hδsl i η η.property)
            have hJzt : J zt ≤ J z₀ := by
              apply hopt.2 zt (fun i => pr.G i zt)
              refine ⟨hzt,fun i => pr.G_integrable i zt,?_,fun i => Filter.Eventually.of_forall fun _ => le_rfl⟩
              intro i η hη
              have hh := hsl' i ⟨η,hη⟩
              rw [hTzero, hQeval i _ (pr.Y_integrable i)] at hh
              linarith
            have hκ : 0 < κ := by
              have hh := hl (0,0,J zt-ε) ⟨zt,hzt,ε,hε,by simp,fun i η => by change 0+ε ≤ B i η - T zt 0 i η; simpa using hsl' i η⟩
              rw [hform] at hh
              change μ 0 + τ 0 + κ*(J zt-ε) < l (0,0,J z₀) at hh
              rw [hform, map_zero, map_zero] at hh
              by_contra hn
              have hn : κ ≤ 0 := le_of_not_gt hn
              have hh' := mul_le_mul_of_nonpos_left (show J zt-ε ≤ J z₀ by linarith) hn
              linarith
            have hcoef : ∀ a b : ℝ, (∀ t : ℝ, 0 ≤ t → t*a ≤ b) → a ≤ 0 := by
              intro a b ht
              by_contra ha
              have ha : 0 < a := lt_of_not_ge ha
              obtain ⟨t,ht'⟩ := exists_gt (max 0 (b/a))
              have h0 : 0 ≤ t := (le_max_left _ _).trans ht'.le
              have h1 : b < t*a := (div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt ht')
              linarith [ht t h0]
            have hμpos : ∀ f : E, (∀ i η, 0 ≤ f i η) → 0 ≤ μ f := by
              intro f hf
              have hh : -μ f ≤ 0 := by
                apply hcoef _ (κ*J z₀ - (μ (B-T z₀ 0) + κ*J z₀))
                intro t ht
                have hh := hb z₀ hopt.1.1 0 (B-T z₀ 0-t • f) (J z₀) le_rfl (fun i η => by
                  change B i η - T z₀ 0 i η - t*f i η ≤ B i η - T z₀ 0 i η
                  nlinarith [mul_nonneg ht (hf i η)])
                simp only [map_sub, map_smul, map_zero, smul_eq_mul] at hh
                simp only [map_sub]
                linarith
              linarith
            let M : E →L[ℝ] ℝ := κ⁻¹ • μ
            let A : V →L[ℝ] ℝ := κ⁻¹ • τ
            have hMpos : ∀ f : E, (∀ i η, 0 ≤ f i η) → 0 ≤ M f := by
              intro f hf
              exact mul_nonneg (inv_nonneg.mpr hκ.le) (hμpos f hf)
            have hbase : ∀ z ∈ pr.Z, ∀ v : V, M (B-T z v) + A v + J z ≤ J z₀ := by
              intro z hz v
              have hh := hb z hz v (B-T z v) (J z) le_rfl (fun _ _ => le_rfl)
              apply (mul_le_mul_iff_right₀ hκ).mp
              have heq : κ * (M (B-T z v) + A v + J z) = μ (B-T z v) + τ v + κ*J z := by
                simp only [M,A,ContinuousLinearMap.smul_apply,smul_eq_mul]
                field_simp [hκ.ne']
              rw [heq]
              exact hh
            let Mi : (i : Fin m) → C(K i, ℝ) →L[ℝ] ℝ := fun i =>
              M.comp (ContinuousLinearMap.single ℝ (fun i => C(K i, ℝ)) i)
            have hMipos : ∀ i (f : C(K i,ℝ)), (∀ η, 0 ≤ f η) → 0 ≤ Mi i f := by
              intro i f hf
              apply hMpos
              intro j η
              change 0 ≤ ((Pi.single i f : E) j) η
              by_cases hji : j = i
              · subst j; simpa using hf η
              · simp [Pi.single_eq_of_ne hji]
            have hMimono : ∀ i (f g : C(K i,ℝ)), (∀ η, f η ≤ g η) → Mi i f ≤ Mi i g := by
              intro i f g hf
              have hh := hMipos i (g-f) (fun η => sub_nonneg.mpr (hf η))
              rw [map_sub] at hh
              linarith
            let u : Fin m → ℝ → ℝ := fun i t => -Mi i (R i t)
            let c : Fin m → ℝ := fun i => Mi i (ContinuousMap.const (K i) (1:ℝ))
            have hc : ∀ i, 0 ≤ c i := fun i => hMipos i _ (fun _ => zero_le_one)
            have hu : pr.UtilityAdmissible u := by
              intro i
              refine ⟨⟨convex_univ, ?_⟩, ?_, ?_, c i, hc i, ?_⟩
              · intro s _ t _ α β hα hβ hab
                have hh := hMimono i (R i (α*s+β*t)) (α • R i s + β • R i t) (fun η => ?_)
                · simp only [map_add, map_smul, smul_eq_mul] at hh
                  change α*(-Mi i (R i s)) + β*(-Mi i (R i t)) ≤ -Mi i (R i (α*s+β*t))
                  linarith
                · change max ((η:ℝ)-(α*s+β*t)) 0 ≤ α*max ((η:ℝ)-s) 0 + β*max ((η:ℝ)-t) 0
                  have he : α*(η:ℝ)+β*(η:ℝ)=(η:ℝ) := by rw [← add_mul, hab, one_mul]
                  apply max_le
                  · nlinarith [mul_nonneg hα (sub_nonneg.mpr (le_max_left ((η:ℝ)-s) 0)),
                      mul_nonneg hβ (sub_nonneg.mpr (le_max_left ((η:ℝ)-t) 0))]
                  · positivity
              · intro s t hst
                apply neg_le_neg
                apply hMimono
                intro η
                exact max_le_max (by linarith) le_rfl
              · intro t ht
                have he : R i t = 0 := by
                  ext η
                  exact max_eq_right (by linarith [η.property.2])
                dsimp only [u]
                rw [he,map_zero,neg_zero]
              · intro t ht
                have he : R i t = R i (pr.a i) + (pr.a i-t) • ContinuousMap.const (K i) (1:ℝ) := by
                  ext η
                  change max ((η:ℝ)-t) 0 = max ((η:ℝ)-pr.a i) 0 + (pr.a i-t)*1
                  rw [max_eq_left (by linarith [η.property.1]),max_eq_left (by linarith [η.property.1])]
                  ring
                dsimp only [u,c]
                rw [he,map_add,map_smul]
                simp only [smul_eq_mul]
                ring
            have huint : ∀ i X, Integrable X P → (∫ ω, u i (X ω) ∂P) = -Mi i (Q i X) := by
              intro i X hX
              dsimp only [u,Q]
              rw [integral_neg, (Mi i).integral_comp_comm (hRint i X hX)]
            have hMsum : ∀ f : E, M f = ∑ i, Mi i (f i) := by
              intro f
              exact (ContinuousLinearMap.sum_comp_single ℝ (fun i => C(K i,ℝ)) M f).symm
            have hMmono : ∀ f g : E, (∀ i η, f i η ≤ g i η) → M f ≤ M g := by
              intro f g hfg
              have hh := hMpos (g-f) (fun i η => sub_nonneg.mpr (hfg i η))
              rw [map_sub] at hh
              linarith
            have hT0 : ∀ z i, T z 0 i = Q i (pr.G i z) := by
              intro z i
              ext η
              rw [hTzero,hQeval i _ (pr.G_integrable i z)]
            have hTdiff : ∀ z (v : V), ‖T z v - T z 0‖ ≤ ∑ i, ∫ ω, |v i ω| ∂P := by
              intro z v
              apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => integral_nonneg (fun _ => abs_nonneg _)))).2
              intro i
              change ‖T z v i - T z 0 i‖ ≤ _
              rw [hT0]
              have hh := hQdiff i (fun ω => pr.G i z ω + v i ω) (pr.G i z)
                ((pr.G_integrable i z).add (hLint (v i))) (pr.G_integrable i z)
              have he : (∫ ω, |pr.G i z ω + v i ω - pr.G i z ω| ∂P) = ∫ ω, |v i ω| ∂P := by
                congr 1; ext ω; congr 1; ring
              change ‖T z v i - Q i (pr.G i z)‖ ≤ _ at hh
              rw [he] at hh
              exact hh.trans (Finset.single_le_sum (f := fun j : Fin m => ∫ ω, |v j ω| ∂P)
                (fun j _ => integral_nonneg (fun _ => abs_nonneg _)) (Finset.mem_univ i))
            have hTanti : ∀ z (v : V), (∀ i, 0 ≤ᵐ[P] (v i : Ω → ℝ)) →
                ∀ i η, T z v i η ≤ T z 0 i η := by
              intro z v hv i η
              rw [hT0]
              change Q i (fun ω => pr.G i z ω + v i ω) η ≤ Q i (pr.G i z) η
              rw [hQeval i (fun ω => pr.G i z ω + v i ω) ((pr.G_integrable i z).add (hLint (v i))),
                hQeval i (pr.G i z) (pr.G_integrable i z),
                hF2 (fun ω => pr.G i z ω + v i ω) ((pr.G_integrable i z).add (hLint (v i))),
                hF2 (pr.G i z) (pr.G_integrable i z)]
              apply integral_mono_ae
                (((integrable_const _).sub ((pr.G_integrable i z).add (hLint (v i)))).sup (integrable_const 0))
                (((integrable_const _).sub (pr.G_integrable i z)).sup (integrable_const 0))
              filter_upwards [hv i] with ω hω
              change 0 ≤ v i ω at hω
              change max ((η:ℝ)-(pr.G i z ω+v i ω)) 0 ≤ max ((η:ℝ)-pr.G i z ω) 0
              exact max_le_max (by linarith) le_rfl
            let Ai : Fin m → (Lp ℝ 2 P) →L[ℝ] ℝ := fun i =>
              A.comp (ContinuousLinearMap.single ℝ (fun _ : Fin m => Lp ℝ 2 P) i)
            let d : ℝ := ‖M‖
            let C₀ : ℝ := M (T z₀ 0) - M B
            have hzeroabs : (∫ ω, |(0 : Lp ℝ 2 P) ω| ∂P) = 0 := by
              have he : (fun ω => |(0 : Lp ℝ 2 P) ω|) =ᵐ[P] (fun _ => (0:ℝ)) := by
                filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
                change (0 : Lp ℝ 2 P) ω = 0 at hω
                rw [hω,abs_zero]
              rw [integral_congr_ae he]; simp
            have habsmul : ∀ t (f : Lp ℝ 2 P), (∫ ω, |(t • f) ω| ∂P) = |t| * ∫ ω, |f ω| ∂P := by
              intro t f
              have he : (fun ω => |(t • f) ω|) =ᵐ[P] (fun ω => |t| * |f ω|) := by
                filter_upwards [Lp.coeFn_smul t f] with ω hω
                rw [hω]
                simp only [Pi.smul_apply,smul_eq_mul,abs_mul]
              rw [integral_congr_ae he,integral_const_mul]
            have hsingleabs : ∀ i t (f : Lp ℝ 2 P), 0 ≤ t →
                (∑ j, ∫ ω, |(t • (ContinuousLinearMap.single ℝ (fun _ : Fin m => Lp ℝ 2 P) i) f) j ω| ∂P) =
                t * ∫ ω, |f ω| ∂P := by
              intro i t f ht
              simp only [Pi.smul_apply,habsmul,abs_of_nonneg ht]
              rw [← Finset.mul_sum]
              congr 1
              rw [Finset.sum_eq_single i]
              · simp [ContinuousLinearMap.single,LinearMap.single_apply]
              · intro j _ hji
                simp [ContinuousLinearMap.single,LinearMap.single_apply,Pi.single_eq_of_ne hji,hzeroabs]
              · simp
            have hAibound : ∀ i (f : Lp ℝ 2 P), Ai i f ≤ d * ∫ ω, |f ω| ∂P := by
              intro i f
              have hh : Ai i f - d * (∫ ω, |f ω| ∂P) ≤ 0 := by
                apply hcoef _ C₀
                intro t ht
                let v : V := t • (ContinuousLinearMap.single ℝ (fun _ : Fin m => Lp ℝ 2 P) i) f
                have h1 := hbase z₀ hopt.1.1 v
                rw [map_sub] at h1
                have h2 := M.le_opNorm (T z₀ v - T z₀ 0)
                have h3 := mul_le_mul_of_nonneg_left (hTdiff z₀ v) (norm_nonneg M)
                rw [map_sub,Real.norm_eq_abs] at h2
                have h4 := le_abs_self (M (T z₀ v) - M (T z₀ 0))
                have h5 : A v = t * Ai i f := by
                  change A (t • (ContinuousLinearMap.single ℝ (fun _ : Fin m => Lp ℝ 2 P) i) f) =
                    t * A ((ContinuousLinearMap.single ℝ (fun _ : Fin m => Lp ℝ 2 P) i) f)
                  exact A.map_smul t _
                have h6 : (∑ j, ∫ ω, |v j ω| ∂P) = t * ∫ ω, |f ω| ∂P := hsingleabs i t f ht
                rw [h5] at h1
                rw [h6] at h3
                dsimp only [d,C₀]
                nlinarith
              linarith
            have hAinonpos : ∀ i (f : Lp ℝ 2 P), (0 ≤ᵐ[P] (f : Ω → ℝ)) → Ai i f ≤ 0 := by
              intro i f hf
              apply hcoef _ C₀
              intro t ht
              let v : V := t • (ContinuousLinearMap.single ℝ (fun _ : Fin m => Lp ℝ 2 P) i) f
              have hv : ∀ j, 0 ≤ᵐ[P] (v j : Ω → ℝ) := by
                intro j
                by_cases hji : j = i
                · subst j
                  have he : v i = t • f := by simp [v,ContinuousLinearMap.single,LinearMap.single_apply]
                  rw [he]
                  filter_upwards [Lp.coeFn_smul t f,hf] with ω hω hfω
                  rw [hω]
                  exact mul_nonneg ht hfω
                · have he : v j = 0 := by simp [v,ContinuousLinearMap.single,LinearMap.single_apply,Pi.single_eq_of_ne hji]
                  rw [he]
                  filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
                  change (0 : Lp ℝ 2 P) ω = 0 at hω
                  change 0 ≤ (0 : Lp ℝ 2 P) ω
                  rw [hω]
              have h1 := hbase z₀ hopt.1.1 v
              rw [map_sub] at h1
              have h2 := hMmono (T z₀ v) (T z₀ 0) (hTanti z₀ v hv)
              have h3 : A v = t * Ai i f := by
                change A (t • (ContinuousLinearMap.single ℝ (fun _ : Fin m => Lp ℝ 2 P) i) f) =
                  t * A ((ContinuousLinearMap.single ℝ (fun _ : Fin m => Lp ℝ 2 P) i) f)
                exact A.map_smul t _
              rw [h3] at h1
              dsimp only [C₀]
              linarith
            let q : Fin m → Lp ℝ 2 P := fun i => (InnerProductSpace.toDual ℝ (Lp ℝ 2 P)).symm (Ai i)
            have hq : ∀ i (f : Lp ℝ 2 P), Ai i f = ∫ ω, q i ω * f ω ∂P := by
              intro i f
              have hh := InnerProductSpace.toDual_symm_apply (x := f) (y := Ai i)
              simpa only [q,L2.inner_def,RCLike.inner_apply,conj_trivial,mul_comm] using hh.symm
            let θ : Fin m → Ω → ℝ := fun i ω => -q i ω
            have hθint0 : ∀ i, Integrable (θ i) P := fun i => (hLint (q i)).neg
            have hθrepr : ∀ i (f : Lp ℝ 2 P), (∫ ω, θ i ω * f ω ∂P) = -Ai i f := by
              intro i f
              rw [hq]
              simp only [θ,neg_mul,integral_neg]
            have hθsets : ∀ i (s : Set Ω), MeasurableSet s →
                0 ≤ ∫ ω in s, θ i ω ∂P ∧ (∫ ω in s, θ i ω ∂P) ≤ d * P.real s := by
              intro i s hs
              let f : Lp ℝ 2 P := indicatorConstLp 2 hs (measure_ne_top P s) (1:ℝ)
              have hf : (f : Ω → ℝ) =ᵐ[P] s.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
              have hf0 : 0 ≤ᵐ[P] (f : Ω → ℝ) := by
                filter_upwards [hf] with ω hω
                rw [hω]
                exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
              have hfabs : (∫ ω, |f ω| ∂P) = P.real s := by
                have he : (fun ω => |f ω|) =ᵐ[P] s.indicator (fun _ => (1:ℝ)) := by
                  filter_upwards [hf] with ω hω
                  rw [hω]
                  by_cases h : ω ∈ s <;> simp [h]
                rw [integral_congr_ae he,integral_indicator hs]
                simp
              have hfneg : (∫ ω, |(-f) ω| ∂P) = ∫ ω, |f ω| ∂P := by
                apply integral_congr_ae
                filter_upwards [Lp.coeFn_neg f] with ω hω
                rw [hω]
                simp only [Pi.neg_apply,abs_neg]
              have hset : (∫ ω in s, θ i ω ∂P) = -Ai i f := by
                rw [← hθrepr]
                rw [← integral_indicator hs]
                apply integral_congr_ae
                filter_upwards [hf] with ω hω
                rw [hω]
                by_cases h : ω ∈ s <;> simp [h]
              rw [hset]
              refine ⟨neg_nonneg.mpr (hAinonpos i f hf0), ?_⟩
              have hh := hAibound i (-f)
              rw [map_neg,hfneg,hfabs] at hh
              exact hh
            have hθpos : ∀ i, 0 ≤ᵐ[P] θ i := by
              intro i
              apply ae_le_of_forall_setIntegral_le (integrable_const 0) (hθint0 i)
              intro s hs _
              simpa using (hθsets i s hs).1
            have hθle : ∀ i, θ i ≤ᵐ[P] (fun _ => d) := by
              intro i
              apply ae_le_of_forall_setIntegral_le (hθint0 i) (integrable_const d)
              intro s hs _
              simpa [mul_comm] using (hθsets i s hs).2
            have hθabs : ∀ i, ∀ᵐ ω ∂P, |θ i ω| ≤ d := by
              intro i
              filter_upwards [hθpos i,hθle i] with ω hω hω'
              simpa [abs_of_nonneg hω] using hω'
            have hθ : pr.MultiplierAdmissible θ := by
              refine ⟨fun i => MemLp.of_bound (hθint0 i).aestronglyMeasurable d ?_,hθpos⟩
              simpa only [Real.norm_eq_abs] using hθabs i
            have hAsum : ∀ v : V, A v = -(∑ i, ∫ ω, θ i ω * v i ω ∂P) := by
              intro v
              have hh := ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin m => Lp ℝ 2 P) A v
              change (∑ i, Ai i (v i)) = A v at hh
              rw [← hh,← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl
              intro i _
              rw [hθrepr,neg_neg]
            have hbasef : ∀ z ∈ pr.Z, ∀ f : Fin m → Ω → ℝ, (∀ i, MemLp (f i) 2 P) →
                J z + M (B - (fun i => Q i (fun ω => pr.G i z ω + f i ω))) -
                  (∑ i, ∫ ω, θ i ω * f i ω ∂P) ≤ J z₀ := by
              intro z hz f hf
              let v : V := fun i => (hf i).toLp (f i)
              have hv : ∀ i, (v i : Ω → ℝ) =ᵐ[P] f i := fun i => MemLp.coeFn_toLp (hf i)
              have he : T z v = (fun i => Q i (fun ω => pr.G i z ω + f i ω)) := by
                funext i
                apply integral_congr_ae
                filter_upwards [hv i] with ω hω
                rw [hω]
              have hs : (∑ i, ∫ ω, θ i ω * v i ω ∂P) = ∑ i, ∫ ω, θ i ω * f i ω ∂P := by
                apply Finset.sum_congr rfl
                intro i _
                exact integral_congr_ae ((hv i).mono fun ω hω => congrArg (fun r : ℝ => θ i ω * r) hω)
              have hh := hbase z hz v
              rw [he,hAsum,hs] at hh
              linarith
            have happrox : ∀ g : Ω → ℝ, Integrable g P → ∀ δ : ℝ, 0 < δ →
                ∃ f : Ω → ℝ, MemLp f 2 P ∧ (∫ ω, |g ω-f ω| ∂P) ≤ δ := by
              intro g hg δ hδ
              obtain ⟨f,hf,hfm⟩ := (memLp_one_iff_integrable.mpr hg).exists_simpleFunc_eLpNorm_sub_lt
                (by norm_num) (ENNReal.ofReal_ne_zero_iff.mpr hδ)
              refine ⟨f,(f.memLp_top P).mono_exponent le_top,?_⟩
              have he : (∫ ω, |g ω-f ω| ∂P) = (eLpNorm (g-⇑f) 1 P).toReal := by
                rw [eLpNorm_one_eq_lintegral_enorm]
                simpa only [Pi.sub_apply,Real.norm_eq_abs] using
                  integral_norm_eq_lintegral_enorm (hg.sub (memLp_one_iff_integrable.mp hfm)).aestronglyMeasurable
              rw [he]
              have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hf.le
              simpa [ENNReal.toReal_ofReal hδ.le] using hh
            have hAll : ∀ z ∈ pr.Z, ∀ X : Fin m → Ω → ℝ, (∀ i, Integrable (X i) P) →
                J z + M (B - (fun i => Q i (X i))) -
                  (∑ i, ∫ ω, θ i ω * (X i ω-pr.G i z ω) ∂P) ≤ J z₀ := by
              intro z hz X hX
              let v : Fin m → Ω → ℝ := fun i ω => X i ω-pr.G i z ω
              have hv : ∀ i, Integrable (v i) P := fun i => (hX i).sub (pr.G_integrable i z)
              apply le_of_forall_pos_le_add
              intro ε hε
              have hd : 0 ≤ d := norm_nonneg M
              let δ : ℝ := ε / (2*d*(m:ℝ)+1)
              have hden : 0 < 2*d*(m:ℝ)+1 := by positivity
              have hδ : 0 < δ := div_pos hε hden
              choose f hf hfe using (fun i => happrox (v i) (hv i) δ hδ)
              have hfi : ∀ i, Integrable (f i) P := fun i => (hf i).integrable (by norm_num)
              let D : ℝ := ∑ i, ∫ ω, |v i ω-f i ω| ∂P
              have hD : D ≤ (m:ℝ)*δ := by
                calc
                  D ≤ ∑ _i : Fin m, δ := Finset.sum_le_sum (fun i _ => hfe i)
                  _ = (m:ℝ)*δ := by simp
              have hbudget : 2*d*D ≤ ε := by
                have he : δ * (2*d*(m:ℝ)+1) = ε := by
                  dsimp only [δ]
                  exact div_mul_cancel₀ _ hden.ne'
                calc
                  2*d*D ≤ 2*d*((m:ℝ)*δ) := mul_le_mul_of_nonneg_left hD (by positivity)
                  _ ≤ ε := by nlinarith
              let Qf : E := fun i => Q i (fun ω => pr.G i z ω + f i ω)
              let QX : E := fun i => Q i (X i)
              have hQerr : ‖Qf-QX‖ ≤ D := by
                apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => integral_nonneg (fun _ => abs_nonneg _)))).2
                intro i
                have hh := hQdiff i (fun ω => pr.G i z ω + f i ω) (X i)
                  ((pr.G_integrable i z).add (hfi i)) (hX i)
                have he : (∫ ω, |pr.G i z ω + f i ω-X i ω| ∂P) = ∫ ω, |v i ω-f i ω| ∂P := by
                  congr 1
                  ext ω
                  have he : pr.G i z ω + f i ω-X i ω = -(v i ω-f i ω) := by dsimp only [v]; ring
                  rw [he,abs_neg]
                rw [he] at hh
                exact hh.trans (Finset.single_le_sum (f := fun j : Fin m => ∫ ω, |v j ω-f j ω| ∂P)
                  (fun j _ => integral_nonneg (fun _ => abs_nonneg _)) (Finset.mem_univ i))
              have hMerr : M (B-QX) ≤ M (B-Qf) + d*D := by
                have h1 := M.le_opNorm (Qf-QX)
                have h2 := mul_le_mul_of_nonneg_left hQerr hd
                rw [map_sub,Real.norm_eq_abs] at h1
                have h3 := le_abs_self (M Qf-M QX)
                simp only [map_sub]
                dsimp only [d] at *
                linarith
              have hθerr : (∑ i, ∫ ω, θ i ω * f i ω ∂P) - (∑ i, ∫ ω, θ i ω * v i ω ∂P) ≤ d*D := by
                rw [← Finset.sum_sub_distrib]
                dsimp only [D]
                rw [Finset.mul_sum]
                apply Finset.sum_le_sum
                intro i _
                rw [← integral_sub (hθint θ hθ i _ (hfi i)) (hθint θ hθ i _ (hv i))]
                have hh : (∫ ω, θ i ω*f i ω-θ i ω*v i ω ∂P) ≤ ∫ ω, d* |v i ω-f i ω| ∂P := by
                  apply integral_mono_ae
                    ((hθint θ hθ i _ (hfi i)).sub (hθint θ hθ i _ (hv i)))
                    (((hv i).sub (hfi i)).norm.const_mul d)
                  filter_upwards [hθabs i] with ω hω
                  calc
                    θ i ω*f i ω-θ i ω*v i ω = θ i ω*(f i ω-v i ω) := by ring
                    _ ≤ |θ i ω*(f i ω-v i ω)| := le_abs_self _
                    _ = |θ i ω| * |v i ω-f i ω| := by rw [abs_mul,abs_sub_comm]
                    _ ≤ d* |v i ω-f i ω| := mul_le_mul_of_nonneg_right hω (abs_nonneg _)
                rw [integral_const_mul] at hh
                exact hh
              have hb' := hbasef z hz f hf
              change J z + M (B-Qf) - (∑ i, ∫ ω, θ i ω*f i ω ∂P) ≤ J z₀ at hb'
              change J z + M (B-QX) - (∑ i, ∫ ω, θ i ω*v i ω ∂P) ≤ J z₀+ε
              linarith
            have hLform : ∀ z (X : Fin m → Ω → ℝ), (∀ i, Integrable (X i) P) →
                pr.L z X u θ = J z + M (B-(fun i => Q i (X i))) -
                  (∑ i, ∫ ω, θ i ω*(X i ω-pr.G i z ω) ∂P) := by
              intro z X hX
              have hi1 : ∀ i, Integrable (fun ω => u i (X i ω)-u i (pr.Y i ω)) P :=
                fun i => (hint u hu i _ (hX i)).sub (hint u hu i _ (pr.Y_integrable i))
              have hi2 : ∀ i, Integrable (fun ω => θ i ω*(pr.G i z ω-X i ω)) P :=
                fun i => hθint θ hθ i _ ((pr.G_integrable i z).sub (hX i))
              have hi : ∀ i, Integrable (fun ω => u i (X i ω)-u i (pr.Y i ω)+θ i ω*(pr.G i z ω-X i ω)) P :=
                fun i => (hi1 i).add (hi2 i)
              unfold Problem.L
              rw [integral_add (pr.H_integrable z) (integrable_finsetSum _ (fun i _ => hi i)),
                integral_finsetSum _ (fun i _ => hi i)]
              rw [map_sub,hMsum B,hMsum (fun i => Q i (X i))]
              rw [← Finset.sum_sub_distrib]
              rw [show J z + (∑ i, (Mi i (B i) - Mi i (Q i (X i)))) - (∑ i, ∫ ω, θ i ω*(X i ω-pr.G i z ω) ∂P) =
                J z + ∑ i, (Mi i (B i)-Mi i (Q i (X i)) - ∫ ω, θ i ω*(X i ω-pr.G i z ω) ∂P) by simp only [Finset.sum_sub_distrib]; ring]
              change J z + _ = J z + _
              congr 1
              apply Finset.sum_congr rfl
              intro i _
              rw [integral_add (hi1 i) (hi2 i),
                integral_sub (hint u hu i _ (hX i)) (hint u hu i _ (pr.Y_integrable i)),
                huint i _ (hX i),huint i _ (pr.Y_integrable i)]
              have he : (∫ ω, θ i ω*(pr.G i z ω-X i ω) ∂P) = -(∫ ω, θ i ω*(X i ω-pr.G i z ω) ∂P) := by
                rw [← integral_neg]
                congr 1
                ext ω
                change θ i ω*(pr.G i z ω-X i ω) = -(θ i ω*(X i ω-pr.G i z ω))
                ring
              rw [he]
              change -Mi i (Q i (X i)) - -Mi i (B i) + _ = _
              ring
            refine ⟨u,θ,⟨hu,hθ⟩,?_⟩
            unfold totalDual
            refine iSup₂_le (fun z hz => iSup₂_le (fun X hX => ?_))
            apply EReal.coe_le_coe_iff.mpr
            rw [hLform z X hX]
            exact hAll z hz X hX
          have hlow : ∀ v ζ, DualFeasible pr v ζ →
              ((∫ ω, pr.H z₀ ω ∂P : ℝ) : EReal) ≤ totalDual pr v ζ := by
            intro v ζ hvζ
            exact le_trans (EReal.coe_le_coe_iff.mpr (hA v ζ hvζ z₀ X₀ hopt.1))
              (hTDge v ζ z₀ X₀ hopt.1.2.1 hopt.1.1)
          obtain ⟨us, θs, hfs, hups⟩ := hB
          have hval : totalDual pr us θs = ((∫ ω, pr.H z₀ ω ∂P : ℝ) : EReal) :=
            le_antisymm hups (hlow us θs hfs)
          have hpart2 : ∀ (u : Fin m → ℝ → ℝ) (θ : Fin m → Ω → ℝ),
              IsDualOptimal pr u θ →
              totalDual pr u θ = ((∫ ω, pr.H z₀ ω ∂P : ℝ) : EReal) := by
            intro u θ hd
            apply le_antisymm
            · rw [← hval]; exact hd.2 us θs hfs
            · exact hlow u θ hd.1
          refine ⟨⟨us, θs, hfs, fun v ζ hvζ => hval ▸ hlow v ζ hvζ⟩, hpart2, ?_⟩
          intro u θ hd z X hmax hdomX hle hcomp
          have h1 := hpart2 u θ hd
          rw [hTD u θ z X hmax, hLcomp u θ z X hd.1.1 hd.1.2 hmax.2.1 hcomp] at h1
          have h2 : (∫ ω, pr.H z ω ∂P) = ∫ ω, pr.H z₀ ω ∂P := EReal.coe_injective h1
          refine ⟨⟨hmax.1, hmax.2.1, hdomX, hle⟩, fun z' X' hf => ?_⟩
          rw [h2]
          exact hopt.2 z' X' hf
        )
