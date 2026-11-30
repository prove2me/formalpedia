-- Prove2me | solution 1 for SalesRebate.NoIncreasing.Supplement.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:33:37.673206+00:00
-- url     : https://prove2.me/submissions/92f7fd96-8ac6-45ce-860d-9e4338847c95

import Mathlib
import Definitions.hex_a9.hex_72.Def_BlackScholesModel_Core
import Definitions.hex_65.hex_51.Def_SalesRebate_NoIncreasing_Setting
import Definitions.hex_26.hex_ae.Def_SalesRebate_NoIncreasing_Supplement_Problems

open SalesRebate
open SalesRebate.NoIncreasing
open SalesRebate.NoIncreasing.Supplement

open MeasureTheory ProbabilityTheory BlackScholesModel Filter Topology
set_option maxHeartbeats 0

theorem solution :
    (∀ (M : Model), M.Valid → ∀ p : ℝ, M.IsMarketPrice p →
      (∃ rhat c, IsOptimal3 M p rhat c) ∧
        (∀ rhat c, IsOptimal3 M p rhat c → ∃ l : ℕ, IsFullRefundPolicy p l rhat) ∧
        (∀ l : ℕ, ∃ rhat c, IsOptimalRefund M p l rhat c)) ∧
    (∀ θ σ p : ℝ, 0 < σ → (∀ s ∈ Set.Ioo 0 σ, (famModel θ σ s).IsMarketPrice p) →
      (∃ C > 0, ∃ δ > 0, ∀ s ∈ Set.Ioo 0 σ, s < δ → ∀ rhat c,
        IsOptimal3 (famModel θ σ s) p rhat c → ∀ l : ℕ, IsFullRefundPolicy p l rhat →
          C / s ≤ (l : ℝ)) ∧
      ∀ l : ℕ, Tendsto (fun s => optValueRefund (famModel θ σ s) p l) (𝓝[>] 0)
        (𝓝 (p * stdNormalCDF ((θ - p) / σ)))) := by
          (
          classical
          have hP1 : ∀ (M : Model), M.Valid → ∀ (p : ℝ) (g r : ℝ → ℝ), IsAdmissibleReward p g →
            IsAdmissibleReward p r → ∀ (z : ℝ) (N : ℕ),
            (∀ k ∈ Finset.range (N+1), ∫ v, g v * (v ^ k * Real.exp (M.postMean z / M.σv2 * v) *
                gaussianPDFReal 0 M.σv2.toNNReal v) =
              ∫ v, r v * (v ^ k * Real.exp (M.postMean z / M.σv2 * v) *
                gaussianPDFReal 0 M.σv2.toNNReal v)) →
            ∀ i : ℕ, i ≤ N → iteratedDeriv i (M.condReward g) z = iteratedDeriv i (M.condReward r) z := by
            intro M hM p g r hg hr z N hmom i hi
            have hb : 0 < M.σv2 := by
              have ht := hM.σθ_pos
              have he := hM.σε_pos
              unfold Model.σv2
              positivity
            have hfac : ∀ f : ℝ → ℝ, IsAdmissibleReward p f → ∃ H : ℝ → ℝ, AnalyticOnNhd ℝ H Set.univ ∧
                (∀ (k : ℕ) (t : ℝ), iteratedDeriv k H t =
                  ∫ v, f v * (v ^ k * Real.exp (t * v) * gaussianPDFReal 0 M.σv2.toNNReal v)) ∧
                ∀ x, M.condReward f x = Real.exp (-(M.postMean x) ^ 2 / (2 * M.σv2)) *
                  H (M.postMean x / M.σv2) := by
              intro f hf
              let μ : Measure ℝ := gaussianReal 0 M.σv2.toNNReal
              let ν : Measure ℝ := μ.withDensity (fun v => ENNReal.ofReal (f v))
              have hfm : Measurable (fun v => ENNReal.ofReal (f v)) := hf.1.ennreal_ofReal
              have hfin : ∀ᵐ v : ℝ ∂μ, ENNReal.ofReal (f v) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
              have hexp : ∀ t : ℝ, Integrable (fun v : ℝ => Real.exp (t * v)) ν := by
                intro t
                rw [integrable_withDensity_iff_integrable_smul' hfm hfin]
                simp only [ENNReal.toReal_ofReal (hf.2 _).1, smul_eq_mul]
                apply ((integrable_exp_mul_gaussianReal t).const_mul p).mono'
                · exact (hf.1.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
                · exact ae_of_all _ fun v => by
                    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf.2 v).1 (Real.exp_pos _).le)]
                    exact mul_le_mul_of_nonneg_right (hf.2 v).2 (Real.exp_pos _).le
              have hdom : integrableExpSet id ν = Set.univ := by
                ext t
                simp only [Set.mem_univ, iff_true, integrableExpSet, Set.mem_ofPred_eq, id_eq]
                exact hexp t
              have hint : ∀ t, t ∈ interior (integrableExpSet id ν) := by
                intro t; rw [hdom, interior_univ]; exact Set.mem_univ t
              refine ⟨mgf id ν, fun t _ => analyticAt_mgf (hint t), ?_, ?_⟩
              · intro k t
                rw [iteratedDeriv_mgf (hint t) k, integral_withDensity_eq_integral_toReal_smul hfm hfin]
                simp only [ENNReal.toReal_ofReal (hf.2 _).1, smul_eq_mul, id_eq]
                rw [integral_gaussianReal_eq_integral_smul (ne_of_gt (Real.toNNReal_pos.mpr hb))]
                apply integral_congr_ae
                exact ae_of_all _ fun v => by simp only [smul_eq_mul]; ring
              · intro x
                set m := M.postMean x
                change (∫ v, f v ∂gaussianReal m M.σv2.toNNReal) = _
                rw [mgf, integral_withDensity_eq_integral_toReal_smul hfm hfin]
                simp only [ENNReal.toReal_ofReal (hf.2 _).1, smul_eq_mul, id_eq]
                rw [← integral_const_mul]
                rw [integral_gaussianReal_eq_integral_smul (ne_of_gt (Real.toNNReal_pos.mpr hb)),
                  integral_gaussianReal_eq_integral_smul (ne_of_gt (Real.toNNReal_pos.mpr hb))]
                apply integral_congr_ae
                exact ae_of_all _ fun v => by
                  simp only [gaussianPDFReal, Real.toNNReal_of_nonneg hb.le, NNReal.coe_mk, smul_eq_mul,
                    sub_zero]
                  rw [show -((v - m) ^ 2) / (2 * M.σv2) =
                      -v ^ 2 / (2 * M.σv2) + (-m ^ 2 / (2 * M.σv2) + m / M.σv2 * v) by
                    field_simp; ring]
                  rw [Real.exp_add, Real.exp_add]
                  ring
            obtain ⟨Hg, hHga, hHgd, hHgc⟩ := hfac g hg
            obtain ⟨Hr, hHra, hHrd, hHrc⟩ := hfac r hr
            set t0 := M.postMean z / M.σv2 with ht0
            let D : ℝ → ℝ := fun t => Hg t - Hr t
            have hDa : AnalyticAt ℝ D t0 := (hHga t0 (Set.mem_univ _)).fun_sub (hHra t0 (Set.mem_univ _))
            have hDord : ((N + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt D t0 := by
              rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hDa]
              intro k hk
              change iteratedDeriv k (fun t => Hg t - Hr t) t0 = 0
              rw [iteratedDeriv_fun_sub (hHga t0 (Set.mem_univ _)).contDiffAt
                (hHra t0 (Set.mem_univ _)).contDiffAt, hHgd, hHrd,
                hmom k (Finset.mem_range.mpr hk), sub_self]
            obtain ⟨h, hha, hhe⟩ := (natCast_le_analyticOrderAt hDa).mp hDord
            -- the affine map
            let a : ℝ → ℝ := fun x => M.postMean x / M.σv2
            have ha : ∀ x, a x - t0 = M.tau / M.σv2 * (x - z) := by
              intro x
              simp only [a, ht0, Model.postMean]
              field_simp
              ring
            have haA : AnalyticAt ℝ a z := by
              simp only [a, Model.postMean]; fun_prop
            have hacont : Tendsto a (𝓝 z) (𝓝 t0) := by
              have := haA.continuousAt.tendsto
              simpa [a, ht0] using this
            let E : ℝ → ℝ := fun x => Real.exp (-(M.postMean x) ^ 2 / (2 * M.σv2))
            have hEa : AnalyticAt ℝ E z := by
              simp only [E, Model.postMean]; fun_prop
            let V : ℝ → ℝ := fun x => M.condReward g x - M.condReward r x
            have hVeq : V = fun x => E x * D (a x) := by
              funext x
              simp only [V, hHgc, hHrc, E, D, a]
              ring
            have hVa : AnalyticAt ℝ V z := by
              rw [hVeq]
              exact hEa.mul (AnalyticAt.comp (g := D) (f := a) (by simpa [ht0] using hDa) haA)
            have hVord : ((N + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt V z := by
              rw [natCast_le_analyticOrderAt hVa]
              refine ⟨fun x => (M.tau / M.σv2) ^ (N + 1) * (E x * h (a x)), ?_, ?_⟩
              · exact analyticAt_const.mul (hEa.mul (AnalyticAt.comp (g := h) (f := a)
                  (by simpa [ht0] using hha) haA))
              · have hev := hacont.eventually hhe
                filter_upwards [hev] with x hx
                rw [hVeq]
                simp only [smul_eq_mul] at hx ⊢
                rw [hx, ha x, mul_pow]
                ring
            have hVi := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hVa).mp hVord i
              (Nat.lt_succ_of_le hi)
            have hga : AnalyticAt ℝ (M.condReward g) z := by
              have : M.condReward g = fun x => E x * Hg (a x) := funext fun x => hHgc x
              rw [this]; exact hEa.mul ((hHga _ (Set.mem_univ _)).comp haA)
            have hra : AnalyticAt ℝ (M.condReward r) z := by
              have : M.condReward r = fun x => E x * Hr (a x) := funext fun x => hHrc x
              rw [this]; exact hEa.mul ((hHra _ (Set.mem_univ _)).comp haA)
            have := hVi
            simp only [V] at this
            rw [iteratedDeriv_fun_sub hga.contDiffAt hra.contDiffAt] at this
            linarith
          have hP2 : ∀ (M : Model), M.Valid → ∀ (p c : ℝ) (g : ℝ → ℝ), IsAdmissibleReward p g →
            Integrable (fun v => g v * (stdNormalCDF ((v - c) / M.σε) *
                gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v)) ∧
            (∀ z : ℝ, ∀ k : ℕ, Integrable (fun v => g v * (v ^ k * Real.exp (M.postMean z / M.σv2 * v) *
                gaussianPDFReal 0 M.σv2.toNNReal v))) ∧
            M.expectedProfit p g c = p * ∫ v, M.salesVolume c v ∂M.prior -
              ∫ v, g v * (stdNormalCDF ((v - c) / M.σε) * gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v) := by
            intro M hM p c g hg
            have hpdf : ∀ x : ℝ, stdNormalPDF x = gaussianPDFReal 0 1 x := by
              intro x
              simp [stdNormalPDF, gaussianPDFReal, one_div]
            have hpdfInt : Integrable stdNormalPDF := by
              simpa only [show stdNormalPDF = gaussianPDFReal 0 1 from funext hpdf] using
                integrable_gaussianPDFReal 0 1
            have hpdfPos : ∀ x : ℝ, 0 < stdNormalPDF x := by
              intro x
              rw [hpdf]
              exact gaussianPDFReal_pos 0 1 x one_ne_zero
            have hcdfIntegral : ∀ x : ℝ, stdNormalCDF x = ∫ z in Set.Iic x, stdNormalPDF z := by
              intro x
              simp only [stdNormalCDF, stdNormalPDF, integral_const_mul]
            have hcdfBounds : ∀ x : ℝ, 0 ≤ stdNormalCDF x ∧ stdNormalCDF x ≤ 1 := by
              intro x
              rw [hcdfIntegral]
              constructor
              · exact integral_nonneg (fun z => le_of_lt (hpdfPos z))
              · calc
                  (∫ z in Set.Iic x, stdNormalPDF z) ≤ ∫ z, stdNormalPDF z :=
                    integral_mono_measure Measure.restrict_le_self
                      (ae_of_all _ (fun z => le_of_lt (hpdfPos z))) hpdfInt
                  _ = 1 := by
                    simpa only [show stdNormalPDF = gaussianPDFReal 0 1 from funext hpdf] using
                      integral_gaussianPDFReal_eq_one 0 (v := 1) one_ne_zero
            have hcdfEq : ∀ x : ℝ, stdNormalCDF x = cdf (gaussianReal 0 1) x := by
              intro x
              rw [hcdfIntegral, cdf_eq_real, measureReal_def,
                gaussianReal_apply_eq_integral 0 (v := 1) one_ne_zero]
              rw [ENNReal.toReal_ofReal (integral_nonneg fun z => gaussianPDFReal_nonneg 0 1 z)]
              exact setIntegral_congr_fun measurableSet_Iic (fun z _ => hpdf z)
            have hcdfMeas : Measurable stdNormalCDF := by
              have h : stdNormalCDF = cdf (gaussianReal 0 1) := funext hcdfEq
              rw [h]
              exact (monotone_cdf (gaussianReal 0 1)).measurable
            have hb : 0 < M.σv2 := by
              have ht := hM.σθ_pos
              have he := hM.σε_pos
              unfold Model.σv2
              positivity
            have hvar : (M.σθ ^ 2).toNNReal ≠ 0 :=
              ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos hM.σθ_pos))
            have hbv : M.σv2.toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hb)
            have hgm : Measurable g := hg.1
            have hgb : ∀ v, ‖g v‖ ≤ p := fun v => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hg.2 v).1]; exact (hg.2 v).2
            have hSmeas : Measurable (fun v => stdNormalCDF ((v - c) / M.σε)) :=
              hcdfMeas.comp ((measurable_id.sub measurable_const).div_const _)
            have hwInt : Integrable (fun v => stdNormalCDF ((v - c) / M.σε) *
                gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v) := by
              apply (integrable_gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal).bdd_mul hSmeas.aestronglyMeasurable
              exact ae_of_all _ fun v => by
                rw [Real.norm_eq_abs, abs_of_nonneg (hcdfBounds _).1]; exact (hcdfBounds _).2
            refine ⟨?_, ?_, ?_⟩
            · exact hwInt.bdd_mul hgm.aestronglyMeasurable (ae_of_all _ hgb)
            · intro z k
              have hk : Integrable (fun v : ℝ => v ^ k * Real.exp (M.postMean z / M.σv2 * v) *
                  gaussianPDFReal 0 M.σv2.toNNReal v) := by
                have h1 := integrable_pow_mul_exp_of_mem_interior_integrableExpSet (X := id)
                  (μ := gaussianReal 0 M.σv2.toNNReal) (v := M.postMean z / M.σv2)
                  (by simp) k
                rw [gaussianReal_of_var_ne_zero 0 hbv,
                  integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 _)
                    (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h1
                refine h1.congr (ae_of_all _ fun v => ?_)
                simp only [toReal_gaussianPDF, smul_eq_mul, id_eq]
                ring
              exact hk.bdd_mul hgm.aestronglyMeasurable (ae_of_all _ hgb)
            · have : IsProbabilityMeasure M.prior := by unfold Model.prior; infer_instance
              have hsm : Measurable (M.salesVolume c) := hSmeas
              have hsb : ∀ v, ‖M.salesVolume c v‖ ≤ 1 := fun v => by
                unfold Model.salesVolume
                rw [Real.norm_eq_abs, abs_of_nonneg (hcdfBounds _).1]; exact (hcdfBounds _).2
              have hsI : Integrable (M.salesVolume c) M.prior :=
                (integrable_const (1 : ℝ)).mono' hsm.aestronglyMeasurable (ae_of_all _ hsb)
              have hgsI : Integrable (fun v => g v * M.salesVolume c v) M.prior :=
                hsI.bdd_mul hgm.aestronglyMeasurable (ae_of_all _ hgb)
              unfold Model.expectedProfit
              simp only [sub_mul]
              rw [integral_sub (hsI.const_mul p) hgsI, integral_const_mul]
              congr 1
              unfold Model.prior
              rw [integral_gaussianReal_eq_integral_smul hvar]
              apply integral_congr_ae
              exact ae_of_all _ fun v => by
                simp only [smul_eq_mul, Model.salesVolume]
                ring
          have hP3 : ∀ (G : Set (ℝ → ℝ)) (r w : ℝ → ℝ) (T : Finset (ℝ × ℕ)) (κ : ℝ × ℕ → ℝ → ℝ),
            r ∈ G → (∀ g ∈ G, ∀ h ∈ G, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (fun v => (1 - t) * g v + t * h v) ∈ G) →
            (∀ g ∈ G, Integrable (fun v => g v * w v)) →
            (∀ g ∈ G, ∀ q ∈ T, Integrable (fun v => g v * κ q v)) →
            (∀ g ∈ G, (∀ q ∈ T, ∫ v, g v * κ q v = ∫ v, r v * κ q v) → ∫ v, r v * w v ≤ ∫ v, g v * w v) →
            ∃ (l0 : ℝ) (l : ℝ × ℕ → ℝ), (l0 ≠ 0 ∨ ∃ q ∈ T, l q ≠ 0) ∧
              ∀ g ∈ G, ∫ v, r v * (l0 * w v + ∑ q ∈ T, l q * κ q v) ≤
                ∫ v, g v * (l0 * w v + ∑ q ∈ T, l q * κ q v) := by
            intro G r w T κ hr hG hw hκ hopt
            classical
            have hfd : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
                (K : Set E), Convex ℝ K → K.Nonempty → (0 : E) ∉ K →
                ∃ f : E →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∀ x ∈ K, 0 ≤ f x := by
              intro E _ _ _ K hK hne h0
              by_cases hint : (interior K).Nonempty
              · have h0i : (0:E) ∉ interior K := fun h => h0 (interior_subset h)
                obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hK.interior isOpen_interior h0i
                refine ⟨(f : E →ₗ[ℝ] ℝ), ?_, ?_⟩
                · intro hf0
                  obtain ⟨b, hb⟩ := hint
                  have h1 := hf b hb
                  have h2 : (f : E →ₗ[ℝ] ℝ) b = 0 := by rw [hf0]; rfl
                  simp only [map_zero] at h1
                  change f b = 0 at h2
                  linarith
                · intro x hx
                  have hcl : x ∈ closure (interior K) := by
                    rw [hK.closure_interior_eq_closure_of_nonempty_interior hint]
                    exact subset_closure hx
                  have hclosed : IsClosed {y : E | 0 ≤ f y} := isClosed_le continuous_const f.continuous
                  have hsub : interior K ⊆ {y : E | 0 ≤ f y} := by
                    intro y hy
                    have := hf y hy
                    simp only [map_zero] at this
                    exact this.le
                  exact (hclosed.closure_subset_iff.mpr hsub) hcl
              · have hspan : affineSpan ℝ K ≠ ⊤ := fun h => hint ((hK.interior_nonempty_iff_affineSpan_eq_top).mpr h)
                have hdir : vectorSpan ℝ K < ⊤ := by
                  rw [lt_top_iff_ne_top]
                  intro htop
                  apply hspan
                  rw [← AffineSubspace.direction_eq_top_iff_of_nonempty (hne.mono (subset_affineSpan ℝ K)),
                    direction_affineSpan]
                  exact htop
                obtain ⟨f, hf0, hfmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hdir inferInstance
                obtain ⟨x0, hx0⟩ := hne
                have hconst : ∀ x ∈ K, f x = f x0 := by
                  intro x hx
                  have hm : x - x0 ∈ vectorSpan ℝ K := vsub_mem_vectorSpan ℝ hx hx0
                  have : f (x - x0) = 0 := by
                    have : f (x - x0) ∈ (vectorSpan ℝ K).map f := Submodule.mem_map_of_mem hm
                    rw [hfmap] at this
                    simpa using this
                  rw [map_sub] at this
                  linarith
                by_cases hs : 0 ≤ f x0
                · exact ⟨f, hf0, fun x hx => by rw [hconst x hx]; exact hs⟩
                · refine ⟨-f, neg_ne_zero.mpr hf0, fun x hx => ?_⟩
                  rw [LinearMap.neg_apply, hconst x hx]
                  linarith
            -- the finite-dim space
            let A : (ℝ → ℝ) → (Option ↥T → ℝ) := fun g o => match o with
              | none => ∫ v, g v * w v
              | some q => ∫ v, g v * κ q.1 v
            let e : Option ↥T → ℝ := fun o => if o = none then 1 else 0
            let K : Set (Option ↥T → ℝ) := {x | ∃ g ∈ G, ∃ s : ℝ, 0 < s ∧ x = A g - A r + s • e}
            have hlin : ∀ g ∈ G, ∀ h ∈ G, ∀ t : ℝ,
                A (fun v => (1 - t) * g v + t * h v) = (1 - t) • A g + t • A h := by
              intro g hg h hh t
              funext o
              cases o with
              | none =>
                simp only [A, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                rw [show (fun v => ((1 - t) * g v + t * h v) * w v) =
                    fun v => (1 - t) * (g v * w v) + t * (h v * w v) by funext v; ring]
                rw [integral_add ((hw g hg).const_mul _) ((hw h hh).const_mul _), integral_const_mul,
                  integral_const_mul]
              | some q =>
                simp only [A, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                rw [show (fun v => ((1 - t) * g v + t * h v) * κ q.1 v) =
                    fun v => (1 - t) * (g v * κ q.1 v) + t * (h v * κ q.1 v) by funext v; ring]
                rw [integral_add ((hκ g hg q.1 q.2).const_mul _) ((hκ h hh q.1 q.2).const_mul _),
                  integral_const_mul, integral_const_mul]
            have hKconv : Convex ℝ K := by
              rintro x ⟨g1, hg1, s1, hs1, rfl⟩ y ⟨g2, hg2, s2, hs2, rfl⟩ a b ha hb hab
              refine ⟨fun v => (1 - b) * g1 v + b * g2 v, hG g1 hg1 g2 hg2 b hb (by linarith),
                a * s1 + b * s2, by
                  rcases ha.lt_or_eq with ha' | ha'
                  · positivity
                  · subst ha'; simp at hab; subst hab; simpa using hs2, ?_⟩
              rw [hlin g1 hg1 g2 hg2 b, show 1 - b = a by linarith]
              funext o
              simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              rw [show b = 1 - a by linarith]
              ring
            have hKne : K.Nonempty := ⟨A r - A r + (1:ℝ) • e, r, hr, 1, one_pos, rfl⟩
            have hK0 : (0 : Option ↥T → ℝ) ∉ K := by
              rintro ⟨g, hg, s, hs, hx⟩
              have hq : ∀ q ∈ T, ∫ v, g v * κ q v = ∫ v, r v * κ q v := by
                intro q hqT
                have := congrFun hx (some ⟨q, hqT⟩)
                simp [A, e] at this
                linarith
              have hn := congrFun hx none
              simp [A, e] at hn
              have := hopt g hg hq
              linarith
            obtain ⟨f, hf0, hf⟩ := hfd (Option ↥T → ℝ) K hKconv hKne hK0
            let l0 : ℝ := f e
            let l : ℝ × ℕ → ℝ := fun q => if h : q ∈ T then f (fun j => if (some ⟨q, h⟩ : Option ↥T) = j then 1 else 0) else 0
            have he : (fun j : Option ↥T => if (none : Option ↥T) = j then (1:ℝ) else 0) = e := by
              funext j; simp only [e]; by_cases h : j = none <;> simp [h, eq_comm]
            have hfexp : ∀ x : Option ↥T → ℝ, f x = x none * l0 + ∑ q ∈ T, x (if h : q ∈ T then some ⟨q, h⟩ else none) * l q := by
              intro x
              rw [LinearMap.pi_apply_eq_sum_univ f x, Fintype.sum_option, he]
              simp only [smul_eq_mul]
              congr 1
              rw [← Finset.sum_coe_sort T]
              apply Finset.sum_congr rfl
              intro q _
              simp [l, dif_pos q.2]
            refine ⟨l0, l, ?_, ?_⟩
            · by_contra hcon
              push Not at hcon
              apply hf0
              apply LinearMap.ext
              intro x
              rw [hfexp x, hcon.1]
              simp only [mul_zero, zero_add, LinearMap.zero_apply]
              apply Finset.sum_eq_zero
              intro q hq
              rw [hcon.2 q hq, mul_zero]
            · intro g hg
              have hint : ∀ h ∈ G, ∫ v, h v * (l0 * w v + ∑ q ∈ T, l q * κ q v) =
                  l0 * A h none + ∑ q ∈ T, l q * ∫ v, h v * κ q v := by
                intro h hh
                rw [show (fun v => h v * (l0 * w v + ∑ q ∈ T, l q * κ q v)) =
                    fun v => l0 * (h v * w v) + ∑ q ∈ T, l q * (h v * κ q v) by
                  funext v; rw [mul_add, Finset.mul_sum]; congr 1; ring; apply Finset.sum_congr rfl; intro q _; ring]
                rw [integral_add ((hw h hh).const_mul _) (integrable_finsetSum _ fun q hq => (hκ h hh q hq).const_mul _),
                  integral_const_mul, integral_finsetSum _ fun q hq => (hκ h hh q hq).const_mul _]
                congr 1
                apply Finset.sum_congr rfl
                intro q _
                rw [integral_const_mul]
              rw [hint r hr, hint g hg]
              have hpos : ∀ s : ℝ, 0 < s → 0 ≤ f (A g - A r) + s * l0 := by
                intro s hs
                have := hf (A g - A r + s • e) ⟨g, hg, s, hs, rfl⟩
                rw [map_add, map_smul, smul_eq_mul] at this
                exact this
              have hD : 0 ≤ f (A g - A r) := by
                by_contra hneg
                push Not at hneg
                set X := f (A g - A r)
                have hs : 0 < -X / (|l0| + 1) := div_pos (by linarith) (by positivity)
                have h1 := hpos _ hs
                have h2 : -X / (|l0| + 1) * l0 ≤ -X / (|l0| + 1) * |l0| :=
                  mul_le_mul_of_nonneg_left (le_abs_self l0) hs.le
                have h3 : -X / (|l0| + 1) * |l0| < -X := by
                  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
                  nlinarith [abs_nonneg l0]
                linarith
              rw [hfexp] at hD
              have hsum : ∀ q ∈ T, (A g - A r) (if h : q ∈ T then some ⟨q, h⟩ else none) * l q =
                  l q * (∫ v, g v * κ q v) - l q * (∫ v, r v * κ q v) := by
                intro q hq
                simp only [dif_pos hq, Pi.sub_apply, A]
                ring
              rw [Finset.sum_congr rfl hsum, Finset.sum_sub_distrib] at hD
              simp only [Pi.sub_apply] at hD
              nlinarith [hD]
          have hP4plus : ∀ (M : Model), M.Valid → ∀ (c : ℝ) (Z : Finset ℝ) (N : ℕ) (l0 : ℝ) (l : ℝ × ℕ → ℝ),
            (l0 ≠ 0 ∨ ∃ q ∈ Z ×ˢ Finset.range (N+1), l q ≠ 0) →
            ∃ A : ℝ, ∀ v, A ≤ v → l0 * (stdNormalCDF ((v - c) / M.σε) * gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v)
              + ∑ q ∈ Z ×ˢ Finset.range (N+1), l q * (v ^ q.2 * Real.exp (M.postMean q.1 / M.σv2 * v) *
                gaussianPDFReal 0 M.σv2.toNNReal v) ≠ 0 := by
            classical
            intro M hM c Z N l0 l hnt
            have hpdf : ∀ x : ℝ, stdNormalPDF x = gaussianPDFReal 0 1 x := by
              intro x
              simp [stdNormalPDF, gaussianPDFReal, one_div]
            have hcdfIntegral : ∀ x : ℝ, stdNormalCDF x = ∫ z in Set.Iic x, stdNormalPDF z := by
              intro x
              simp only [stdNormalCDF, stdNormalPDF, integral_const_mul]
            have hcdfEq : ∀ x : ℝ, stdNormalCDF x = cdf (gaussianReal 0 1) x := by
              intro x
              rw [hcdfIntegral, cdf_eq_real, measureReal_def,
                gaussianReal_apply_eq_integral 0 (v := 1) one_ne_zero]
              rw [ENNReal.toReal_ofReal (integral_nonneg fun z => gaussianPDFReal_nonneg 0 1 z)]
              exact setIntegral_congr_fun measurableSet_Iic (fun z _ => hpdf z)
            have hcdfTop : Tendsto stdNormalCDF atTop (𝓝 1) := by
              have heq : stdNormalCDF = cdf (gaussianReal 0 1) := funext hcdfEq
              rw [heq]
              exact tendsto_cdf_atTop _
            have he := hM.σε_pos
            have hth := hM.σθ_pos
            set T := Z ×ˢ Finset.range (N+1) with hT
            set b := M.σv2 with hb_def
            have hb : 0 < b := by
              rw [hb_def]; unfold Model.σv2; positivity
            have hbθ : b < M.σθ ^ 2 := by
              rw [hb_def]; unfold Model.σv2
              rw [div_lt_iff₀ (by positivity)]
              nlinarith [mul_pos (pow_pos he 2) (pow_pos hth 2), pow_pos hth 4]
            have hbc : ((b.toNNReal : ℝ)) = b := Real.coe_toNNReal _ hb.le
            have hsc : (((M.σθ ^ 2).toNNReal : ℝ)) = M.σθ ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
            have hbne : b.toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hb)
            have hsne : (M.σθ ^ 2).toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr (pow_pos hth 2))
            have htau : 0 < M.tau := by unfold Model.tau; positivity
            let κ : ℝ × ℕ → ℝ → ℝ := fun q v => v ^ q.2 * Real.exp (M.postMean q.1 / b * v) *
              gaussianPDFReal 0 b.toNNReal v
            let S : ℝ → ℝ := fun v => l0 * (stdNormalCDF ((v - c) / M.σε) *
              gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v) + ∑ q ∈ T, l q * κ q v
            -- generic decay: v^k exp(-δ v) → 0
            have hdecay : ∀ (k : ℕ) (δ : ℝ), 0 < δ →
                Tendsto (fun v : ℝ => v ^ k * Real.exp (-(δ * v))) atTop (𝓝 0) := by
              intro k δ hδ
              have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
                (tendsto_id.const_mul_atTop hδ)
              have h2 := h1.const_mul ((δ ^ k)⁻¹)
              rw [mul_zero] at h2
              refine h2.congr' (Eventually.of_forall fun v => ?_)
              simp only [Function.comp, id]
              rw [mul_pow]
              field_simp
            suffices key : ∃ (D : ℝ → ℝ) (L : ℝ), L ≠ 0 ∧ (∀ᶠ v in atTop, 0 < D v) ∧
                Tendsto (fun v => S v / D v) atTop (𝓝 L) by
              obtain ⟨D, L, hL, hD, hlim⟩ := key
              have hev := (hlim.eventually_ne hL).and hD
              obtain ⟨A, hA⟩ := eventually_atTop.mp hev
              refine ⟨A, fun v hv hS => ?_⟩
              have h := hA v hv
              apply h.1
              rw [show S v = 0 from hS, zero_div]
            by_cases hl0 : l0 ≠ 0
            · refine ⟨fun v => gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v,
                l0 * 1 + ∑ q ∈ T, l q * 0, by simpa using hl0,
                Eventually.of_forall fun v => gaussianPDFReal_pos _ _ v hsne, ?_⟩
              have hDne : ∀ v, gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v ≠ 0 :=
                fun v => ne_of_gt (gaussianPDFReal_pos _ _ v hsne)
              have hrw : ∀ v, S v / gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v =
                  l0 * stdNormalCDF ((v - c) / M.σε) +
                    ∑ q ∈ T, l q * (κ q v / gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v) := by
                intro v
                simp only [S]
                rw [add_div, Finset.sum_div]
                congr 1
                · field_simp [hDne v]
                · apply Finset.sum_congr rfl
                  intro q _
                  ring
              simp only [hrw]
              have hlin : Tendsto (fun v : ℝ => (v - c) / M.σε) atTop atTop :=
                tendsto_atTop_atTop.2 fun x => ⟨x * M.σε + c, fun v hv => by
                  rw [le_div_iff₀ he]; linarith⟩
              refine (tendsto_const_nhds.mul (hcdfTop.comp hlin)).add
                (tendsto_finsetSum _ fun q _ => tendsto_const_nhds.mul ?_)
              -- kernel ratio → 0
              set k := q.2
              set t := M.postMean q.1 / b
              set a : ℝ := 1 / (2 * b) - 1 / (2 * M.σθ ^ 2) with ha_def
              have ha : 0 < a := by
                have : 1 / (2 * M.σθ ^ 2) < 1 / (2 * b) :=
                  one_div_lt_one_div_of_lt (by positivity) (by linarith)
                linarith
              set β : ℝ := t - M.θ / M.σθ ^ 2
              set C : ℝ := Real.sqrt (2 * Real.pi * M.σθ ^ 2) / Real.sqrt (2 * Real.pi * b) *
                Real.exp (M.θ ^ 2 / (2 * M.σθ ^ 2))
              have hiden : ∀ v, κ q v / gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v =
                  Real.sqrt (2 * Real.pi * M.σθ ^ 2) / Real.sqrt (2 * Real.pi * b) * v ^ k *
                    Real.exp (-a * v ^ 2 + β * v + M.θ ^ 2 / (2 * M.σθ ^ 2)) := by
                intro v
                simp only [κ, gaussianPDFReal, hbc, hsc]
                rw [show -a * v ^ 2 + β * v + M.θ ^ 2 / (2 * M.σθ ^ 2) =
                  (t * v + -(v - 0) ^ 2 / (2 * b)) - (-(v - M.θ) ^ 2 / (2 * M.σθ ^ 2)) by
                    simp only [ha_def, β]; field_simp; ring]
                rw [Real.exp_sub, Real.exp_add]
                have h1 : Real.sqrt (2 * Real.pi * b) ≠ 0 := by positivity
                have h2 : Real.sqrt (2 * Real.pi * M.σθ ^ 2) ≠ 0 := by positivity
                field_simp
                change _ = v ^ q.2 * Real.exp (v * (M.postMean q.1 / b))
                rw [mul_div_right_comm, mul_comm (M.postMean q.1 / b) v]
              have hupper : ∀ᶠ v in atTop, κ q v / gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v ≤
                  C * (v ^ k * Real.exp (-v)) := by
                filter_upwards [eventually_ge_atTop (max 0 ((β + 1) / a))] with v hv
                have hv0 : 0 ≤ v := le_trans (le_max_left _ _) hv
                have hv1 : (β + 1) / a ≤ v := le_trans (le_max_right _ _) hv
                have hav : β + 1 ≤ a * v := by rw [div_le_iff₀ ha] at hv1; linarith
                rw [hiden]
                have hexp : Real.exp (-a * v ^ 2 + β * v + M.θ ^ 2 / (2 * M.σθ ^ 2)) ≤
                    Real.exp (M.θ ^ 2 / (2 * M.σθ ^ 2)) * Real.exp (-v) := by
                  rw [← Real.exp_add]
                  apply Real.exp_le_exp.mpr
                  nlinarith [mul_nonneg hv0 (sub_nonneg.mpr hav)]
                have hpos : 0 ≤ Real.sqrt (2 * Real.pi * M.σθ ^ 2) / Real.sqrt (2 * Real.pi * b) * v ^ k := by
                  positivity
                calc Real.sqrt (2 * Real.pi * M.σθ ^ 2) / Real.sqrt (2 * Real.pi * b) * v ^ k *
                      Real.exp (-a * v ^ 2 + β * v + M.θ ^ 2 / (2 * M.σθ ^ 2))
                    ≤ Real.sqrt (2 * Real.pi * M.σθ ^ 2) / Real.sqrt (2 * Real.pi * b) * v ^ k *
                      (Real.exp (M.θ ^ 2 / (2 * M.σθ ^ 2)) * Real.exp (-v)) :=
                      mul_le_mul_of_nonneg_left hexp hpos
                  _ = C * (v ^ k * Real.exp (-v)) := by simp only [C]; ring
              have hlower : ∀ᶠ v in atTop, 0 ≤ κ q v / gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v := by
                filter_upwards [eventually_ge_atTop 0] with v hv
                rw [hiden]; positivity
              have hC := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul C
              rw [mul_zero] at hC
              exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC hlower hupper
            · push Not at hl0
              have hex : ∃ q ∈ T, l q ≠ 0 := hnt.resolve_left (by simpa using hl0)
              set T' := T.filter (fun q => l q ≠ 0)
              have hne : T'.Nonempty := by
                obtain ⟨q, hq, hlq⟩ := hex
                exact ⟨q, Finset.mem_filter.mpr ⟨hq, hlq⟩⟩
              obtain ⟨qs, hqs, hmax⟩ := T'.exists_max_image (fun q => toLex q) hne
              have hqsT : qs ∈ T := (Finset.mem_filter.mp hqs).1
              have hlqs : l qs ≠ 0 := (Finset.mem_filter.mp hqs).2
              refine ⟨κ qs, ∑ q ∈ T, if q = qs then l qs else 0, ?_, ?_, ?_⟩
              · rw [Finset.sum_ite_eq' T qs (fun _ => l qs)]; simp [hqsT, hlqs]
              · filter_upwards [eventually_gt_atTop 0] with v hv
                simp only [κ]
                exact mul_pos (mul_pos (pow_pos hv _) (Real.exp_pos _)) (gaussianPDFReal_pos _ _ v hbne)
              have hrw : ∀ v, S v / κ qs v = ∑ q ∈ T, l q * (κ q v / κ qs v) := by
                intro v
                simp only [S, hl0, zero_mul, zero_add]
                rw [Finset.sum_div]
                apply Finset.sum_congr rfl
                intro q _
                ring
              simp only [hrw]
              apply tendsto_finsetSum
              intro q hq
              by_cases hlq : l q = 0
              · have hqne : q ≠ qs := fun h => hlqs (h ▸ hlq)
                simp only [hlq, zero_mul, if_neg hqne]
                exact tendsto_const_nhds
              by_cases hqq : q = qs
              · subst hqq
                simp only [if_true]
                have : ∀ᶠ v in atTop, l q * (κ q v / κ q v) = l q := by
                  filter_upwards [eventually_gt_atTop 0] with v hv
                  have : κ q v ≠ 0 := by
                    simp only [κ]
                    exact ne_of_gt (mul_pos (mul_pos (pow_pos hv _) (Real.exp_pos _))
                      (gaussianPDFReal_pos _ _ v hbne))
                  rw [div_self this, mul_one]
                exact tendsto_const_nhds.congr' (this.mono fun v h => h.symm)
              · simp only [if_neg hqq]
                rw [show (0 : ℝ) = l q * 0 by ring]
                apply tendsto_const_nhds.mul
                have hle : toLex q ≤ toLex qs := hmax q (Finset.mem_filter.mpr ⟨hq, hlq⟩)
                rw [Prod.Lex.toLex_le_toLex] at hle
                have hratio : ∀ v, 0 < v → κ q v / κ qs v =
                    v ^ q.2 / v ^ qs.2 * Real.exp ((M.postMean q.1 / b - M.postMean qs.1 / b) * v) := by
                  intro v hv
                  simp only [κ]
                  rw [sub_mul, Real.exp_sub]
                  have h1 := gaussianPDFReal_pos 0 b.toNNReal v hbne
                  have h2 := pow_pos hv qs.2
                  field_simp
                have hlow : ∀ᶠ v in atTop, 0 ≤ κ q v / κ qs v := by
                  filter_upwards [eventually_gt_atTop 0] with v hv
                  rw [hratio v hv]; positivity
                rcases hle with hlt | ⟨heq, hk⟩
                · set δ := M.postMean qs.1 / b - M.postMean q.1 / b
                  have hδ : 0 < δ := by
                    simp only [δ]
                    rw [sub_pos, div_lt_div_iff_of_pos_right hb]
                    unfold Model.postMean
                    nlinarith
                  have hup : ∀ᶠ v in atTop, κ q v / κ qs v ≤ v ^ q.2 * Real.exp (-(δ * v)) := by
                    filter_upwards [eventually_ge_atTop 1] with v hv
                    rw [hratio v (by linarith), show (M.postMean q.1 / b - M.postMean qs.1 / b) * v =
                      -(δ * v) by simp only [δ]; ring]
                    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
                    exact div_le_self (pow_nonneg (by linarith) _) (one_le_pow₀ hv)
                  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
                    (hdecay q.2 δ hδ) hlow hup
                · have hk' : q.2 < qs.2 := by
                    rcases lt_or_eq_of_le hk with h | h
                    · exact h
                    · exact absurd (Prod.ext heq h) hqq
                  have hup : ∀ᶠ v in atTop, κ q v / κ qs v ≤ v⁻¹ := by
                    filter_upwards [eventually_ge_atTop 1] with v hv
                    have hv0 : 0 < v := by linarith
                    rw [hratio v hv0, heq, sub_self, zero_mul, Real.exp_zero, mul_one]
                    calc v ^ q.2 / v ^ qs.2 ≤ v ^ q.2 / v ^ (q.2 + 1) :=
                          div_le_div_of_nonneg_left (pow_nonneg hv0.le _) (pow_pos hv0 _)
                            (pow_le_pow_right₀ hv (by omega))
                      _ = v⁻¹ := by rw [pow_succ]; field_simp
                  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
                    tendsto_inv_atTop_zero hlow hup
          have hP4minus : ∀ (M : Model), M.Valid → ∀ (c : ℝ) (Z : Finset ℝ) (N : ℕ) (l0 : ℝ) (l : ℝ × ℕ → ℝ),
            (l0 ≠ 0 ∨ ∃ q ∈ Z ×ˢ Finset.range (N+1), l q ≠ 0) →
            ∃ A : ℝ, ∀ v, v ≤ A → l0 * (stdNormalCDF ((v - c) / M.σε) * gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v)
              + ∑ q ∈ Z ×ˢ Finset.range (N+1), l q * (v ^ q.2 * Real.exp (M.postMean q.1 / M.σv2 * v) *
                gaussianPDFReal 0 M.σv2.toNNReal v) ≠ 0 := by
            have hgi : Integrable (fun z : ℝ => Real.exp (-z ^ 2 / 2)) := by
              have := integrable_exp_neg_mul_sq (b := (1/2 : ℝ)) (by norm_num)
              refine this.congr (ae_of_all _ fun z => ?_)
              simp only
              ring_nf
            have hgzi : Integrable (fun z : ℝ => z * Real.exp (-z ^ 2 / 2)) := by
              have := integrable_mul_exp_neg_mul_sq (b := (1/2 : ℝ)) (by norm_num)
              refine this.congr (ae_of_all _ fun z => ?_)
              simp only
              ring_nf
            have hRa : ∀ u : ℝ, u < 0 → 0 ≤ (∫ z in Set.Iic u, Real.exp (-z ^ 2 / 2)) * Real.exp (u ^ 2 / 2) ∧
                (∫ z in Set.Iic u, Real.exp (-z ^ 2 / 2)) * Real.exp (u ^ 2 / 2) ≤ 1 / (-u) := by
              intro u hu
              have hI0 : 0 ≤ ∫ z in Set.Iic u, Real.exp (-z ^ 2 / 2) :=
                setIntegral_nonneg measurableSet_Iic (fun z _ => (Real.exp_pos _).le)
              refine ⟨mul_nonneg hI0 (Real.exp_pos _).le, ?_⟩
              have hsq : Tendsto (fun z : ℝ => z ^ 2) atBot atTop := by
                have := (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp tendsto_neg_atBot_atTop
                refine this.congr (fun z => ?_)
                simp
              have hlim : Tendsto (fun z : ℝ => -Real.exp (-z ^ 2 / 2)) atBot (𝓝 0) := by
                have h1 : Tendsto (fun z : ℝ => -z ^ 2 / 2) atBot atBot := by
                  have := (hsq.atTop_div_const (by norm_num : (0:ℝ) < 2))
                  have := tendsto_neg_atTop_atBot.comp this
                  refine this.congr (fun z => ?_)
                  simp [neg_div]
                have := (Real.tendsto_exp_atBot.comp h1).neg
                simpa using this
              have hFTC : ∫ z in Set.Iic u, z * Real.exp (-z ^ 2 / 2) = -Real.exp (-u ^ 2 / 2) - 0 := by
                apply integral_Iic_of_hasDerivAt_of_tendsto _ _ hgzi.integrableOn hlim
                · exact (Continuous.continuousWithinAt (by fun_prop))
                · intro z _
                  have h1 : HasDerivAt (fun z : ℝ => -z^2/2) (-z) z := by
                    have := ((hasDerivAt_id z).mul (hasDerivAt_id z)).const_mul (-1/2 : ℝ)
                    have e : (fun z : ℝ => -z^2/2) = fun y => -1/2 * (id y * id y) := by
                      funext x; simp only [id]; ring
                    rw [e]
                    exact this.congr_deriv (by simp only [id]; ring)
                  have h2 := (h1.exp).neg
                  exact h2.congr_deriv (by ring)
              have hmono : ∫ z in Set.Iic u, Real.exp (-z ^ 2 / 2) ≤
                  ∫ z in Set.Iic u, (1 / u) * (z * Real.exp (-z ^ 2 / 2)) := by
                apply setIntegral_mono_on hgi.integrableOn (hgzi.const_mul _).integrableOn measurableSet_Iic
                intro z hz
                have hz' : z ≤ u := hz
                have : 1 ≤ z / u := by rw [le_div_iff_of_neg hu]; linarith
                have hp := Real.exp_pos (-z ^ 2 / 2)
                calc Real.exp (-z ^ 2 / 2) ≤ (z / u) * Real.exp (-z ^ 2 / 2) := by nlinarith
                  _ = (1 / u) * (z * Real.exp (-z ^ 2 / 2)) := by ring
              rw [integral_const_mul, hFTC] at hmono
              have hpos : 0 < Real.exp (u ^ 2 / 2) := Real.exp_pos _
              calc (∫ z in Set.Iic u, Real.exp (-z ^ 2 / 2)) * Real.exp (u ^ 2 / 2)
                  ≤ (1 / u * (-Real.exp (-u ^ 2 / 2) - 0)) * Real.exp (u ^ 2 / 2) :=
                    mul_le_mul_of_nonneg_right hmono hpos.le
                _ = 1 / (-u) := by
                    rw [sub_zero, mul_neg, neg_mul, mul_assoc, ← Real.exp_add]
                    rw [show -u ^ 2 / 2 + u ^ 2 / 2 = 0 by ring, Real.exp_zero]
                    field_simp
            have hRb : ∀ ε : ℝ, 0 < ε → ∀ u ≤ 0, ε * Real.exp (u * ε - ε^2/2) ≤
                (∫ z in Set.Iic u, Real.exp (-z ^ 2 / 2)) * Real.exp (u ^ 2 / 2) := by
              intro ε hε u hu
              have h1 : ∫ z in Set.Icc (u - ε) u, Real.exp (-z ^ 2 / 2) ≤ ∫ z in Set.Iic u, Real.exp (-z ^ 2 / 2) := by
                apply setIntegral_mono_set hgi.integrableOn (ae_of_all _ fun z => (Real.exp_pos _).le)
                exact ae_of_all _ (fun z hz => hz.2)
              have h2 : ∫ z in Set.Icc (u - ε) u, Real.exp (-(u - ε) ^ 2 / 2) ≤
                  ∫ z in Set.Icc (u - ε) u, Real.exp (-z ^ 2 / 2) := by
                apply setIntegral_mono_on (integrableOn_const (by simp) (by simp)) hgi.integrableOn measurableSet_Icc
                intro z hz
                apply Real.exp_le_exp.mpr
                nlinarith [hz.1, hz.2]
              rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at h2
              have hpos : 0 < Real.exp (u ^ 2 / 2) := Real.exp_pos _
              calc ε * Real.exp (u * ε - ε^2/2) = (u - (u - ε)) * Real.exp (-(u - ε) ^ 2 / 2) * Real.exp (u ^ 2 / 2) := by
                    rw [mul_assoc, ← Real.exp_add]
                    congr 2 <;> ring
                _ ≤ _ := mul_le_mul_of_nonneg_right (h2.trans h1) hpos.le
            have hZ1 : ∀ (β : ℝ), 0 < β → ∀ k : ℕ,
                Tendsto (fun v : ℝ => |v| ^ k * Real.exp (β * v)) atBot (𝓝 0) := by
              intro β hβ k
              have h1 : Tendsto (fun v : ℝ => -(β * v)) atBot atTop :=
                tendsto_neg_atBot_atTop.comp (Filter.Tendsto.const_mul_atBot hβ tendsto_id)
              have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp h1).const_mul ((β ^ k)⁻¹)
              rw [mul_zero] at h2
              apply h2.congr'
              filter_upwards [eventually_le_atBot 0] with v hv
              simp only [Function.comp, neg_neg]
              rw [abs_of_nonpos hv, show -(β*v) = β * (-v) by ring, mul_pow]
              have : β ^ k ≠ 0 := pow_ne_zero _ hβ.ne'
              field_simp
            have hZ2 : ∀ (C c : ℝ), Tendsto (fun v : ℝ => C / (c - v)) atBot (𝓝 0) := by
              intro C c
              have : Tendsto (fun v : ℝ => c - v) atBot atTop := by
                simpa [sub_eq_add_neg, add_comm] using tendsto_atTop_add_const_left _ c tendsto_neg_atBot_atTop
              exact tendsto_const_nhds.div_atTop this
            have hZ3 : ∀ (C : ℝ), Tendsto (fun v : ℝ => C / |v|) atBot (𝓝 0) := by
              intro C
              exact tendsto_const_nhds.div_atTop tendsto_abs_atBot_atTop
            have core : ∀ (α e c L0 : ℝ) (R : ℝ → ℝ) (T : Finset (ℝ × ℕ)) (l : ℝ × ℕ → ℝ), 0 < α → 0 < e →
                (∀ u < 0, 0 ≤ R u ∧ R u ≤ 1 / (-u)) →
                (∀ ε : ℝ, 0 < ε → ∀ u ≤ 0, ε * Real.exp (u * ε - ε^2/2) ≤ R u) →
                (L0 ≠ 0 ∨ ∃ q ∈ T, l q ≠ 0) →
                ∀ᶠ v in atBot, L0 * R ((v - c)/e) * Real.exp (α * c * v) +
                  ∑ q ∈ T, l q * (v ^ q.2 * Real.exp (α * q.1 * v)) ≠ 0 := by
              intro α e c L0 R T l hα he hRup hRlow hnt
              have hfin : ∀ (D : ℝ → ℝ) (L : ℝ), L ≠ 0 →
                  Tendsto (fun v => (L0 * R ((v - c)/e) * Real.exp (α * c * v) +
                    ∑ q ∈ T, l q * (v ^ q.2 * Real.exp (α * q.1 * v))) / D v) atBot (𝓝 L) →
                  ∀ᶠ v in atBot, L0 * R ((v - c)/e) * Real.exp (α * c * v) +
                    ∑ q ∈ T, l q * (v ^ q.2 * Real.exp (α * q.1 * v)) ≠ 0 := by
                intro D L hL h
                filter_upwards [h.eventually_ne hL] with v hv hB
                rw [hB, zero_div] at hv
                exact hv rfl
              have hsplit : ∀ (D : ℝ → ℝ) v, (L0 * R ((v - c)/e) * Real.exp (α * c * v) +
                    ∑ q ∈ T, l q * (v ^ q.2 * Real.exp (α * q.1 * v))) / D v =
                  L0 * (R ((v - c)/e) * Real.exp (α * c * v) / D v) +
                    ∑ q ∈ T, l q * (v ^ q.2 * Real.exp (α * q.1 * v)) / D v := by
                intro D v
                rw [add_div, Finset.sum_div, mul_assoc, mul_div_assoc]
              by_cases hC : L0 ≠ 0 ∧ ∀ q ∈ T, l q ≠ 0 → c < q.1
              · obtain ⟨hL0, hTc⟩ := hC
                let D : ℝ → ℝ := fun v => R ((v - c)/e) * Real.exp (α * c * v)
                have hDpos : ∀ v, v ≤ c → 0 < D v := by
                  intro v hv
                  have hu : (v - c)/e ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) he.le
                  have h1 := hRlow 1 one_pos _ hu
                  have h2 : 0 < R ((v-c)/e) := lt_of_lt_of_le (by positivity) h1
                  exact mul_pos h2 (Real.exp_pos _)
                apply hfin D L0 hL0
                refine Tendsto.congr (fun v => (hsplit D v).symm) ?_
                have h1 : Tendsto (fun v => L0 * (R ((v - c)/e) * Real.exp (α * c * v) / D v)) atBot
                    (𝓝 (L0 * 1)) := by
                  apply (tendsto_const_nhds (x := L0 * 1)).congr'
                  filter_upwards [eventually_le_atBot c] with v hv
                  rw [div_self (hDpos v hv).ne']
                have h2 : Tendsto (fun v => ∑ q ∈ T, l q * (v ^ q.2 * Real.exp (α * q.1 * v)) / D v) atBot
                    (𝓝 (∑ q ∈ T, (0:ℝ))) := by
                  apply tendsto_finsetSum
                  intro q hq
                  by_cases hq0 : l q = 0
                  · simp [hq0]
                  have hcz := hTc q hq hq0
                  set δ := α * (q.1 - c) with hδ
                  have hδpos : 0 < δ := mul_pos hα (by linarith)
                  set ε := δ * e / 2 with hε
                  have hεpos : 0 < ε := by positivity
                  set K := |l q| / ε * Real.exp (c * δ / 2 + ε ^ 2 / 2) with hK
                  have hlim := (hZ1 (δ/2) (by linarith) q.2).const_mul K
                  rw [mul_zero] at hlim
                  refine squeeze_zero_norm' ?_ hlim
                  filter_upwards [eventually_le_atBot c] with v hv
                  have hu : (v - c)/e ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) he.le
                  have hlow := hRlow ε hεpos _ hu
                  have hlowpos : 0 < ε * Real.exp ((v - c)/e * ε - ε^2/2) * Real.exp (α * c * v) := by
                    positivity
                  have hle : ε * Real.exp ((v - c)/e * ε - ε^2/2) * Real.exp (α * c * v) ≤ D v :=
                    mul_le_mul_of_nonneg_right hlow (Real.exp_pos _).le
                  have hDp := hDpos v hv
                  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
                    abs_of_pos hDp]
                  calc |l q| * (|v| ^ q.2 * Real.exp (α * q.1 * v)) / D v
                      ≤ |l q| * (|v| ^ q.2 * Real.exp (α * q.1 * v)) /
                          (ε * Real.exp ((v - c)/e * ε - ε^2/2) * Real.exp (α * c * v)) :=
                        div_le_div_of_nonneg_left (by positivity) hlowpos hle
                    _ = K * (|v| ^ q.2 * Real.exp (δ / 2 * v)) := by
                        have hexp : Real.exp (α * q.1 * v) = Real.exp (c * δ / 2 + ε ^ 2 / 2) *
                            Real.exp (δ / 2 * v) * Real.exp ((v - c)/e * ε - ε^2/2) *
                            Real.exp (α * c * v) := by
                          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
                          congr 1
                          rw [hε, hδ]
                          field_simp
                          ring
                        rw [div_eq_iff hlowpos.ne', hexp, hK]
                        field_simp
                have h3 := h1.add h2
                simpa using h3
              · have hex : ∃ q ∈ T, l q ≠ 0 := by
                  rcases hnt with h | h
                  · push Not at hC
                    obtain ⟨q, hq, h1, _⟩ := hC h
                    exact ⟨q, hq, h1⟩
                  · exact h
                have hz0c : L0 ≠ 0 → ∃ q ∈ T, l q ≠ 0 ∧ q.1 ≤ c := by
                  intro h
                  push Not at hC
                  obtain ⟨q, hq, h1, h2⟩ := hC h
                  exact ⟨q, hq, h1, h2⟩
                set T' := T.filter (fun q => l q ≠ 0) with hT'
                have hT'ne : T'.Nonempty := by
                  obtain ⟨q, hq, h0⟩ := hex
                  exact ⟨q, Finset.mem_filter.mpr ⟨hq, h0⟩⟩
                set z0 := (T'.image Prod.fst).min' (hT'ne.image _) with hz0
                have hz0mem : z0 ∈ T'.image Prod.fst := Finset.min'_mem _ _
                have hz0le : ∀ q ∈ T, l q ≠ 0 → z0 ≤ q.1 := fun q hq h0 =>
                  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hq, h0⟩))
                set T0 := T'.filter (fun q => q.1 = z0) with hT0
                have hT0ne : T0.Nonempty := by
                  obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp hz0mem
                  exact ⟨q, Finset.mem_filter.mpr ⟨hq, hqe⟩⟩
                set d := (T0.image Prod.snd).max' (hT0ne.image _) with hd
                have hdmem : d ∈ T0.image Prod.snd := Finset.max'_mem _ _
                have hdle : ∀ q ∈ T, l q ≠ 0 → q.1 = z0 → q.2 ≤ d := fun q hq h0 he =>
                  Finset.le_max' _ _ (Finset.mem_image_of_mem _
                    (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hq, h0⟩, he⟩))
                have hqd : (z0, d) ∈ T ∧ l (z0, d) ≠ 0 := by
                  obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp hdmem
                  have hq' := Finset.mem_filter.mp hq
                  have hq'' := Finset.mem_filter.mp hq'.1
                  have : q = (z0, d) := Prod.ext hq'.2 hqe
                  rw [← this]
                  exact hq''
                have hzc : L0 ≠ 0 → z0 ≤ c := by
                  intro h
                  obtain ⟨q, hq, h1, h2⟩ := hz0c h
                  exact (hz0le q hq h1).trans h2
                let D : ℝ → ℝ := fun v => v ^ d * Real.exp (α * z0 * v)
                have hDabs : ∀ v : ℝ, v ≤ -1 → Real.exp (α * z0 * v) ≤ |D v| ∧ D v ≠ 0 := by
                  intro v hv
                  have h1 : 1 ≤ |v| := by rw [abs_of_neg (by linarith)]; linarith
                  have h2 : 1 ≤ |v| ^ d := one_le_pow₀ h1
                  have h3 : |D v| = |v| ^ d * Real.exp (α * z0 * v) := by
                    simp only [D, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
                  refine ⟨?_, ?_⟩
                  · rw [h3]
                    nlinarith [Real.exp_pos (α * z0 * v)]
                  · intro h0
                    have : |D v| = 0 := by rw [h0, abs_zero]
                    rw [h3] at this
                    nlinarith [Real.exp_pos (α * z0 * v)]
                apply hfin D (l (z0, d)) hqd.2
                refine Tendsto.congr (fun v => (hsplit D v).symm) ?_
                have h1 : Tendsto (fun v => L0 * (R ((v - c)/e) * Real.exp (α * c * v) / D v)) atBot
                    (𝓝 0) := by
                  by_cases hL0 : L0 = 0
                  · simp [hL0]
                  have hzc' := hzc hL0
                  refine squeeze_zero_norm' ?_ (hZ2 (|L0| * e) c)
                  filter_upwards [eventually_le_atBot (min (c - e) (-1))] with v hv
                  have hv1 : v ≤ -1 := hv.trans (min_le_right _ _)
                  have hv2 : v ≤ c - e := hv.trans (min_le_left _ _)
                  have hu : (v - c)/e < 0 := div_neg_of_neg_of_pos (by linarith) he
                  obtain ⟨hR0, hR1⟩ := hRup _ hu
                  have hRe : 1 / (-((v - c)/e)) = e / (c - v) := by
                    rw [show -((v - c)/e) = (c - v)/e by ring, one_div_div]
                  obtain ⟨hD1, hD2⟩ := hDabs v hv1
                  have hexp1 : Real.exp (α * c * v) / Real.exp (α * z0 * v) ≤ 1 := by
                    rw [← Real.exp_sub, Real.exp_le_one_iff]
                    have : α * c * v - α * z0 * v = (α * (c - z0)) * v := by ring
                    rw [this]
                    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα.le (by linarith)) (by linarith)
                  rw [norm_mul, norm_div, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
                    Real.norm_eq_abs, abs_of_nonneg hR0, abs_of_pos (Real.exp_pos _)]
                  have hDp : 0 < |D v| := abs_pos.mpr hD2
                  calc |L0| * (R ((v - c)/e) * Real.exp (α * c * v) / |D v|)
                      ≤ |L0| * (R ((v - c)/e) * Real.exp (α * c * v) / Real.exp (α * z0 * v)) := by
                        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
                        exact div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hD1
                    _ = |L0| * (R ((v - c)/e) * (Real.exp (α * c * v) / Real.exp (α * z0 * v))) := by
                        rw [mul_div_assoc]
                    _ ≤ |L0| * (R ((v - c)/e) * 1) := by
                        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
                        exact mul_le_mul_of_nonneg_left hexp1 hR0
                    _ ≤ |L0| * e / (c - v) := by
                        rw [mul_one, mul_div_assoc]
                        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
                        rw [← hRe]
                        exact hR1
                have h2 : Tendsto (fun v => ∑ q ∈ T, l q * (v ^ q.2 * Real.exp (α * q.1 * v)) / D v) atBot
                    (𝓝 (∑ q ∈ T, if q = (z0, d) then l q else 0)) := by
                  apply tendsto_finsetSum
                  intro q hq
                  by_cases hqe : q = (z0, d)
                  · rw [if_pos hqe]
                    apply tendsto_const_nhds.congr'
                    filter_upwards [eventually_le_atBot (-1)] with v hv
                    rw [hqe, mul_div_assoc, div_self (hDabs v hv).2, mul_one]
                  rw [if_neg hqe]
                  by_cases hq0 : l q = 0
                  · simp [hq0]
                  have hzq := hz0le q hq hq0
                  rcases eq_or_lt_of_le hzq with hzeq | hzlt
                  · have hk : q.2 < d := lt_of_le_of_ne (hdle q hq hq0 hzeq.symm)
                      (fun h => hqe (Prod.ext hzeq.symm h))
                    refine squeeze_zero_norm' ?_ (hZ3 |l q|)
                    filter_upwards [eventually_le_atBot (-1)] with v hv
                    obtain ⟨hD1, hD2⟩ := hDabs v hv
                    have h1 : 1 ≤ |v| := by rw [abs_of_neg (by linarith)]; linarith
                    have hv0 : 0 < |v| := by linarith
                    have hpow : |v| ^ q.2 * |v| ≤ |v| ^ d := by
                      have : d = q.2 + (d - q.2) := by omega
                      rw [this, pow_add]
                      apply mul_le_mul_of_nonneg_left _ (by positivity)
                      exact le_self_pow₀ h1 (by omega)
                    have heq : ‖l q * (v ^ q.2 * Real.exp (α * q.1 * v)) / D v‖ =
                        |l q| * (|v| ^ q.2 / |v| ^ d) := by
                      simp only [D, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
                        ← hzeq]
                      field_simp
                    rw [heq]
                    have : |v| ^ q.2 / |v| ^ d ≤ 1 / |v| := by
                      rw [div_le_div_iff₀ (by positivity) hv0]
                      nlinarith [pow_pos hv0 q.2]
                    calc |l q| * (|v| ^ q.2 / |v| ^ d) ≤ |l q| * (1 / |v|) :=
                          mul_le_mul_of_nonneg_left this (abs_nonneg _)
                      _ = |l q| / |v| := by ring
                  · have hlim := (hZ1 (α * (q.1 - z0)) (mul_pos hα (by linarith)) q.2).const_mul |l q|
                    rw [mul_zero] at hlim
                    refine squeeze_zero_norm' ?_ hlim
                    filter_upwards [eventually_le_atBot (-1)] with v hv
                    obtain ⟨hD1, hD2⟩ := hDabs v hv
                    have hDp : 0 < |D v| := abs_pos.mpr hD2
                    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
                    calc |l q| * (|v| ^ q.2 * Real.exp (α * q.1 * v)) / |D v|
                        ≤ |l q| * (|v| ^ q.2 * Real.exp (α * q.1 * v)) / Real.exp (α * z0 * v) :=
                          div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hD1
                      _ = |l q| * (|v| ^ q.2 * Real.exp (α * (q.1 - z0) * v)) := by
                          rw [show α * (q.1 - z0) * v = α * q.1 * v - α * z0 * v by ring, Real.exp_sub]
                          field_simp
                have h3 := h1.add h2
                rw [Finset.sum_ite_eq' T (z0, d) l, if_pos hqd.1, zero_add] at h3
                exact h3
            intro M hM c Z N l0 l hnt
            have he := hM.σε_pos
            have hs := hM.σθ_pos
            set T := Z ×ˢ Finset.range (N+1) with hT
            have hb : 0 < M.σv2 := by unfold Model.σv2; positivity
            have hcoe1 : ((M.σθ ^ 2).toNNReal : ℝ) = M.σθ ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
            have hcoe2 : (M.σv2.toNNReal : ℝ) = M.σv2 := Real.coe_toNNReal _ hb.le
            set α : ℝ := 1 / M.σε ^ 2 with hα
            set β : ℝ := M.θ / M.σθ ^ 2 with hβ
            have hαpos : 0 < α := by positivity
            have ht : ∀ z v : ℝ, M.postMean z / M.σv2 * v = α * z * v + β * v := by
              intro z v
              simp only [Model.postMean, Model.tau, Model.σv2, hα, hβ]
              field_simp
              ring
            set Kc : ℝ := Real.exp (-c ^ 2 / (2 * M.σε ^ 2) - M.θ ^ 2 / (2 * M.σθ ^ 2)) with hKc
            have hE1 : ∀ v : ℝ, Real.exp (-(v - M.θ) ^ 2 / (2 * M.σθ ^ 2)) =
                Real.exp (-v ^ 2 / (2 * M.σv2)) * Real.exp (((v - c) / M.σε) ^ 2 / 2) *
                  Real.exp (α * c * v) * Real.exp (β * v) * Kc := by
              intro v
              rw [hKc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              congr 1
              simp only [Model.σv2, hα, hβ]
              field_simp
              ring
            let R : ℝ → ℝ := fun u => (∫ z in Set.Iic u, Real.exp (-z ^ 2 / 2)) * Real.exp (u ^ 2 / 2)
            set C1 : ℝ := (1 / Real.sqrt (2 * Real.pi)) * (Real.sqrt (2 * Real.pi * M.σθ ^ 2))⁻¹ * Kc with hC1
            set K0 : ℝ := (Real.sqrt (2 * Real.pi * M.σv2))⁻¹ with hK0
            have hC1pos : 0 < C1 := by
              have : 0 < Real.sqrt (2 * Real.pi * M.σθ ^ 2) := Real.sqrt_pos.mpr (by positivity)
              have : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
              positivity
            have hK0pos : 0 < K0 := by
              have : 0 < Real.sqrt (2 * Real.pi * M.σv2) := Real.sqrt_pos.mpr (by positivity)
              positivity
            have hid : ∀ v : ℝ, l0 * (stdNormalCDF ((v - c) / M.σε) * gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v)
                + ∑ q ∈ T, l q * (v ^ q.2 * Real.exp (M.postMean q.1 / M.σv2 * v) *
                  gaussianPDFReal 0 M.σv2.toNNReal v) =
                Real.exp (-v ^ 2 / (2 * M.σv2)) * Real.exp (β * v) *
                  ((l0 * C1) * R ((v - c) / M.σε) * Real.exp (α * c * v) +
                    ∑ q ∈ T, (K0 * l q) * (v ^ q.2 * Real.exp (α * q.1 * v))) := by
              intro v
              have hsum : ∑ q ∈ T, l q * (v ^ q.2 * Real.exp (M.postMean q.1 / M.σv2 * v) *
                  gaussianPDFReal 0 M.σv2.toNNReal v) = Real.exp (-v ^ 2 / (2 * M.σv2)) * Real.exp (β * v) *
                    ∑ q ∈ T, (K0 * l q) * (v ^ q.2 * Real.exp (α * q.1 * v)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun q _ => ?_)
                rw [ht q.1 v, Real.exp_add]
                simp only [gaussianPDFReal, hcoe2, sub_zero, hK0]
                ring
              have hw : l0 * (stdNormalCDF ((v - c) / M.σε) * gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v) =
                  Real.exp (-v ^ 2 / (2 * M.σv2)) * Real.exp (β * v) *
                    ((l0 * C1) * R ((v - c) / M.σε) * Real.exp (α * c * v)) := by
                unfold stdNormalCDF
                simp only [gaussianPDFReal, hcoe1]
                rw [hE1 v]
                simp only [R, hC1]
                ring
              rw [hw, hsum]
              ring
            have hnt' : l0 * C1 ≠ 0 ∨ ∃ q ∈ T, K0 * l q ≠ 0 := by
              rcases hnt with h | ⟨q, hq, h⟩
              · exact Or.inl (mul_ne_zero h hC1pos.ne')
              · exact Or.inr ⟨q, hq, mul_ne_zero hK0pos.ne' h⟩
            have hev := core α M.σε c (l0 * C1) R T (fun q => K0 * l q) hαpos he hRa hRb hnt'
            obtain ⟨A, hA⟩ := Filter.eventually_atBot.mp hev
            refine ⟨A, fun v hv => ?_⟩
            rw [hid v]
            exact mul_ne_zero (mul_ne_zero (Real.exp_pos _).ne' (Real.exp_pos _).ne') (hA v hv)
          have hP4an : ∀ (M : Model), M.Valid → ∀ (c : ℝ) (T : Finset (ℝ × ℕ)) (l0 : ℝ) (l : ℝ × ℕ → ℝ),
            AnalyticOnNhd ℝ (fun v => l0 * (stdNormalCDF ((v - c) / M.σε) * gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v)
              + ∑ q ∈ T, l q * (v ^ q.2 * Real.exp (M.postMean q.1 / M.σv2 * v) *
                gaussianPDFReal 0 M.σv2.toNNReal v)) Set.univ ∧
            Integrable (fun v => l0 * (stdNormalCDF ((v - c) / M.σε) * gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v)
              + ∑ q ∈ T, l q * (v ^ q.2 * Real.exp (M.postMean q.1 / M.σv2 * v) *
                gaussianPDFReal 0 M.σv2.toNNReal v)) := by
            intro M hM c T l0 l
            -- Φ as an mgf
            let ν : Measure ℝ := (gaussianReal 0 1).restrict (Set.Iic 0)
            have hνexp : integrableExpSet id ν = Set.univ := by
              ext t
              simp only [Set.mem_univ, iff_true, integrableExpSet, Set.mem_setOf_eq, id_eq]
              exact (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t).restrict
            have hPhi : ∀ x : ℝ, stdNormalCDF x =
                Real.exp (-x ^ 2 / 2) * mgf id ν (-x) := by
              intro x
              have h1 : stdNormalCDF x = ∫ z in Set.Iic x, gaussianPDFReal 0 1 z := by
                simp only [stdNormalCDF, gaussianPDFReal, integral_const_mul]
                simp
              rw [h1, ← integral_indicator measurableSet_Iic,
                ← integral_add_right_eq_self _ x]
              rw [mgf, ← integral_const_mul]
              simp only [ν, id_eq]
              rw [← integral_indicator measurableSet_Iic,
                integral_gaussianReal_eq_integral_smul one_ne_zero]
              congr 1
              funext y
              simp only [Set.indicator, Set.mem_Iic, smul_eq_mul]
              by_cases hy : y ≤ 0
              · have hy' : y + x ≤ x := by linarith
                simp only [hy, hy', if_true]
                simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
                rw [show -((y + x) ^ 2) / 2 = -x ^ 2 / 2 + (-x * y + -y ^ 2 / 2) by ring,
                  Real.exp_add, Real.exp_add]
                ring
              · have hy' : ¬ y + x ≤ x := by intro h; exact hy (by linarith)
                simp [hy, hy']
            have hPhiA : ∀ x : ℝ, AnalyticAt ℝ stdNormalCDF x := by
              intro x
              have he : stdNormalCDF = fun x => Real.exp (-x ^ 2 / 2) * mgf id ν (-x) := funext hPhi
              rw [he]
              have h1 : AnalyticAt ℝ (fun x : ℝ => Real.exp (-x ^ 2 / 2)) x := by fun_prop
              exact h1.mul ((analyticAt_mgf (X := id) (μ := ν) (by simp [hνexp])).comp analyticAt_id.neg)
            have hgA : ∀ (μ : ℝ) (b : NNReal) (x : ℝ), AnalyticAt ℝ (gaussianPDFReal μ b) x := by
              intro μ b x
              have : gaussianPDFReal μ b = fun x => (√(2 * Real.pi * b))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * b)) := by
                funext y; rfl
              rw [this]
              fun_prop
            have hbound : ∀ x, ‖stdNormalCDF x‖ ≤ 1 := by
              intro x
              rw [Real.norm_eq_abs, abs_le]
              have h0 : 0 ≤ stdNormalCDF x := by
                unfold stdNormalCDF
                exact mul_nonneg (by positivity) (integral_nonneg fun _ => (Real.exp_pos _).le)
              constructor
              · linarith
              · have hc : stdNormalCDF x = cdf (gaussianReal 0 1) x := by
                  rw [cdf_eq_real, measureReal_def,
                    gaussianReal_apply_eq_integral 0 (v := 1) one_ne_zero,
                    ENNReal.toReal_ofReal (integral_nonneg fun z => gaussianPDFReal_nonneg 0 1 z)]
                  simp only [stdNormalCDF, gaussianPDFReal, integral_const_mul]
                  simp
                rw [hc]
                exact cdf_le_one _ _
            have hcm : Continuous stdNormalCDF := by
              exact continuous_iff_continuousAt.mpr fun x => (hPhiA x).continuousAt
            constructor
            · intro v _
              apply AnalyticAt.add
              · apply analyticAt_const.mul
                apply AnalyticAt.mul _ (hgA _ _ v)
                exact (hPhiA _).comp (by fun_prop)
              · apply Finset.analyticAt_fun_sum
                intro q _
                apply analyticAt_const.mul
                apply AnalyticAt.mul _ (hgA _ _ v)
                fun_prop
            · apply Integrable.add
              · apply Integrable.const_mul
                apply Integrable.bdd_mul (c := 1) (integrable_gaussianPDFReal _ _)
                · exact (hcm.comp (by fun_prop)).aestronglyMeasurable
                · exact ae_of_all _ fun v => hbound _
              · apply integrable_finset_sum
                intro q _
                apply Integrable.const_mul
                have hb : M.σv2.toNNReal ≠ 0 := by
                  apply ne_of_gt; apply Real.toNNReal_pos.mpr
                  unfold Model.σv2
                  have := hM.σθ_pos; have := hM.σε_pos
                  positivity
                have hi := integrable_pow_mul_exp_of_mem_interior_integrableExpSet (X := id)
                  (μ := gaussianReal 0 M.σv2.toNNReal) (v := M.postMean q.1 / M.σv2)
                  (by simp [integrableExpSet_id_gaussianReal]) q.2
                rw [gaussianReal_of_var_ne_zero _ hb, integrable_withDensity_iff_integrable_smul'
                  (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
                refine hi.congr (ae_of_all _ fun v => ?_)
                simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul, id_eq]
                ring
          have hpdf : ∀ x : ℝ, stdNormalPDF x = gaussianPDFReal 0 1 x := by
            intro x
            simp [stdNormalPDF, gaussianPDFReal, one_div]
          have hpdfInt : Integrable stdNormalPDF := by
            simpa only [show stdNormalPDF = gaussianPDFReal 0 1 from funext hpdf] using
              integrable_gaussianPDFReal 0 1
          have hpdfPos : ∀ x : ℝ, 0 < stdNormalPDF x := by
            intro x
            rw [hpdf]
            exact gaussianPDFReal_pos 0 1 x one_ne_zero
          have hcdfIntegral : ∀ x : ℝ, stdNormalCDF x = ∫ z in Set.Iic x, stdNormalPDF z := by
            intro x
            simp only [stdNormalCDF, stdNormalPDF, integral_const_mul]
          have hcdfBounds : ∀ x : ℝ, 0 ≤ stdNormalCDF x ∧ stdNormalCDF x ≤ 1 := by
            intro x
            rw [hcdfIntegral]
            constructor
            · exact integral_nonneg (fun z => le_of_lt (hpdfPos z))
            · calc
                (∫ z in Set.Iic x, stdNormalPDF z) ≤ ∫ z, stdNormalPDF z :=
                  integral_mono_measure Measure.restrict_le_self
                    (ae_of_all _ (fun z => le_of_lt (hpdfPos z))) hpdfInt
                _ = 1 := by
                  simpa only [show stdNormalPDF = gaussianPDFReal 0 1 from funext hpdf] using
                    integral_gaussianPDFReal_eq_one 0 (v := 1) one_ne_zero
          have hcdfPos : ∀ x : ℝ, 0 < stdNormalCDF x := by
            intro x
            rw [hcdfIntegral, setIntegral_pos_iff_support_of_nonneg_ae
              (ae_of_all _ (fun z => le_of_lt (hpdfPos z))) hpdfInt.integrableOn]
            have hs : Function.support stdNormalPDF = Set.univ := by
              ext z
              simp only [Function.mem_support, Set.mem_univ, iff_true]
              exact ne_of_gt (hpdfPos z)
            simp [hs]
          have hcdfEq : ∀ x : ℝ, stdNormalCDF x = cdf (gaussianReal 0 1) x := by
            intro x
            rw [hcdfIntegral, cdf_eq_real, measureReal_def,
              gaussianReal_apply_eq_integral 0 (v := 1) one_ne_zero]
            rw [ENNReal.toReal_ofReal (integral_nonneg fun z => gaussianPDFReal_nonneg 0 1 z)]
            exact setIntegral_congr_fun measurableSet_Iic (fun z _ => hpdf z)
          have hcdfMeas : Measurable stdNormalCDF := by
            have h : stdNormalCDF = cdf (gaussianReal 0 1) := funext hcdfEq
            rw [h]
            exact (monotone_cdf (gaussianReal 0 1)).measurable
          have hcdfCont : Continuous stdNormalCDF := by
            have heq : stdNormalCDF = fun x => stdNormalCDF 0 + ∫ z in (0 : ℝ)..x, stdNormalPDF z := by
              funext x
              rw [hcdfIntegral x, hcdfIntegral 0,
                ← intervalIntegral.integral_Iic_sub_Iic hpdfInt.integrableOn hpdfInt.integrableOn]
              ring
            rw [heq]
            exact continuous_const.add (hpdfInt.continuous_primitive 0)
          have hgaussCDF : ∀ (μ σ x : ℝ), 0 < σ →
              cdf (gaussianReal μ (σ ^ 2).toNNReal) x = stdNormalCDF ((x - μ) / σ) := by
            intro μ σ x hσ
            have hmap : (gaussianReal 0 1).map (fun z => σ * z + μ) =
                gaussianReal μ (σ ^ 2).toNNReal := by
              rw [show (fun z : ℝ => σ * z + μ) = (fun z => z + μ) ∘ (fun z => σ * z) from rfl,
                ← Measure.map_map (by fun_prop) (by fun_prop),
                gaussianReal_map_const_mul, gaussianReal_map_add_const]
              congr 1
              · simp
              · ext
                simp [Real.toNNReal_of_nonneg (sq_nonneg σ)]
            rw [cdf_eq_real, ← hmap, map_measureReal_apply (by fun_prop) measurableSet_Iic,
              hcdfEq, cdf_eq_real]
            congr 1
            ext z
            simp only [Set.mem_preimage, Set.mem_Iic]
            rw [le_div_iff₀ hσ]
            constructor <;> intro h <;> nlinarith
          have hconvCDF : ∀ (μ ν : Measure ℝ), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
              ∀ x : ℝ, cdf (μ ∗ ν) x = ∫ y, cdf ν (x - y) ∂μ := by
            intro μ ν hμ hν x
            have := hμ
            have := hν
            have hi' : Integrable
                ({z : ℝ × ℝ | z.1 + z.2 ≤ x}.indicator (fun _ => (1 : ℝ))) (μ.prod ν) :=
              (integrable_const (1 : ℝ)).indicator
                (measurableSet_Iic.preimage (measurable_fst.add measurable_snd))
            have hi : Integrable (fun z : ℝ × ℝ =>
                (Set.Iic x).indicator (fun _ => (1 : ℝ)) (z.1 + z.2)) (μ.prod ν) := by
              apply hi'.congr
              exact ae_of_all _ fun z => by simp [Set.indicator_apply]
            rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic, Measure.conv]
            rw [integral_map (φ := fun z : ℝ × ℝ => z.1 + z.2) (by fun_prop)
              ((show Measurable ((Set.Iic x).indicator (1 : ℝ → ℝ)) from
                measurable_const.indicator measurableSet_Iic).aestronglyMeasurable)]
            change (∫ z : ℝ × ℝ, (Set.Iic x).indicator (fun _ => (1 : ℝ)) (z.1 + z.2) ∂μ.prod ν) = _
            rw [integral_prod _ hi]
            apply integral_congr_ae
            apply ae_of_all
            intro y
            change (∫ z : ℝ, (Set.Iic x).indicator (fun _ => (1 : ℝ)) (y + z) ∂ν) = cdf ν (x - y)
            rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic]
            apply integral_congr_ae
            apply ae_of_all
            intro z
            simp only [Set.indicator_apply, Set.mem_Iic]
            congr 1
            exact propext (by constructor <;> intro h <;> linarith)
          have hpricePos : ∀ (M : Model) (p : ℝ), M.IsMarketPrice p → 0 < p := by
            intro M p hp
            have h := hp 1 zero_le_one
            have hleft : 0 < (1 : ℝ) * stdNormalCDF ((M.θ - 1) / M.σ) := by
              simpa using hcdfPos ((M.θ - 1) / M.σ)
            have hprod : 0 < p * stdNormalCDF ((M.θ - p) / M.σ) := lt_of_lt_of_le hleft h
            exact (mul_pos_iff.mp hprod).resolve_right (by intro hneg; linarith [hcdfBounds ((M.θ - p) / M.σ)]) |>.1
          have hzeroFeasible : ∀ (M : Model) (p : ℝ), 0 ≤ p → Feasible3 M p (fun _ => 0) p := by
            intro M p hp
            refine ⟨⟨measurable_const, fun _ => ⟨le_rfl, hp⟩⟩, ?_⟩
            constructor
            · intro x hx
              simpa [Model.condReward] using sub_nonneg.mpr hx
            · intro x hx
              simpa [Model.condReward] using sub_nonpos.mpr hx
          have hzeroRefund : ∀ (p : ℝ) (l : ℕ), IsFullRefundPolicy p l (fun _ => 0) := by
            intro p l
            refine ⟨fun _ => ⊤, fun _ => ⊥, ?_⟩
            apply ae_of_all
            intro v
            simp
          have hrewardInt : ∀ (M : Model) (p : ℝ) (rhat : ℝ → ℝ),
              IsAdmissibleReward p rhat → ∀ x, Integrable rhat (M.posterior x) := by
            intro M p rhat hr x
            have : IsProbabilityMeasure (M.posterior x) := by
              unfold Model.posterior
              infer_instance
            apply (integrable_const p).mono' hr.1.aestronglyMeasurable
            exact ae_of_all _ fun v => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hr.2 v).1]
              exact (hr.2 v).2
          have hrewardBounds : ∀ (M : Model) (p : ℝ) (rhat : ℝ → ℝ),
              IsAdmissibleReward p rhat → ∀ x, 0 ≤ M.condReward rhat x ∧ M.condReward rhat x ≤ p := by
            intro M p rhat hr x
            have : IsProbabilityMeasure (M.posterior x) := by
              unfold Model.posterior
              infer_instance
            constructor
            · exact integral_nonneg fun v => (hr.2 v).1
            · calc
                M.condReward rhat x ≤ ∫ _ : ℝ, p ∂M.posterior x :=
                  integral_mono_ae (hrewardInt M p rhat hr x) (integrable_const p)
                    (ae_of_all _ fun v => (hr.2 v).2)
                _ = p := by simp
          have hcutoffBounds : ∀ (M : Model) (p : ℝ) (rhat : ℝ → ℝ) (c : ℝ),
              Feasible3 M p rhat c → 0 ≤ c ∧ c ≤ p ∧ c + M.condReward rhat c = p := by
            intro M p rhat c hf
            have hleft := hf.2.1 c le_rfl
            have hright := hf.2.2 c le_rfl
            have hb := hrewardBounds M p rhat hf.1 c
            constructor
            · linarith
            constructor <;> linarith
          have hvariancePos : ∀ (M : Model), M.Valid → 0 < M.σv2 := by
            intro M hM
            have ht := hM.σθ_pos
            have he := hM.σε_pos
            unfold Model.σv2
            positivity
          have hposteriorAC : ∀ (M : Model), M.Valid → ∀ x, M.posterior x ≪ volume := by
            intro M hM x
            apply gaussianReal_absolutelyContinuous
            exact ne_of_gt (Real.toNNReal_pos.mpr (hvariancePos M hM))
          have hpriorAC : ∀ (M : Model), M.Valid → M.prior ≪ volume := by
            intro M hM
            apply gaussianReal_absolutelyContinuous
            exact ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos hM.σθ_pos))
          have hprofitInt : ∀ (M : Model) (p : ℝ) (rhat : ℝ → ℝ) (c : ℝ),
              IsAdmissibleReward p rhat →
              Integrable (fun v => (p - rhat v) * M.salesVolume c v) M.prior := by
            intro M p rhat c hr
            have : IsProbabilityMeasure M.prior := by
              unfold Model.prior
              infer_instance
            refine (integrable_const p).mono' ?_ ?_
            · apply Measurable.aestronglyMeasurable
              apply Measurable.mul (measurable_const.sub hr.1)
              exact hcdfMeas.comp ((measurable_id.sub_const c).div_const M.σε)
            · exact ae_of_all _ fun v => by
                change |(p - rhat v) * stdNormalCDF ((v - c) / M.σε)| ≤ p
                rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (hr.2 v).2)
                  (hcdfBounds ((v - c) / M.σε)).1)]
                calc (p - rhat v) * M.salesVolume c v ≤ (p - rhat v) * 1 :=
                    mul_le_mul_of_nonneg_left (hcdfBounds ((v - c) / M.σε)).2 (sub_nonneg.mpr (hr.2 v).2)
                  _ ≤ p := by linarith [(hr.2 v).1]
          have hprofitBounds : ∀ (M : Model) (p : ℝ) (rhat : ℝ → ℝ) (c : ℝ),
              IsAdmissibleReward p rhat → 0 ≤ M.expectedProfit p rhat c ∧ M.expectedProfit p rhat c ≤ p := by
            intro M p rhat c hr
            have : IsProbabilityMeasure M.prior := by
              unfold Model.prior
              infer_instance
            constructor
            · apply integral_nonneg
              intro v
              exact mul_nonneg (sub_nonneg.mpr (hr.2 v).2) (hcdfBounds ((v - c) / M.σε)).1
            · calc M.expectedProfit p rhat c ≤ ∫ _ : ℝ, p ∂M.prior := by
                    apply integral_mono_ae (hprofitInt M p rhat c hr) (integrable_const p)
                    exact ae_of_all _ fun v => by
                      calc (p - rhat v) * M.salesVolume c v ≤ (p - rhat v) * 1 :=
                          mul_le_mul_of_nonneg_left (hcdfBounds ((v - c) / M.σε)).2
                            (sub_nonneg.mpr (hr.2 v).2)
                        _ ≤ p := by linarith [(hr.2 v).1]
                  _ = p := by simp
          have hsigmaPos : ∀ (M : Model), M.Valid → 0 < M.σ := by
            intro M hM
            have he := hM.σε_pos
            have ht := hM.σθ_pos
            unfold Model.σ
            positivity
          have hsigmaSq : ∀ (M : Model), M.σ ^ 2 = M.σε ^ 2 + M.σθ ^ 2 := by
            intro M
            exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
          have hsalesMean : ∀ (M : Model), M.Valid → ∀ c : ℝ,
              (∫ v, M.salesVolume c v ∂M.prior) = stdNormalCDF ((M.θ - c) / M.σ) := by
            intro M hM c
            have hv : (M.σθ ^ 2).toNNReal + (M.σε ^ 2).toNNReal = (M.σ ^ 2).toNNReal := by
              ext
              simp only [NNReal.coe_add, Real.toNNReal_of_nonneg (sq_nonneg _), NNReal.coe_mk]
              linarith [hsigmaSq M]
            calc
              (∫ v, M.salesVolume c v ∂M.prior) =
                  ∫ v, cdf (gaussianReal 0 (M.σε ^ 2).toNNReal) (v - c) ∂M.prior := by
                apply integral_congr_ae
                exact ae_of_all _ fun v => by
                  change M.salesVolume c v = cdf (gaussianReal 0 (M.σε ^ 2).toNNReal) (v - c)
                  rw [hgaussCDF 0 M.σε (v - c) hM.σε_pos, sub_zero]
                  rfl
              _ = ∫ y, cdf (gaussianReal 0 (M.σε ^ 2).toNNReal) (-c - y)
                  ∂gaussianReal (-M.θ) (M.σθ ^ 2).toNNReal := by
                rw [← gaussianReal_map_neg]
                rw [integral_map (φ := fun v : ℝ => -v)
                  (f := fun y : ℝ => cdf (gaussianReal 0 (M.σε ^ 2).toNNReal) (-c - y)) (by fun_prop)
                  (((monotone_cdf _).measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)]
                apply integral_congr_ae
                exact ae_of_all _ fun v => by congr 1; ring
              _ = cdf ((gaussianReal (-M.θ) (M.σθ ^ 2).toNNReal) ∗
                  (gaussianReal 0 (M.σε ^ 2).toNNReal)) (-c) := by
                symm
                exact hconvCDF _ _ inferInstance inferInstance (-c)
              _ = cdf (gaussianReal (-M.θ) (M.σ ^ 2).toNNReal) (-c) := by
                rw [gaussianReal_conv_gaussianReal, add_zero, hv]
              _ = stdNormalCDF ((M.θ - c) / M.σ) := by
                rw [hgaussCDF (-M.θ) M.σ (-c) (hsigmaPos M hM)]
                congr 1
                ring
          have hbaseline : ∀ (M : Model), M.Valid → ∀ p c : ℝ,
              M.expectedProfit p (fun _ => 0) c = p * stdNormalCDF ((M.θ - c) / M.σ) := by
            intro M hM p c
            simp only [Model.expectedProfit, sub_zero, integral_const_mul, hsalesMean M hM c]
          have hfamily : ∀ (θ σ s : ℝ), 0 < σ → s ∈ Set.Ioo 0 σ →
              (famModel θ σ s).Valid ∧ (famModel θ σ s).σ = σ := by
            intro θ σ s hσ hs
            have hd : 0 < σ ^ 2 - s ^ 2 := by nlinarith [hs.1, hs.2]
            constructor
            · exact ⟨Real.sqrt_pos.mpr hd, hs.1⟩
            · change Real.sqrt (s ^ 2 + (Real.sqrt (σ ^ 2 - s ^ 2)) ^ 2) = σ
              rw [Real.sq_sqrt hd.le]
              convert Real.sqrt_sq hσ.le using 1 <;> congr 1 <;> ring
          have hvalueBounds : ∀ (M : Model) (p : ℝ) (l : ℕ), 0 ≤ p →
              M.expectedProfit p (fun _ => 0) p ≤ optValueRefund M p l ∧ optValueRefund M p l ≤ p := by
            intro M p l hp
            have hne : {π : ℝ | ∃ rhat c, Feasible3 M p rhat c ∧ IsFullRefundPolicy p l rhat ∧
                M.expectedProfit p rhat c = π}.Nonempty :=
              ⟨M.expectedProfit p (fun _ => 0) p, fun _ => 0, p,
                hzeroFeasible M p hp, hzeroRefund p l, rfl⟩
            have hb : BddAbove {π : ℝ | ∃ rhat c, Feasible3 M p rhat c ∧ IsFullRefundPolicy p l rhat ∧
                M.expectedProfit p rhat c = π} := by
              refine ⟨p, ?_⟩
              rintro π ⟨rhat, c, hf, hr, rfl⟩
              exact (hprofitBounds M p rhat c hf.1).2
            constructor
            · exact le_csSup hb ⟨fun _ => 0, p, hzeroFeasible M p hp, hzeroRefund p l, rfl⟩
            · apply csSup_le hne
              rintro π ⟨rhat, c, hf, hr, rfl⟩
              exact (hprofitBounds M p rhat c hf.1).2
          have hoptimalRefundValue : ∀ (M : Model) (p : ℝ) (l : ℕ) (rhat : ℝ → ℝ) (c : ℝ),
              IsOptimalRefund M p l rhat c → optValueRefund M p l = M.expectedProfit p rhat c := by
            intro M p l rhat c ho
            apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
            · exact ⟨M.expectedProfit p rhat c, rhat, c, ho.1, ho.2.1, rfl⟩
            · rintro π ⟨rhat', c', hf, hr, rfl⟩
              exact ho.2.2 rhat' c' hf hr
            · intro w hw
              exact ⟨M.expectedProfit p rhat c, ⟨rhat, c, ho.1, ho.2.1, rfl⟩, hw⟩
          let intervalReward (a b : EReal) (v : ℝ) : ℝ := if a ≤ (v : EReal) ∧ (v : EReal) ≤ b then 1 else 0
          have hintervalMeas : ∀ a b : EReal, Measurable (intervalReward a b) := by
            intro a b
            exact measurable_const.ite
              ((measurableSet_le measurable_const measurable_coe_real_ereal).inter
                (measurableSet_le measurable_coe_real_ereal measurable_const)) measurable_const
          have hendpoint : ∀ a : EReal, ∀ᵐ v : ℝ ∂volume, (v : EReal) ≠ a := by
            intro a
            induction a using EReal.rec with
            | bot => exact ae_of_all _ EReal.coe_ne_bot
            | top => exact ae_of_all _ EReal.coe_ne_top
            | coe a => simpa only [EReal.coe_ne_coe_iff] using (volume.ae_ne a)
          have hintervalLimit : ∀ (a b : ℕ → EReal) (a₀ b₀ : EReal),
              Tendsto a atTop (𝓝 a₀) → Tendsto b atTop (𝓝 b₀) →
              ∀ v : ℝ, (v : EReal) ≠ a₀ → (v : EReal) ≠ b₀ →
              Tendsto (fun n => intervalReward (a n) (b n) v) atTop (𝓝 (intervalReward a₀ b₀ v)) := by
            intro a b a₀ b₀ ha hb v hva hvb
            have hea : ∀ᶠ n in atTop, (a n ≤ (v : EReal) ↔ a₀ ≤ (v : EReal)) := by
              by_cases h : a₀ ≤ (v : EReal)
              · have hl : a₀ < (v : EReal) := by order
                filter_upwards [ha.eventually (Iio_mem_nhds hl)] with n hn
                exact iff_of_true (le_of_lt hn) h
              · have hl : (v : EReal) < a₀ := lt_of_not_ge h
                filter_upwards [ha.eventually (Ioi_mem_nhds hl)] with n hn
                exact iff_of_false (not_le_of_gt hn) h
            have heb : ∀ᶠ n in atTop, ((v : EReal) ≤ b n ↔ (v : EReal) ≤ b₀) := by
              by_cases h : (v : EReal) ≤ b₀
              · have hl : (v : EReal) < b₀ := by order
                filter_upwards [hb.eventually (Ioi_mem_nhds hl)] with n hn
                exact iff_of_true (le_of_lt hn) h
              · have hl : b₀ < (v : EReal) := lt_of_not_ge h
                filter_upwards [hb.eventually (Iio_mem_nhds hl)] with n hn
                exact iff_of_false (not_le_of_gt hn) h
            have heq : (fun n => intervalReward (a n) (b n) v) =ᶠ[atTop]
                (fun _ => intervalReward a₀ b₀ v) := by
              filter_upwards [hea, heb] with n hna hnb
              simp only [intervalReward, hna, hnb]
            exact tendsto_const_nhds.congr' heq.symm
          let policy (p : ℝ) (l : ℕ) (wL wH : Fin l → EReal) (v : ℝ) : ℝ :=
            p * ∑ j, intervalReward (wL j) (wH j) v
          have hpolicyMeas : ∀ p l wL wH, Measurable (policy p l wL wH) := by
            intro p l wL wH
            exact measurable_const.mul (Finset.measurable_sum _ (fun j _ => hintervalMeas (wL j) (wH j)))
          have hpolicyBound : ∀ p l wL wH v, ‖policy p l wL wH v‖ ≤ |p| * l := by
            intro p l wL wH v
            dsimp [policy]
            rw [abs_mul]
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg p)
            calc
              ‖∑ j : Fin l, intervalReward (wL j) (wH j) v‖ ≤
                  ∑ j : Fin l, ‖intervalReward (wL j) (wH j) v‖ := norm_sum_le _ _
              _ ≤ ∑ _j : Fin l, (1 : ℝ) := by
                apply Finset.sum_le_sum
                intro j hj
                dsimp [intervalReward]
                split_ifs <;> norm_num
              _ = l := by simp
          have hpolicyPointwiseLimit : ∀ (p : ℝ) (l : ℕ) (wL wH : ℕ → Fin l → EReal)
              (wL₀ wH₀ : Fin l → EReal),
              (∀ j, Tendsto (fun n => wL n j) atTop (𝓝 (wL₀ j))) →
              (∀ j, Tendsto (fun n => wH n j) atTop (𝓝 (wH₀ j))) →
              ∀ᵐ v : ℝ ∂volume,
                Tendsto (fun n => policy p l (wL n) (wH n) v) atTop (𝓝 (policy p l wL₀ wH₀ v)) := by
            intro p l wL wH wL₀ wH₀ hL hH
            have hne : ∀ᵐ v : ℝ ∂volume, ∀ j, (v : EReal) ≠ wL₀ j ∧ (v : EReal) ≠ wH₀ j := by
              rw [ae_all_iff]
              intro j
              exact (hendpoint (wL₀ j)).and (hendpoint (wH₀ j))
            filter_upwards [hne] with v hv
            apply Tendsto.const_mul
            apply tendsto_finset_sum
            intro j hj
            exact hintervalLimit (fun n => wL n j) (fun n => wH n j) (wL₀ j) (wH₀ j)
              (hL j) (hH j) v (hv j).1 (hv j).2
          have hpolicyIntegralLimit : ∀ (μ : Measure ℝ), IsFiniteMeasure μ → μ ≪ volume →
              ∀ (p : ℝ) (l : ℕ) (wL wH : ℕ → Fin l → EReal) (wL₀ wH₀ : Fin l → EReal),
              (∀ j, Tendsto (fun n => wL n j) atTop (𝓝 (wL₀ j))) →
              (∀ j, Tendsto (fun n => wH n j) atTop (𝓝 (wH₀ j))) →
              Tendsto (fun n => ∫ v, policy p l (wL n) (wH n) v ∂μ) atTop
                (𝓝 (∫ v, policy p l wL₀ wH₀ v ∂μ)) := by
            intro μ hμ hAC p l wL wH wL₀ wH₀ hL hH
            have := hμ
            apply tendsto_integral_of_dominated_convergence (fun _ => |p| * l)
            · intro n
              exact (hpolicyMeas p l (wL n) (wH n)).aestronglyMeasurable
            · exact integrable_const _
            · exact fun n => ae_of_all _ (hpolicyBound p l (wL n) (wH n))
            · exact hAC.ae_le (hpolicyPointwiseLimit p l wL wH wL₀ wH₀ hL hH)
          have hpolicyProfitLimit : ∀ (M : Model), M.Valid → ∀ (p : ℝ) (l : ℕ)
              (wL wH : ℕ → Fin l → EReal) (wL₀ wH₀ : Fin l → EReal) (c : ℕ → ℝ) (c₀ : ℝ),
              (∀ j, Tendsto (fun n => wL n j) atTop (𝓝 (wL₀ j))) →
              (∀ j, Tendsto (fun n => wH n j) atTop (𝓝 (wH₀ j))) → Tendsto c atTop (𝓝 c₀) →
              Tendsto (fun n => M.expectedProfit p (policy p l (wL n) (wH n)) (c n)) atTop
                (𝓝 (M.expectedProfit p (policy p l wL₀ wH₀) c₀)) := by
            intro M hM p l wL wH wL₀ wH₀ c c₀ hL hH hc
            have : IsProbabilityMeasure M.prior := by unfold Model.prior; infer_instance
            apply tendsto_integral_of_dominated_convergence (fun _ => |p| + |p| * l)
            · intro n
              apply Measurable.aestronglyMeasurable
              exact (measurable_const.sub (hpolicyMeas p l (wL n) (wH n))).mul
                (hcdfMeas.comp ((measurable_id.sub_const (c n)).div_const M.σε))
            · exact integrable_const _
            · intro n
              exact ae_of_all _ fun v => by
                rw [norm_mul]
                have hvol : ‖M.salesVolume (c n) v‖ ≤ 1 := by
                  change |stdNormalCDF ((v - c n) / M.σε)| ≤ 1
                  rw [abs_of_nonneg (hcdfBounds _).1]
                  exact (hcdfBounds _).2
                calc
                  ‖p - policy p l (wL n) (wH n) v‖ * ‖M.salesVolume (c n) v‖ ≤
                      ‖p - policy p l (wL n) (wH n) v‖ * 1 :=
                    mul_le_mul_of_nonneg_left hvol (norm_nonneg _)
                  _ ≤ |p| + |p| * l := by
                    simpa only [mul_one, Real.norm_eq_abs] using
                      (norm_sub_le p (policy p l (wL n) (wH n) v)).trans
                        (add_le_add (le_refl ‖p‖) (hpolicyBound p l (wL n) (wH n) v))
            · filter_upwards [(hpriorAC M hM).ae_le
                (hpolicyPointwiseLimit p l wL wH wL₀ wH₀ hL hH)] with v hv
              exact (tendsto_const_nhds.sub hv).mul
                ((hcdfCont.tendsto _).comp ((tendsto_const_nhds.sub hc).div_const M.σε))
          have hintervalContAt : ∀ (a b : EReal) (v : ℝ), (v : EReal) ≠ a → (v : EReal) ≠ b →
              ContinuousAt (intervalReward a b) v := by
            intro a b v hva hvb
            have hv : Tendsto (fun t : ℝ => (t : EReal)) (𝓝 v) (𝓝 (v : EReal)) :=
              continuous_coe_real_ereal.tendsto v
            have hea : ∀ᶠ t : ℝ in 𝓝 v, (a ≤ (t : EReal) ↔ a ≤ (v : EReal)) := by
              by_cases h : a ≤ (v : EReal)
              · have hl : a < (v : EReal) := by order
                filter_upwards [tendsto_const_nhds.eventually_lt hv hl] with t ht
                exact iff_of_true ht.le h
              · filter_upwards [hv.eventually_lt tendsto_const_nhds (lt_of_not_ge h)] with t ht
                exact iff_of_false (not_le_of_gt ht) h
            have heb : ∀ᶠ t : ℝ in 𝓝 v, ((t : EReal) ≤ b ↔ (v : EReal) ≤ b) := by
              by_cases h : (v : EReal) ≤ b
              · have hl : (v : EReal) < b := by order
                filter_upwards [hv.eventually_lt tendsto_const_nhds hl] with t ht
                exact iff_of_true ht.le h
              · filter_upwards [tendsto_const_nhds.eventually_lt hv (lt_of_not_ge h)] with t ht
                exact iff_of_false (not_le_of_gt ht) h
            apply (continuousAt_const : ContinuousAt (fun _ : ℝ => intervalReward a b v) v).congr_of_eventuallyEq
            filter_upwards [hea, heb] with t hta htb
            simp only [intervalReward, hta, htb]
          have hpolicyContAt : ∀ (p : ℝ) (l : ℕ) (wL wH : Fin l → EReal) (v : ℝ),
              (∀ j, (v : EReal) ≠ wL j ∧ (v : EReal) ≠ wH j) → ContinuousAt (policy p l wL wH) v := by
            intro p l wL wH v hv
            change Tendsto (fun t => p * ∑ j, intervalReward (wL j) (wH j) t) (𝓝 v)
              (𝓝 (p * ∑ j, intervalReward (wL j) (wH j) v))
            apply Tendsto.const_mul
            apply tendsto_finset_sum
            intro j hj
            exact hintervalContAt (wL j) (wH j) v (hv j).1 (hv j).2
          have hpolicyCondCont : ∀ (M : Model), M.Valid → ∀ p l wL wH,
              Continuous (M.condReward (policy p l wL wH)) := by
            intro M hM p l wL wH
            rw [continuous_iff_continuousAt]
            intro x₀
            have : IsProbabilityMeasure (M.posterior x₀) := by unfold Model.posterior; infer_instance
            have hpost : ∀ x, M.posterior x = (M.posterior x₀).map
                (fun v => v + (M.postMean x - M.postMean x₀)) := by
              intro x
              unfold Model.posterior
              rw [gaussianReal_map_add_const]
              congr 1
              ring
            have heq : M.condReward (policy p l wL wH) =
                fun x => ∫ v, policy p l wL wH (v + (M.postMean x - M.postMean x₀)) ∂M.posterior x₀ := by
              funext x
              rw [Model.condReward, hpost, integral_map (by fun_prop) (hpolicyMeas p l wL wH).aestronglyMeasurable]
            rw [heq]
            apply continuousAt_of_dominated (bound := fun _ => |p| * l)
            · exact Eventually.of_forall fun x =>
                ((hpolicyMeas p l wL wH).comp (measurable_id.add_const _)).aestronglyMeasurable
            · exact Eventually.of_forall fun x => ae_of_all _ fun v => hpolicyBound p l wL wH _
            · exact integrable_const _
            · have hne : ∀ᵐ v : ℝ ∂M.posterior x₀, ∀ j, (v : EReal) ≠ wL j ∧ (v : EReal) ≠ wH j := by
                apply (hposteriorAC M hM x₀).ae_le
                exact ae_all_iff.mpr (fun j => (hendpoint (wL j)).and (hendpoint (wH j)))
              filter_upwards [hne] with v hv
              have hm : Continuous (fun x => v + (M.postMean x - M.postMean x₀)) := by
                unfold Model.postMean
                fun_prop
              have hpc : ContinuousAt (policy p l wL wH) (v + (M.postMean x₀ - M.postMean x₀)) := by
                simpa only [sub_self, add_zero] using hpolicyContAt p l wL wH v hv
              exact ContinuousAt.comp (f := fun x => v + (M.postMean x - M.postMean x₀)) hpc hm.continuousAt
          have hcondCongr : ∀ (M : Model), M.Valid → ∀ (f g : ℝ → ℝ), f =ᵐ[volume] g →
              M.condReward f = M.condReward g := by
            intro M hM f g hfg
            funext x
            exact integral_congr_ae ((hposteriorAC M hM x).ae_eq hfg)
          have hprofitCongr : ∀ (M : Model), M.Valid → ∀ (p : ℝ) (f g : ℝ → ℝ) (c : ℝ),
              f =ᵐ[volume] g → M.expectedProfit p f c = M.expectedProfit p g c := by
            intro M hM p f g c hfg
            apply integral_congr_ae
            filter_upwards [(hpriorAC M hM).ae_eq hfg] with v hv
            rw [hv]
          have hpolicyRepresent : ∀ p l wL wH f, f =ᵐ[volume] policy p l wL wH →
              IsFullRefundPolicy p l f := by
            intro p l wL wH f hf
            refine ⟨wL, wH, ?_⟩
            filter_upwards [hf] with v hv
            simpa only [policy, intervalReward, Set.indicator_apply, Set.mem_setOf_eq] using hv
          have hpolicyOfRepresent : ∀ p l f, IsFullRefundPolicy p l f →
              ∃ wL wH : Fin l → EReal, f =ᵐ[volume] policy p l wL wH := by
            intro p l f hf
            rcases hf with ⟨wL, wH, hf⟩
            refine ⟨wL, wH, ?_⟩
            filter_upwards [hf] with v hv
            simpa only [policy, intervalReward, Set.indicator_apply, Set.mem_setOf_eq] using hv
          have hfixedExist : ∀ (M : Model), M.Valid → ∀ p : ℝ, 0 ≤ p →
              ∀ l : ℕ, ∃ rhat c, IsOptimalRefund M p l rhat c := by
            intro M hM p hp l
            let S : Set ℝ := {π | ∃ rhat c, Feasible3 M p rhat c ∧ IsFullRefundPolicy p l rhat ∧
              M.expectedProfit p rhat c = π}
            have hne : S.Nonempty := ⟨M.expectedProfit p (fun _ => 0) p, fun _ => 0, p,
              hzeroFeasible M p hp, hzeroRefund p l, rfl⟩
            have hb : BddAbove S := by
              refine ⟨p, ?_⟩
              rintro π ⟨rhat, c, hf, hr, rfl⟩
              exact (hprofitBounds M p rhat c hf.1).2
            obtain ⟨π, hmono, hπ, hπmem⟩ := exists_seq_tendsto_sSup hne hb
            choose r c hf hr hprof using hπmem
            choose wL wH hw using fun n => hpolicyOfRepresent p l (r n) (hr n)
            have hparamCompact : IsCompact
                ((Set.univ : Set ((Fin l → EReal) × (Fin l → EReal))).prod (Set.Icc 0 p)) :=
              isCompact_univ.prod isCompact_Icc
            obtain ⟨q, hq, φ, hφ, hqLim⟩ := hparamCompact.tendsto_subseq
              (x := fun n => ((wL n, wH n), c n)) (fun n => ⟨Set.mem_univ _,
                (hcutoffBounds M p (r n) (c n) (hf n)).1,
                (hcutoffBounds M p (r n) (c n) (hf n)).2.1⟩)
            rcases q with ⟨⟨wL₀, wH₀⟩, c₀⟩
            simp only [nhds_prod_eq] at hqLim
            have hL : ∀ j, Tendsto (fun n => wL (φ n) j) atTop (𝓝 (wL₀ j)) :=
              tendsto_pi_nhds.mp hqLim.fst.fst
            have hH : ∀ j, Tendsto (fun n => wH (φ n) j) atTop (𝓝 (wH₀ j)) :=
              tendsto_pi_nhds.mp hqLim.fst.snd
            have hc : Tendsto (fun n => c (φ n)) atTop (𝓝 c₀) := hqLim.snd
            let F₀ : ℝ → ℝ := policy p l wL₀ wH₀
            have hF : ∀ᵐ v : ℝ ∂volume,
                Tendsto (fun n => policy p l (wL (φ n)) (wH (φ n)) v) atTop (𝓝 (F₀ v)) :=
              hpolicyPointwiseLimit p l (fun n => wL (φ n)) (fun n => wH (φ n)) wL₀ wH₀ hL hH
            have hnb : ∀ᵐ v : ℝ ∂volume, ∀ n,
                0 ≤ policy p l (wL (φ n)) (wH (φ n)) v ∧
                policy p l (wL (φ n)) (wH (φ n)) v ≤ p := by
              rw [ae_all_iff]
              intro n
              filter_upwards [hw (φ n)] with v hv
              rw [← hv]
              exact (hf (φ n)).1.2 v
            have hFBounds : ∀ᵐ v : ℝ ∂volume, 0 ≤ F₀ v ∧ F₀ v ≤ p := by
              filter_upwards [hF, hnb] with v hv hvb
              exact ⟨ge_of_tendsto' hv (fun n => (hvb n).1), le_of_tendsto' hv (fun n => (hvb n).2)⟩
            let r₀ : ℝ → ℝ := fun v => max 0 (min p (F₀ v))
            have hr₀ : IsAdmissibleReward p r₀ := by
              constructor
              · exact measurable_const.max (measurable_const.min (hpolicyMeas p l wL₀ wH₀))
              · intro v
                exact ⟨le_max_left _ _, max_le hp (min_le_left _ _)⟩
            have heq₀ : r₀ =ᵐ[volume] F₀ := by
              filter_upwards [hFBounds] with v hv
              simp only [r₀, min_eq_right hv.2, max_eq_right hv.1]
            have hcond₀ : M.condReward r₀ = M.condReward F₀ := hcondCongr M hM r₀ F₀ heq₀
            have hcondLim : ∀ x : ℝ, Tendsto (fun n => M.condReward (r (φ n)) x) atTop
                (𝓝 (M.condReward r₀ x)) := by
              intro x
              have : IsProbabilityMeasure (M.posterior x) := by unfold Model.posterior; infer_instance
              have ht := hpolicyIntegralLimit (M.posterior x) inferInstance (hposteriorAC M hM x)
                p l (fun n => wL (φ n)) (fun n => wH (φ n)) wL₀ wH₀ hL hH
              have heqn : (fun n => M.condReward (r (φ n)) x) =
                  (fun n => ∫ v, policy p l (wL (φ n)) (wH (φ n)) v ∂M.posterior x) := by
                funext n
                exact congrFun (hcondCongr M hM _ _ (hw (φ n))) x
              rw [heqn, hcond₀]
              exact ht
            have hpayCont : Continuous (fun x => M.condReward r₀ x + x - p) := by
              rw [hcond₀]
              exact ((hpolicyCondCont M hM p l wL₀ wH₀).add continuous_id).sub continuous_const
            have hpayRight : ∀ x : ℝ, c₀ < x → 0 ≤ M.condReward r₀ x + x - p := by
              intro x hx
              apply ge_of_tendsto ((hcondLim x).add_const x |>.sub_const p)
              filter_upwards [hc.eventually_lt_const hx] with n hn
              exact (hf (φ n)).2.1 x hn.le
            have hpayLeft : ∀ x : ℝ, x < c₀ → M.condReward r₀ x + x - p ≤ 0 := by
              intro x hx
              apply le_of_tendsto ((hcondLim x).add_const x |>.sub_const p)
              filter_upwards [hc.eventually_const_lt hx] with n hn
              exact (hf (φ n)).2.2 x hn.le
            have hpayAtRight : 0 ≤ M.condReward r₀ c₀ + c₀ - p := by
              apply ge_of_tendsto (x := 𝓝[>] c₀)
                (hpayCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
              filter_upwards [self_mem_nhdsWithin] with x hx
              exact hpayRight x hx
            have hpayAtLeft : M.condReward r₀ c₀ + c₀ - p ≤ 0 := by
              apply le_of_tendsto (x := 𝓝[<] c₀)
                (hpayCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
              filter_upwards [self_mem_nhdsWithin] with x hx
              exact hpayLeft x hx
            have hfeas₀ : Feasible3 M p r₀ c₀ := by
              refine ⟨hr₀, ?_, ?_⟩
              · intro x hx
                rcases eq_or_lt_of_le hx with he | hlt
                · simpa only [← he] using hpayAtRight
                · exact hpayRight x hlt
              · intro x hx
                rcases eq_or_lt_of_le hx with he | hlt
                · simpa only [he] using hpayAtLeft
                · exact hpayLeft x hlt
            have hrepr₀ : IsFullRefundPolicy p l r₀ := hpolicyRepresent p l wL₀ wH₀ r₀ heq₀
            have hprofitLim : Tendsto (fun n => M.expectedProfit p (r (φ n)) (c (φ n))) atTop
                (𝓝 (M.expectedProfit p r₀ c₀)) := by
              have ht := hpolicyProfitLimit M hM p l (fun n => wL (φ n)) (fun n => wH (φ n))
                wL₀ wH₀ (fun n => c (φ n)) c₀ hL hH hc
              have heqn : (fun n => M.expectedProfit p (r (φ n)) (c (φ n))) =
                  (fun n => M.expectedProfit p (policy p l (wL (φ n)) (wH (φ n))) (c (φ n))) := by
                funext n
                exact hprofitCongr M hM _ _ _ _ (hw (φ n))
              rw [heqn, hprofitCongr M hM p r₀ F₀ c₀ heq₀]
              exact ht
            have hprofitVal : M.expectedProfit p r₀ c₀ = sSup S := by
              apply tendsto_nhds_unique hprofitLim
              simpa only [Function.comp_def, hprof] using hπ.comp hφ.tendsto_atTop
            refine ⟨r₀, c₀, hfeas₀, hrepr₀, ?_⟩
            intro r' c' hf' hr'
            rw [hprofitVal]
            exact le_csSup hb ⟨r', c', hf', hr', rfl⟩
          have hgaussMap : ∀ μ σ : ℝ,
              (gaussianReal 0 1).map (fun z => σ * z + μ) = gaussianReal μ (σ ^ 2).toNNReal := by
            intro μ σ
            rw [show (fun z : ℝ => σ * z + μ) = (fun z => z + μ) ∘ (fun z => σ * z) from rfl,
              ← Measure.map_map (by fun_prop) (by fun_prop),
              gaussianReal_map_const_mul, gaussianReal_map_add_const]
            congr 1
            · simp
            · ext
              simp [Real.toNNReal_of_nonneg (sq_nonneg σ)]
          have hgaussIntegral : ∀ (μ σ : ℝ) (f : ℝ → ℝ), Measurable f →
              (∫ v, f v ∂gaussianReal μ (σ ^ 2).toNNReal) =
                ∫ z, f (σ * z + μ) ∂gaussianReal 0 1 := by
            intro μ σ f hf
            rw [← hgaussMap, integral_map (by fun_prop) hf.aestronglyMeasurable]
          have hleEventually : ∀ (a b : ℕ → EReal) (a₀ b₀ : EReal),
              Tendsto a atTop (𝓝 a₀) → Tendsto b atTop (𝓝 b₀) → a₀ ≠ b₀ →
              ∀ᶠ n in atTop, (a n ≤ b n ↔ a₀ ≤ b₀) := by
            intro a b a₀ b₀ ha hb hab
            by_cases h : a₀ ≤ b₀
            · have hl : a₀ < b₀ := by order
              filter_upwards [ha.eventually_lt hb hl] with n hn
              exact iff_of_true hn.le h
            · filter_upwards [hb.eventually_lt ha (lt_of_not_ge h)] with n hn
              exact iff_of_false (not_le_of_gt hn) h
          have hintervalMovingLimit : ∀ (a b : ℕ → EReal) (a₀ b₀ : EReal) (v : ℕ → ℝ) (v₀ : ℝ),
              Tendsto a atTop (𝓝 a₀) → Tendsto b atTop (𝓝 b₀) → Tendsto v atTop (𝓝 v₀) →
              (v₀ : EReal) ≠ a₀ → (v₀ : EReal) ≠ b₀ →
              Tendsto (fun n => intervalReward (a n) (b n) (v n)) atTop (𝓝 (intervalReward a₀ b₀ v₀)) := by
            intro a b a₀ b₀ v v₀ ha hb hv hva hvb
            have hev := continuous_coe_real_ereal.tendsto v₀ |>.comp hv
            have heq : (fun n => intervalReward (a n) (b n) (v n)) =ᶠ[atTop]
                (fun _ => intervalReward a₀ b₀ v₀) := by
              filter_upwards [hleEventually a (fun n => (v n : EReal)) a₀ v₀ ha hev hva.symm,
                hleEventually (fun n => (v n : EReal)) b v₀ b₀ hev hb hvb] with n hna hnb
              simp only [intervalReward, hna, hnb]
            exact tendsto_const_nhds.congr' heq.symm
          have hpolicyMovingLimit : ∀ (p : ℝ) (l : ℕ) (wL wH : ℕ → Fin l → EReal)
              (wL₀ wH₀ : Fin l → EReal) (v : ℕ → ℝ) (v₀ : ℝ),
              (∀ j, Tendsto (fun n => wL n j) atTop (𝓝 (wL₀ j))) →
              (∀ j, Tendsto (fun n => wH n j) atTop (𝓝 (wH₀ j))) → Tendsto v atTop (𝓝 v₀) →
              (∀ j, (v₀ : EReal) ≠ wL₀ j ∧ (v₀ : EReal) ≠ wH₀ j) →
              Tendsto (fun n => policy p l (wL n) (wH n) (v n)) atTop (𝓝 (policy p l wL₀ wH₀ v₀)) := by
            intro p l wL wH wL₀ wH₀ v v₀ hL hH hv hne
            apply Tendsto.const_mul
            apply tendsto_finset_sum
            intro j hj
            exact hintervalMovingLimit _ _ _ _ v v₀ (hL j) (hH j) hv (hne j).1 (hne j).2
          have hfamilyStats : ∀ (θ σ : ℝ), 0 < σ → ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 0) →
              Tendsto (fun n => (famModel θ σ (s n)).σθ) atTop (𝓝 σ) ∧
              Tendsto (fun n => (famModel θ σ (s n)).tau) atTop (𝓝 1) ∧
              Tendsto (fun n => (famModel θ σ (s n)).σv2) atTop (𝓝 0) := by
            intro θ σ hσ s hs
            have hsd : Tendsto (fun n => Real.sqrt (σ ^ 2 - (s n) ^ 2)) atTop (𝓝 σ) := by
              have harg : Tendsto (fun n => σ ^ 2 - (s n) ^ 2) atTop (𝓝 (σ ^ 2)) := by
                simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => σ ^ 2) atTop (𝓝 (σ ^ 2))).sub (hs.pow 2))
              simpa only [Function.comp_def, Real.sqrt_sq hσ.le] using
                (Real.continuous_sqrt.tendsto (σ ^ 2)).comp harg
            refine ⟨hsd, ?_, ?_⟩
            · have hlim := (hsd.pow 2).div ((hs.pow 2).add (hsd.pow 2)) (by positivity : (0 : ℝ) ^ 2 + σ ^ 2 ≠ 0)
              change Tendsto (fun n => (Real.sqrt (σ ^ 2 - s n ^ 2)) ^ 2 /
                (s n ^ 2 + (Real.sqrt (σ ^ 2 - s n ^ 2)) ^ 2)) atTop (𝓝 (σ ^ 2 / (0 ^ 2 + σ ^ 2))) at hlim
              simpa [Model.tau, famModel, ne_of_gt hσ] using hlim
            · have hlim := ((hs.pow 2).mul (hsd.pow 2)).div ((hs.pow 2).add (hsd.pow 2))
                (by positivity : (0 : ℝ) ^ 2 + σ ^ 2 ≠ 0)
              change Tendsto (fun n => s n ^ 2 * (Real.sqrt (σ ^ 2 - s n ^ 2)) ^ 2 /
                (s n ^ 2 + (Real.sqrt (σ ^ 2 - s n ^ 2)) ^ 2)) atTop (𝓝 (0 ^ 2 * σ ^ 2 / (0 ^ 2 + σ ^ 2))) at hlim
              simpa [Model.σv2, famModel] using hlim
          have hcondSmallNoise : ∀ (θ σ p : ℝ), 0 < σ → ∀ (l : ℕ) (s : ℕ → ℝ),
              (∀ n, s n ∈ Set.Ioo 0 σ) → Tendsto s atTop (𝓝 0) →
              ∀ (wL wH : ℕ → Fin l → EReal) (wL₀ wH₀ : Fin l → EReal),
              (∀ j, Tendsto (fun n => wL n j) atTop (𝓝 (wL₀ j))) →
              (∀ j, Tendsto (fun n => wH n j) atTop (𝓝 (wH₀ j))) →
              ∀ x : ℝ, (∀ j, (x : EReal) ≠ wL₀ j ∧ (x : EReal) ≠ wH₀ j) →
              Tendsto (fun n => (famModel θ σ (s n)).condReward (policy p l (wL n) (wH n)) x)
                atTop (𝓝 (policy p l wL₀ wH₀ x)) := by
            intro θ σ p hσ l s hs hslim wL wH wL₀ wH₀ hL hH x hx
            have hstats := hfamilyStats θ σ hσ s hslim
            have hm : Tendsto (fun n => (famModel θ σ (s n)).postMean x) atTop (𝓝 x) := by
              change Tendsto (fun n => (famModel θ σ (s n)).tau * x + (1 - (famModel θ σ (s n)).tau) * θ) atTop (𝓝 x)
              simpa only [one_mul, sub_self, zero_mul, add_zero] using
                ((hstats.2.1.mul_const x).add (((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hstats.2.1).mul_const θ))
            have hsd : Tendsto (fun n => Real.sqrt (famModel θ σ (s n)).σv2) atTop (𝓝 0) := by
              simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hstats.2.2
            have heqn : (fun n => (famModel θ σ (s n)).condReward (policy p l (wL n) (wH n)) x) =
                (fun n => ∫ z, policy p l (wL n) (wH n)
                  (Real.sqrt (famModel θ σ (s n)).σv2 * z + (famModel θ σ (s n)).postMean x)
                    ∂gaussianReal 0 1) := by
              funext n
              unfold Model.condReward Model.posterior
              have hvar := hvariancePos (famModel θ σ (s n)) (hfamily θ σ (s n) hσ (hs n)).1
              convert hgaussIntegral ((famModel θ σ (s n)).postMean x)
                (Real.sqrt (famModel θ σ (s n)).σv2) (policy p l (wL n) (wH n))
                  (hpolicyMeas p l (wL n) (wH n)) using 1
              rw [Real.sq_sqrt hvar.le]
            rw [heqn]
            have hlim : Tendsto (fun n => ∫ z, policy p l (wL n) (wH n)
                (Real.sqrt (famModel θ σ (s n)).σv2 * z + (famModel θ σ (s n)).postMean x)
                  ∂gaussianReal 0 1) atTop (𝓝 (∫ _ : ℝ, policy p l wL₀ wH₀ x ∂gaussianReal 0 1)) := by
              apply tendsto_integral_of_dominated_convergence (fun _ => |p| * l)
              · intro n
                exact ((hpolicyMeas p l (wL n) (wH n)).comp
                  ((measurable_const.mul measurable_id).add_const _)).aestronglyMeasurable
              · exact integrable_const _
              · intro n
                exact ae_of_all _ fun z => hpolicyBound p l (wL n) (wH n) _
              · exact ae_of_all _ fun z => hpolicyMovingLimit p l wL wH wL₀ wH₀ _ x hL hH
                  (by simpa only [zero_mul, zero_add] using (hsd.mul_const z).add hm) hx
            simpa using hlim
          have hcdfTop : Tendsto stdNormalCDF atTop (𝓝 1) := by
            have heq : stdNormalCDF = cdf (gaussianReal 0 1) := funext hcdfEq
            rw [heq]
            exact tendsto_cdf_atTop _
          have hcdfBot : Tendsto stdNormalCDF atBot (𝓝 0) := by
            have heq : stdNormalCDF = cdf (gaussianReal 0 1) := funext hcdfEq
            rw [heq]
            exact tendsto_cdf_atBot _
          have hcdfScale : ∀ (s a : ℕ → ℝ) (a₀ : ℝ), (∀ n, 0 < s n) → Tendsto s atTop (𝓝 0) →
              Tendsto a atTop (𝓝 a₀) → a₀ ≠ 0 → Tendsto (fun n => stdNormalCDF (a n / s n))
                atTop (𝓝 (if 0 < a₀ then (1 : ℝ) else 0)) := by
            intro s a a₀ hs hslim ha ha₀
            have hinv : Tendsto (fun n => (s n)⁻¹) atTop atTop :=
              tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
                ⟨hslim, Eventually.of_forall hs⟩)
            by_cases hpos : 0 < a₀
            · rw [if_pos hpos]
              exact hcdfTop.comp (by simpa only [div_eq_mul_inv] using ha.pos_mul_atTop hpos hinv)
            · rw [if_neg hpos]
              have hneg : a₀ < 0 := by order
              have hn : Tendsto (fun n => (-a n) * (s n)⁻¹) atTop atTop :=
                ha.neg.pos_mul_atTop (neg_pos.mpr hneg) hinv
              have hdiv : Tendsto (fun n => a n / s n) atTop atBot := by
                simpa only [Function.comp_def, neg_mul, neg_neg, div_eq_mul_inv] using
                  tendsto_neg_atTop_atBot.comp hn
              exact hcdfBot.comp hdiv
          have hgaussTail : ∀ (θ σ c : ℝ), 0 < σ →
              (∫ v, (if c < v then (1 : ℝ) else 0) ∂gaussianReal θ (σ ^ 2).toNNReal) =
                stdNormalCDF ((θ - c) / σ) := by
            intro θ σ c hσ
            have hAC : gaussianReal θ (σ ^ 2).toNNReal ≪ volume :=
              gaussianReal_absolutelyContinuous θ (ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)))
            calc
              (∫ v, (if c < v then (1 : ℝ) else 0) ∂gaussianReal θ (σ ^ 2).toNNReal) =
                  ∫ v, (Set.Iic (-c)).indicator (1 : ℝ → ℝ) (-v) ∂gaussianReal θ (σ ^ 2).toNNReal := by
                apply integral_congr_ae
                filter_upwards [hAC.ae_le (volume.ae_ne c)] with v hv
                simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
                by_cases hcv : c < v
                · rw [if_pos hcv, if_pos (by linarith)]
                · rw [if_neg hcv, if_neg (by intro h; apply hv; linarith)]
              _ = cdf (gaussianReal (-θ) (σ ^ 2).toNNReal) (-c) := by
                rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic, ← gaussianReal_map_neg,
                  integral_map (by fun_prop) ((show Measurable ((Set.Iic (-c)).indicator (1 : ℝ → ℝ)) from
                    measurable_const.indicator measurableSet_Iic).aestronglyMeasurable)]
              _ = stdNormalCDF ((θ - c) / σ) := by
                rw [hgaussCDF (-θ) σ (-c) hσ]
                congr 1
                ring
          have hprofitSmallNoise : ∀ (θ σ p : ℝ), 0 < σ → ∀ (l : ℕ) (s : ℕ → ℝ),
              (∀ n, s n ∈ Set.Ioo 0 σ) → Tendsto s atTop (𝓝 0) →
              ∀ (wL wH : ℕ → Fin l → EReal) (wL₀ wH₀ : Fin l → EReal) (c : ℕ → ℝ) (c₀ : ℝ),
              (∀ j, Tendsto (fun n => wL n j) atTop (𝓝 (wL₀ j))) →
              (∀ j, Tendsto (fun n => wH n j) atTop (𝓝 (wH₀ j))) → Tendsto c atTop (𝓝 c₀) →
              Tendsto (fun n => (famModel θ σ (s n)).expectedProfit p (policy p l (wL n) (wH n)) (c n))
                atTop (𝓝 (∫ v, (p - policy p l wL₀ wH₀ v) * (if c₀ < v then (1 : ℝ) else 0)
                  ∂gaussianReal θ (σ ^ 2).toNNReal)) := by
            intro θ σ p hσ l s hs hslim wL wH wL₀ wH₀ c c₀ hL hH hc
            have hstats := hfamilyStats θ σ hσ s hslim
            let G : ℝ → ℝ := fun v => (p - policy p l wL₀ wH₀ v) * (if c₀ < v then 1 else 0)
            have hGMeas : Measurable G := by
              exact (measurable_const.sub (hpolicyMeas p l wL₀ wH₀)).mul
                (measurable_const.ite measurableSet_Ioi measurable_const)
            have hAC : gaussianReal θ (σ ^ 2).toNNReal ≪ volume :=
              gaussianReal_absolutelyContinuous θ (ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)))
            have hgood : ∀ᵐ z : ℝ ∂gaussianReal 0 1,
                σ * z + θ ≠ c₀ ∧ ∀ j, ((σ * z + θ : ℝ) : EReal) ≠ wL₀ j ∧
                  ((σ * z + θ : ℝ) : EReal) ≠ wH₀ j := by
              apply ae_of_ae_map (μ := gaussianReal 0 1) (f := fun z : ℝ => σ * z + θ)
                (p := fun v : ℝ => v ≠ c₀ ∧ ∀ j, (v : EReal) ≠ wL₀ j ∧ (v : EReal) ≠ wH₀ j) (by fun_prop)
              rw [hgaussMap]
              exact hAC.ae_le ((volume.ae_ne c₀).and
                (ae_all_iff.mpr (fun j => (hendpoint (wL₀ j)).and (hendpoint (wH₀ j)))))
            have heqn : (fun n => (famModel θ σ (s n)).expectedProfit p (policy p l (wL n) (wH n)) (c n)) =
                (fun n => ∫ z, (p - policy p l (wL n) (wH n)
                  ((famModel θ σ (s n)).σθ * z + θ)) *
                  stdNormalCDF ((((famModel θ σ (s n)).σθ * z + θ) - c n) / s n) ∂gaussianReal 0 1) := by
              funext n
              exact hgaussIntegral θ (famModel θ σ (s n)).σθ _
                ((measurable_const.sub (hpolicyMeas p l (wL n) (wH n))).mul
                  (hcdfMeas.comp ((measurable_id.sub_const (c n)).div_const (s n))))
            rw [heqn, hgaussIntegral θ σ G hGMeas]
            apply tendsto_integral_of_dominated_convergence (fun _ => |p| + |p| * l)
            · intro n
              apply Measurable.aestronglyMeasurable
              apply Measurable.mul
              · exact measurable_const.sub ((hpolicyMeas p l (wL n) (wH n)).comp
                  ((measurable_const.mul measurable_id).add_const θ))
              · exact hcdfMeas.comp ((((measurable_const.mul measurable_id).add_const θ).sub_const (c n)).div_const (s n))
            · exact integrable_const _
            · intro n
              exact ae_of_all _ fun z => by
                rw [norm_mul]
                have hvol : ‖stdNormalCDF ((((famModel θ σ (s n)).σθ * z + θ) - c n) / s n)‖ ≤ 1 := by
                  rw [Real.norm_eq_abs, abs_of_nonneg (hcdfBounds _).1]
                  exact (hcdfBounds _).2
                calc
                  _ ≤ ‖p - policy p l (wL n) (wH n) ((famModel θ σ (s n)).σθ * z + θ)‖ * 1 :=
                    mul_le_mul_of_nonneg_left hvol (norm_nonneg _)
                  _ ≤ |p| + |p| * l := by
                    simpa only [mul_one, Real.norm_eq_abs] using
                      (norm_sub_le p (policy p l (wL n) (wH n) ((famModel θ σ (s n)).σθ * z + θ))).trans
                        (add_le_add (le_refl ‖p‖) (hpolicyBound p l (wL n) (wH n) _))
            · filter_upwards [hgood] with z hz
              have hv : Tendsto (fun n => (famModel θ σ (s n)).σθ * z + θ) atTop (𝓝 (σ * z + θ)) :=
                (hstats.1.mul_const z).add_const θ
              have hpol := hpolicyMovingLimit p l wL wH wL₀ wH₀ _ (σ * z + θ) hL hH hv hz.2
              have hcdf := hcdfScale s (fun n => ((famModel θ σ (s n)).σθ * z + θ) - c n)
                (σ * z + θ - c₀) (fun n => (hs n).1) hslim (hv.sub hc) (sub_ne_zero.mpr hz.1)
              simpa only [G, sub_pos] using (tendsto_const_nhds.sub hpol).mul hcdf
          have hfixedLimit : ∀ (θ σ p : ℝ), 0 < σ → 0 ≤ p → ∀ l : ℕ,
              Tendsto (fun s => optValueRefund (famModel θ σ s) p l) (𝓝[>] 0)
                (𝓝 (p * stdNormalCDF ((θ - p) / σ))) := by
            intro θ σ p hσ hp l
            apply tendsto_of_subseq_tendsto
            intro s hs
            have hdom : ∀ᶠ n in atTop, s n ∈ Set.Ioo 0 σ :=
              (tendsto_nhdsWithin_iff.mp hs).2.and
                ((tendsto_nhdsWithin_iff.mp hs).1.eventually (Iio_mem_nhds hσ))
            obtain ⟨N, hN⟩ := eventually_atTop.mp hdom
            let t : ℕ → ℝ := fun n => s (n + N)
            have htDom : ∀ n, t n ∈ Set.Ioo 0 σ := fun n => hN (n + N) (by omega)
            have hshift : Tendsto (fun n : ℕ => n + N) atTop atTop := by
              apply tendsto_atTop.mpr
              intro b
              exact eventually_atTop.mpr ⟨b, by intro n hn; omega⟩
            have ht : Tendsto t atTop (𝓝 0) :=
              ((tendsto_nhdsWithin_iff.mp hs).1).comp hshift
            choose r c ho using fun n => hfixedExist (famModel θ σ (t n))
              (hfamily θ σ (t n) hσ (htDom n)).1 p hp l
            choose wL wH hw using fun n => hpolicyOfRepresent p l (r n) (ho n).2.1
            have hparamCompact : IsCompact
                ((Set.univ : Set ((Fin l → EReal) × (Fin l → EReal))).prod (Set.Icc 0 p)) :=
              isCompact_univ.prod isCompact_Icc
            obtain ⟨q, hq, φ, hφ, hqLim⟩ := hparamCompact.tendsto_subseq
              (x := fun n => ((wL n, wH n), c n)) (fun n => ⟨Set.mem_univ _,
                (hcutoffBounds _ p (r n) (c n) (ho n).1).1,
                (hcutoffBounds _ p (r n) (c n) (ho n).1).2.1⟩)
            rcases q with ⟨⟨wL₀, wH₀⟩, c₀⟩
            simp only [nhds_prod_eq] at hqLim
            have hL : ∀ j, Tendsto (fun n => wL (φ n) j) atTop (𝓝 (wL₀ j)) :=
              tendsto_pi_nhds.mp hqLim.fst.fst
            have hH : ∀ j, Tendsto (fun n => wH (φ n) j) atTop (𝓝 (wH₀ j)) :=
              tendsto_pi_nhds.mp hqLim.fst.snd
            have hc : Tendsto (fun n => c (φ n)) atTop (𝓝 c₀) := hqLim.snd
            have htφ : Tendsto (fun n => t (φ n)) atTop (𝓝 0) := ht.comp hφ.tendsto_atTop
            let F₀ : ℝ → ℝ := policy p l wL₀ wH₀
            let μ : Measure ℝ := gaussianReal θ (σ ^ 2).toNNReal
            let G : ℝ → ℝ := fun v => (p - F₀ v) * (if c₀ < v then 1 else 0)
            have hAC : μ ≪ volume :=
              gaussianReal_absolutelyContinuous θ (ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)))
            have hF : ∀ᵐ v : ℝ ∂volume,
                Tendsto (fun n => policy p l (wL (φ n)) (wH (φ n)) v) atTop (𝓝 (F₀ v)) :=
              hpolicyPointwiseLimit p l (fun n => wL (φ n)) (fun n => wH (φ n)) wL₀ wH₀ hL hH
            have hnb : ∀ᵐ v : ℝ ∂volume, ∀ n,
                0 ≤ policy p l (wL (φ n)) (wH (φ n)) v ∧
                  policy p l (wL (φ n)) (wH (φ n)) v ≤ p := by
              rw [ae_all_iff]
              intro n
              filter_upwards [hw (φ n)] with v hv
              rw [← hv]
              exact (ho (φ n)).1.1.2 v
            have hFBounds : ∀ᵐ v : ℝ ∂volume, 0 ≤ F₀ v ∧ F₀ v ≤ p := by
              filter_upwards [hF, hnb] with v hv hvb
              exact ⟨ge_of_tendsto' hv (fun n => (hvb n).1), le_of_tendsto' hv (fun n => (hvb n).2)⟩
            have hcover : ∀ x : ℝ, c₀ < x → x < p →
                (∀ j, (x : EReal) ≠ wL₀ j ∧ (x : EReal) ≠ wH₀ j) → p ≤ F₀ x := by
              intro x hcx hxp hx
              have hcond := hcondSmallNoise θ σ p hσ l (fun n => t (φ n))
                (fun n => htDom (φ n)) htφ (fun n => wL (φ n)) (fun n => wH (φ n)) wL₀ wH₀ hL hH x hx
              have hpay : 0 ≤ F₀ x + x - p := by
                apply ge_of_tendsto (hcond.add_const x |>.sub_const p)
                filter_upwards [hc.eventually_lt_const hcx] with n hn
                have heq := hcondCongr (famModel θ σ (t (φ n)))
                  (hfamily θ σ (t (φ n)) hσ (htDom (φ n))).1 _ _ (hw (φ n))
                rw [← heq]
                exact (ho (φ n)).1.2.1 x hn.le
              have hpos : 0 < F₀ x := by linarith
              have hex : ∃ j : Fin l, intervalReward (wL₀ j) (wH₀ j) x = 1 := by
                by_contra hno
                have hz : F₀ x = 0 := by
                  dsimp [F₀, policy]
                  rw [Finset.sum_eq_zero (fun j hj => ?_), mul_zero]
                  dsimp [intervalReward]
                  split_ifs with hmem
                  · exact False.elim (hno ⟨j, by simp [intervalReward, hmem]⟩)
                  · rfl
                linarith
              rcases hex with ⟨j, hj⟩
              have hsum : (1 : ℝ) ≤ ∑ k : Fin l, intervalReward (wL₀ k) (wH₀ k) x := by
                rw [← hj]
                apply Finset.single_le_sum (s := Finset.univ) (f := fun k : Fin l => intervalReward (wL₀ k) (wH₀ k) x)
                · intro k hk
                  dsimp [intervalReward]
                  split_ifs <;> norm_num
                · exact Finset.mem_univ j
              simpa only [mul_one, F₀, policy] using (mul_le_mul_of_nonneg_left hsum hp)
            have hGMeas : Measurable G :=
              (measurable_const.sub (hpolicyMeas p l wL₀ wH₀)).mul
                (measurable_const.ite measurableSet_Ioi measurable_const)
            have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
            have hGInt : Integrable G μ := by
              apply (integrable_const (|p| + |p| * l)).mono' hGMeas.aestronglyMeasurable
              exact ae_of_all _ fun v => by
                dsimp [G]
                by_cases hcv : c₀ < v
                · rw [if_pos hcv, mul_one]
                  exact (norm_sub_le p (F₀ v)).trans
                    (by simpa only [Real.norm_eq_abs] using
                      add_le_add (le_refl ‖p‖) (hpolicyBound p l wL₀ wH₀ v))
                · rw [if_neg hcv, mul_zero, abs_zero]
                  positivity
            have hRInt : Integrable (fun v : ℝ => p * (if p < v then (1 : ℝ) else 0)) μ := by
              apply ((integrable_const p : Integrable (fun _ : ℝ => p) μ).indicator (s := Set.Ioi p) measurableSet_Ioi).congr
              exact ae_of_all _ fun v => by simp [Set.indicator_apply, mul_ite]
            have hupper : (∫ v, G v ∂μ) ≤ p * stdNormalCDF ((θ - p) / σ) := by
              calc
                (∫ v, G v ∂μ) ≤ ∫ v, p * (if p < v then (1 : ℝ) else 0) ∂μ := by
                  apply integral_mono_ae hGInt hRInt
                  have hne : ∀ᵐ v : ℝ ∂volume, ∀ j, (v : EReal) ≠ wL₀ j ∧ (v : EReal) ≠ wH₀ j :=
                    ae_all_iff.mpr (fun j => (hendpoint (wL₀ j)).and (hendpoint (wH₀ j)))
                  filter_upwards [hAC.ae_le hFBounds, hAC.ae_le hne,
                    hAC.ae_le (volume.ae_ne p)] with v hv hnv hvp
                  dsimp [G]
                  by_cases hcv : c₀ < v
                  · by_cases hpv : p < v
                    · simp only [if_pos hcv, if_pos hpv, mul_one]
                      linarith [hv.1]
                    · have hvlt : v < p := by order
                      simp only [if_pos hcv, if_neg hpv, mul_one, mul_zero]
                      linarith [hcover v hcv hvlt hnv]
                  · rw [if_neg hcv, mul_zero]
                    split_ifs <;> positivity
                _ = p * stdNormalCDF ((θ - p) / σ) := by
                  rw [integral_const_mul, hgaussTail θ σ p hσ]
            have hvalLim : Tendsto (fun n => optValueRefund (famModel θ σ (t (φ n))) p l) atTop
                (𝓝 (∫ v, G v ∂μ)) := by
              have heq : (fun n => optValueRefund (famModel θ σ (t (φ n))) p l) =
                  (fun n => (famModel θ σ (t (φ n))).expectedProfit p
                    (policy p l (wL (φ n)) (wH (φ n))) (c (φ n))) := by
                funext n
                rw [hoptimalRefundValue _ p l _ _ (ho (φ n)), hprofitCongr _
                  (hfamily θ σ (t (φ n)) hσ (htDom (φ n))).1 p _ _ _ (hw (φ n))]
              rw [heq]
              exact hprofitSmallNoise θ σ p hσ l (fun n => t (φ n))
                (fun n => htDom (φ n)) htφ (fun n => wL (φ n)) (fun n => wH (φ n)) wL₀ wH₀
                (fun n => c (φ n)) c₀ hL hH hc
            have hlower : p * stdNormalCDF ((θ - p) / σ) ≤ ∫ v, G v ∂μ := by
              apply ge_of_tendsto' hvalLim
              intro n
              have hv := (hvalueBounds (famModel θ σ (t (φ n))) p l hp).1
              have hm := hfamily θ σ (t (φ n)) hσ (htDom (φ n))
              rw [hbaseline _ hm.1, hm.2] at hv
              exact hv
            have hvalue : (∫ v, G v ∂μ) = p * stdNormalCDF ((θ - p) / σ) := le_antisymm hupper hlower
            rw [hvalue] at hvalLim
            exact ⟨fun n => φ n + N, hvalLim⟩
          have hweakCompact : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
              (S : Set H), Convex ℝ S → IsClosed S → Bornology.IsBounded S →
              IsCompact (toWeakSpace ℝ H '' S) := by
            intro H _ _ _ S hconv hclosed hbounded
            have hsurj : Function.Surjective (NormedSpace.inclusionInDoubleDualWeak ℝ H) := by
              intro G
              let G' : StrongDual ℝ (StrongDual ℝ H) := WeakDual.toStrongDual G
              let f : StrongDual ℝ H := G'.comp (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap
              let x : H := (InnerProductSpace.toDual ℝ H).symm f
              refine ⟨toWeakSpace ℝ H x, ?_⟩
              apply DFunLike.ext
              intro q
              change q x = G q
              let y : H := (InnerProductSpace.toDual ℝ H).symm q
              calc
                q x = inner ℝ y x := (InnerProductSpace.toDual_symm_apply).symm
                _ = inner ℝ x y := real_inner_comm x y
                _ = f y := InnerProductSpace.toDual_symm_apply
                _ = G q := by simp [f, G', y]
            have hc : IsCompact (closure (toWeakSpace ℝ H '' S)) :=
              NormedSpace.isCompact_closure_of_isBounded ℝ H (toWeakSpace ℝ H '' S)
                (by simpa only [Set.preimage_image_eq _ (toWeakSpace ℝ H).injective] using hbounded)
                (by rw [hsurj.range_eq]; exact Set.subset_univ _)
            rwa [← hconv.toWeakSpace_closure ℝ, hclosed.closure_eq] at hc
          have hLpBoxCompact : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], ∀ p : ℝ, 0 ≤ p →
              IsCompact (toWeakSpace ℝ (Lp ℝ 2 μ) '' Set.Icc 0 (Lp.const 2 μ p)) := by
            intro μ hμ p hp
            have := hμ
            have hbox : ∀ f : Lp ℝ 2 μ, f ∈ Set.Icc 0 (Lp.const 2 μ p) →
                ∀ᵐ v : ℝ ∂μ, 0 ≤ f v ∧ f v ≤ p := by
              intro f hf
              filter_upwards [(Lp.coeFn_nonneg f).mpr hf.1,
                (Lp.coeFn_le f (Lp.const 2 μ p)).mpr hf.2, Lp.coeFn_const 2 μ p] with v hl hh hc
              exact ⟨hl, hh.trans_eq hc⟩
            apply hweakCompact
            · intro f hf g hg a b ha hb hab
              have hvals : ∀ᵐ v : ℝ ∂μ, 0 ≤ (a • f + b • g) v ∧ (a • f + b • g) v ≤ p := by
                filter_upwards [hbox f hf, hbox g hg, Lp.coeFn_add (a • f) (b • g),
                  Lp.coeFn_smul a f, Lp.coeFn_smul b g] with v hfv hgv hadd haf hbg
                rw [hadd]
                change (0 ≤ (a • f) v + (b • g) v ∧ (a • f) v + (b • g) v ≤ p)
                rw [haf, hbg]
                simp only [Pi.smul_apply, smul_eq_mul]
                constructor
                · exact add_nonneg (mul_nonneg ha hfv.1) (mul_nonneg hb hgv.1)
                · calc a * f v + b * g v ≤ a * p + b * p :=
                        add_le_add (mul_le_mul_of_nonneg_left hfv.2 ha) (mul_le_mul_of_nonneg_left hgv.2 hb)
                    _ = p := by nlinarith [hab]
              constructor
              · exact (Lp.coeFn_nonneg _).mp (hvals.mono fun v hv => hv.1)
              · apply (Lp.coeFn_le _ _).mp
                filter_upwards [hvals, Lp.coeFn_const 2 μ p] with v hv hc
                exact hv.2.trans_eq hc.symm
            · exact isClosed_Icc
            · apply isBounded_iff_forall_norm_le.mpr
              refine ⟨p, ?_⟩
              intro f hf
              have hlo := (Lp.coeFn_nonneg f).mpr hf.1
              have hhi := (Lp.coeFn_le f (Lp.const 2 μ p)).mpr hf.2
              have hnorm : ∀ᵐ v : ℝ ∂μ, ‖f v‖ ≤ p := by
                filter_upwards [hlo, hhi, Lp.coeFn_const 2 μ p] with v hl hh hc
                calc ‖f v‖ = f v := by rw [Real.norm_eq_abs, abs_of_nonneg hl]
                     _ ≤ (Lp.const 2 μ p) v := hh
                     _ = p := hc
              simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hp hnorm
          have hgaussRatioBound : ∀ (m₀ m₁ a b : ℝ), 0 < b → b < a →
              ∃ C : ℝ, ∀ v : ℝ, ‖gaussianPDFReal m₁ b.toNNReal v / gaussianPDFReal m₀ a.toNNReal v‖ ≤ C := by
            intro m₀ m₁ a b hb hab
            have ha : 0 < a := lt_trans hb hab
            let d : ℝ := 1 / (2 * b) - 1 / (2 * a)
            let B : ℝ := m₁ / b - m₀ / a
            let D : ℝ := m₀ ^ 2 / (2 * a) - m₁ ^ 2 / (2 * b)
            let K : ℝ := (Real.sqrt (2 * Real.pi * b))⁻¹ / (Real.sqrt (2 * Real.pi * a))⁻¹
            have hd : 0 < d := by
              dsimp [d]
              rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
              linarith
            have hK : 0 ≤ K := by dsimp [K]; positivity
            refine ⟨K * Real.exp (D + B ^ 2 / (4 * d)), ?_⟩
            intro v
            have hquad : -d * v ^ 2 + B * v ≤ B ^ 2 / (4 * d) := by
              rw [le_div_iff₀ (by positivity)]
              nlinarith [sq_nonneg (2 * d * v - B)]
            have he : -(v - m₁) ^ 2 / (2 * b) - (-(v - m₀) ^ 2 / (2 * a)) =
                -d * v ^ 2 + B * v + D := by
              dsimp [d, B, D]
              field_simp
              ring
            have hratio : gaussianPDFReal m₁ b.toNNReal v / gaussianPDFReal m₀ a.toNNReal v =
                K * Real.exp (-d * v ^ 2 + B * v + D) := by
              simp only [gaussianPDFReal, Real.toNNReal_of_nonneg hb.le, Real.toNNReal_of_nonneg ha.le,
                NNReal.coe_mk]
              rw [← div_mul_div_comm, ← Real.exp_sub, he]
            rw [hratio, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK (Real.exp_pos _).le)]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hK
          have hvarianceLess : ∀ (M : Model), M.Valid → M.σv2 < M.σθ ^ 2 := by
            intro M hM
            have ht : 0 < M.σθ ^ 2 := sq_pos_of_pos hM.σθ_pos
            have he : 0 ≤ M.σε ^ 2 := sq_nonneg _
            unfold Model.σv2
            rw [div_lt_iff₀ (by positivity)]
            nlinarith [sq_pos_of_pos ht]
          have hkernelMemLp : ∀ (M : Model), M.Valid → ∀ x : ℝ,
              MemLp (fun v => gaussianPDFReal (M.postMean x) M.σv2.toNNReal v /
                gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v) 2 M.prior := by
            intro M hM x
            have : IsProbabilityMeasure M.prior := by unfold Model.prior; infer_instance
            rcases hgaussRatioBound M.θ (M.postMean x) (M.σθ ^ 2) M.σv2
              (hvariancePos M hM) (hvarianceLess M hM) with ⟨C, hC⟩
            apply MemLp.of_bound (C := C)
            · exact ((measurable_gaussianPDFReal _ _).div (measurable_gaussianPDFReal _ _)).aestronglyMeasurable
            · exact ae_of_all _ hC
          have hcdfLip : ∀ x y : ℝ, ‖stdNormalCDF x - stdNormalCDF y‖ ≤
              (1 / Real.sqrt (2 * Real.pi)) * |x - y| := by
            intro x y
            have hdiff : stdNormalCDF x - stdNormalCDF y = ∫ z in y..x, stdNormalPDF z := by
              rw [hcdfIntegral, hcdfIntegral]
              exact intervalIntegral.integral_Iic_sub_Iic hpdfInt.integrableOn hpdfInt.integrableOn
            rw [hdiff]
            apply intervalIntegral.norm_integral_le_of_norm_le_const
            intro z hz
            rw [Real.norm_eq_abs, abs_of_nonneg (hpdfPos z).le]
            unfold stdNormalPDF
            calc (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-z ^ 2 / 2) ≤
                (1 / Real.sqrt (2 * Real.pi)) * 1 := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  rw [Real.exp_le_one_iff]
                  nlinarith [sq_nonneg z]
                 _ = 1 / Real.sqrt (2 * Real.pi) := mul_one _
          have hkernelIntegral : ∀ (M : Model), M.Valid → ∀ (rhat : ℝ → ℝ) (x : ℝ),
              M.condReward rhat x = ∫ v, rhat v *
                (gaussianPDFReal (M.postMean x) M.σv2.toNNReal v /
                  gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v) ∂M.prior := by
            intro M hM rhat x
            have hpvar : M.σv2.toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr (hvariancePos M hM))
            have hvar : (M.σθ ^ 2).toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos hM.σθ_pos))
            change (∫ v, rhat v ∂gaussianReal (M.postMean x) M.σv2.toNNReal) =
              ∫ v, rhat v * (gaussianPDFReal (M.postMean x) M.σv2.toNNReal v /
                gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v) ∂gaussianReal M.θ (M.σθ ^ 2).toNNReal
            rw [integral_gaussianReal_eq_integral_smul hpvar, integral_gaussianReal_eq_integral_smul hvar]
            apply integral_congr_ae
            exact ae_of_all _ fun v => by
              simp only [smul_eq_mul]
              have hden := ne_of_gt (gaussianPDFReal_pos M.θ (M.σθ ^ 2).toNNReal v hvar)
              field_simp
          have hrewardMemLp : ∀ (M : Model) (p : ℝ) (rhat : ℝ → ℝ), IsAdmissibleReward p rhat →
              MemLp rhat 2 M.prior := by
            intro M p rhat hr
            have : IsProbabilityMeasure M.prior := by unfold Model.prior; infer_instance
            apply MemLp.of_bound hr.1.aestronglyMeasurable p
            exact ae_of_all _ fun v => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hr.2 v).1]
              exact (hr.2 v).2
          have hcondInner : ∀ (M : Model) (hM : M.Valid) (p : ℝ) (rhat : ℝ → ℝ)
              (hr : IsAdmissibleReward p rhat) (x : ℝ),
              M.condReward rhat x = inner ℝ ((hrewardMemLp M p rhat hr).toLp rhat)
                ((hkernelMemLp M hM x).toLp (fun v => gaussianPDFReal (M.postMean x) M.σv2.toNNReal v /
                  gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v)) := by
            intro M hM p rhat hr x
            rw [hkernelIntegral M hM rhat x, L2.inner_def]
            apply integral_congr_ae
            filter_upwards [(hrewardMemLp M p rhat hr).coeFn_toLp, (hkernelMemLp M hM x).coeFn_toLp] with v hv hk
            rw [hv, hk]
            simp [RCLike.inner_apply, mul_comm]
          have hsalesMemLp : ∀ (M : Model) (c : ℝ), MemLp (M.salesVolume c) 2 M.prior := by
            intro M c
            have : IsProbabilityMeasure M.prior := by unfold Model.prior; infer_instance
            apply MemLp.of_bound (C := 1)
            · exact (hcdfMeas.comp ((measurable_id.sub_const c).div_const M.σε)).aestronglyMeasurable
            · exact ae_of_all _ fun v => by
                change ‖stdNormalCDF ((v - c) / M.σε)‖ ≤ 1
                rw [Real.norm_eq_abs, abs_of_nonneg (hcdfBounds _).1]
                exact (hcdfBounds _).2
          have hsalesL2Cont : ∀ (M : Model), M.Valid →
              Continuous (fun c => (hsalesMemLp M c).toLp (M.salesVolume c)) := by
            intro M hM
            have : IsProbabilityMeasure M.prior := by unfold Model.prior; infer_instance
            let q : ℝ → Lp ℝ 2 M.prior := fun c => (hsalesMemLp M c).toLp (M.salesVolume c)
            let K : ℝ := (1 / Real.sqrt (2 * Real.pi)) / M.σε
            have hK : 0 ≤ K := by dsimp [K]; exact div_nonneg (by positivity) hM.σε_pos.le
            have hnorm : ∀ c d : ℝ, ‖q c - q d‖ ≤ K * |c - d| := by
              intro c d
              have hAE : ∀ᵐ v : ℝ ∂M.prior, ‖(q c - q d) v‖ ≤ K * |c - d| := by
                filter_upwards [Lp.coeFn_sub (q c) (q d), (hsalesMemLp M c).coeFn_toLp,
                  (hsalesMemLp M d).coeFn_toLp] with v hv hc hd
                rw [hv]
                change ‖(q c) v - (q d) v‖ ≤ K * |c - d|
                rw [hc, hd]
                calc
                  ‖M.salesVolume c v - M.salesVolume d v‖ ≤
                      (1 / Real.sqrt (2 * Real.pi)) * |(v - c) / M.σε - (v - d) / M.σε| := hcdfLip _ _
                  _ = K * |c - d| := by
                    rw [show (v - c) / M.σε - (v - d) / M.σε = (d - c) / M.σε by ring,
                      abs_div, abs_of_pos hM.σε_pos, abs_sub_comm d c]
                    dsimp [K]
                    ring
              simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (mul_nonneg hK (abs_nonneg _)) hAE
            have hlip : LipschitzWith K.toNNReal q := by
              apply LipschitzWith.of_dist_le_mul
              intro c d
              simpa only [dist_eq_norm, Real.norm_eq_abs, Real.toNNReal_of_nonneg hK, NNReal.coe_mk] using hnorm c d
            exact hlip.continuous
          have hcondBoundedCont : ∀ (M : Model), M.Valid → ∀ p rhat,
              IsAdmissibleReward p rhat → Continuous (M.condReward rhat) := by
            intro M hM p rhat hr
            have hb : 0 < M.σv2 := hvariancePos M hM
            have hp : 0 ≤ p := (hr.2 0).1.trans (hr.2 0).2
            have hvar : M.σv2.toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hb)
            have heq : M.condReward rhat = fun x =>
                ∫ v, gaussianPDFReal (M.postMean x) M.σv2.toNNReal v * rhat v := by
              funext x
              exact integral_gaussianReal_eq_integral_smul hvar
            rw [heq, continuous_iff_continuousAt]
            intro x₀
            let R : ℝ := |M.postMean x₀| + 1
            let A : ℝ := (Real.sqrt (2 * Real.pi * M.σv2))⁻¹
            let C : ℝ := p * A * Real.exp (R ^ 2 / (2 * M.σv2))
            have hR : 0 ≤ R := by dsimp [R]; positivity
            have hC : 0 ≤ C := by dsimp [C, A]; positivity
            have hloc : ∀ᶠ x : ℝ in 𝓝 x₀, |M.postMean x| ≤ R := by
              have hcont : Continuous (fun x => |M.postMean x|) := by unfold Model.postMean; fun_prop
              exact (hcont.tendsto x₀ |>.eventually (Iio_mem_nhds (by dsimp [R]; linarith))).mono fun x hx => hx.le
            apply continuousAt_of_dominated (bound := fun v => C * Real.exp (-(1 / (4 * M.σv2)) * v ^ 2))
            · exact Eventually.of_forall fun x =>
                ((measurable_gaussianPDFReal _ _).mul hr.1).aestronglyMeasurable
            · filter_upwards [hloc] with x hx
              exact ae_of_all _ fun v => by
                have hm2 : (M.postMean x) ^ 2 ≤ R ^ 2 := by
                  simpa only [← pow_two, sq_abs] using mul_self_le_mul_self (abs_nonneg (M.postMean x)) hx
                have hq : -(v - M.postMean x) ^ 2 ≤ R ^ 2 - v ^ 2 / 2 := by
                  nlinarith [sq_nonneg (v - 2 * M.postMean x)]
                have he : -(v - M.postMean x) ^ 2 / (2 * M.σv2) ≤
                    R ^ 2 / (2 * M.σv2) + (-(1 / (4 * M.σv2)) * v ^ 2) := by
                  calc
                    -(v - M.postMean x) ^ 2 / (2 * M.σv2) ≤ (R ^ 2 - v ^ 2 / 2) / (2 * M.σv2) :=
                      div_le_div_of_nonneg_right hq (by positivity)
                    _ = R ^ 2 / (2 * M.σv2) + (-(1 / (4 * M.σv2)) * v ^ 2) := by ring
                rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg (gaussianPDFReal_nonneg _ _ _), abs_of_nonneg (hr.2 v).1]
                calc
                  gaussianPDFReal (M.postMean x) M.σv2.toNNReal v * rhat v ≤
                      gaussianPDFReal (M.postMean x) M.σv2.toNNReal v * p :=
                    mul_le_mul_of_nonneg_left (hr.2 v).2 (gaussianPDFReal_nonneg _ _ _)
                  _ ≤ (A * Real.exp (R ^ 2 / (2 * M.σv2) + (-(1 / (4 * M.σv2)) * v ^ 2))) * p := by
                    apply mul_le_mul_of_nonneg_right _ hp
                    simp only [gaussianPDFReal, Real.toNNReal_of_nonneg hb.le, NNReal.coe_mk]
                    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
                  _ = C * Real.exp (-(1 / (4 * M.σv2)) * v ^ 2) := by
                    rw [Real.exp_add]
                    dsimp [C]
                    ring
            · exact (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * M.σv2))).const_mul C
            · exact ae_of_all _ fun v => by
                unfold gaussianPDFReal Model.postMean
                fun_prop
          have hweakEvalJoint : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
              (X : Type) [TopologicalSpace X] (f : X → WeakSpace ℝ H) (q : X → H) (R : ℝ),
              Continuous f → Continuous q → (∀ x, ‖(toWeakSpace ℝ H).symm (f x)‖ ≤ R) →
              Continuous (fun x => inner ℝ ((toWeakSpace ℝ H).symm (f x)) (q x)) := by
            intro H _ _ _ X _ f q R hf hq hR
            let u : X → H := fun x => (toWeakSpace ℝ H).symm (f x)
            rw [continuous_iff_continuousAt]
            intro x₀
            have he₀ : Continuous (fun w : WeakSpace ℝ H =>
                (InnerProductSpace.toDual ℝ H (q x₀)) ((toWeakSpace ℝ H).symm w)) :=
              WeakBilin.eval_continuous (topDualPairing ℝ H).flip (InnerProductSpace.toDual ℝ H (q x₀))
            have he : Continuous (fun x => inner ℝ (u x) (q x₀)) := by
              simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm, u, Function.comp_def] using he₀.comp hf
            have hb : Tendsto (fun x => R * ‖q x - q x₀‖ +
                ‖inner ℝ (u x) (q x₀) - inner ℝ (u x₀) (q x₀)‖) (𝓝 x₀) (𝓝 0) := by
              simpa only [sub_self, norm_zero, mul_zero, add_zero] using
                ((((hq.tendsto x₀).sub_const (q x₀)).norm.const_mul R).add
                  (((he.tendsto x₀).sub_const (inner ℝ (u x₀) (q x₀))).norm))
            apply tendsto_iff_norm_sub_tendsto_zero.mpr
            apply squeeze_zero (fun x => norm_nonneg _) _ hb
            intro x
            calc
              ‖inner ℝ (u x) (q x) - inner ℝ (u x₀) (q x₀)‖ =
                  ‖inner ℝ (u x) (q x - q x₀) +
                    (inner ℝ (u x) (q x₀) - inner ℝ (u x₀) (q x₀))‖ := by
                rw [inner_sub_right]
                congr 1
                ring
              _ ≤ ‖inner ℝ (u x) (q x - q x₀)‖ +
                  ‖inner ℝ (u x) (q x₀) - inner ℝ (u x₀) (q x₀)‖ := norm_add_le _ _
              _ ≤ R * ‖q x - q x₀‖ + ‖inner ℝ (u x) (q x₀) - inner ℝ (u x₀) (q x₀)‖ := by
                apply add_le_add_left
                exact (norm_inner_le_norm (u x) (q x - q x₀)).trans
                  (mul_le_mul_of_nonneg_right (hR x) (norm_nonneg _))
          have hprofitInner : ∀ (M : Model) (hM : M.Valid) (p : ℝ) (rhat : ℝ → ℝ)
              (hr : IsAdmissibleReward p rhat) (c : ℝ),
              M.expectedProfit p rhat c = p * stdNormalCDF ((M.θ - c) / M.σ) -
                inner ℝ ((hrewardMemLp M p rhat hr).toLp rhat)
                  ((hsalesMemLp M c).toLp (M.salesVolume c)) := by
            intro M hM p rhat hr c
            have : IsProbabilityMeasure M.prior := by unfold Model.prior; infer_instance
            have hi : Integrable (fun v => rhat v * M.salesVolume c v) M.prior :=
              (hrewardMemLp M p rhat hr).integrable_mul (hsalesMemLp M c)
            have hsint : Integrable (M.salesVolume c) M.prior := (hsalesMemLp M c).integrable (by norm_num)
            rw [L2.inner_def]
            have hinner : (∫ v, inner ℝ (((hrewardMemLp M p rhat hr).toLp rhat) v)
                (((hsalesMemLp M c).toLp (M.salesVolume c)) v) ∂M.prior) =
                ∫ v, rhat v * M.salesVolume c v ∂M.prior := by
              apply integral_congr_ae
              filter_upwards [(hrewardMemLp M p rhat hr).coeFn_toLp, (hsalesMemLp M c).coeFn_toLp] with v hv hq
              rw [hv, hq]
              simp [RCLike.inner_apply, mul_comm]
            rw [hinner, ← hsalesMean M hM c, ← integral_const_mul, ← integral_sub (hsint.const_mul p) hi]
            apply integral_congr_ae
            exact ae_of_all _ fun v => by ring
          have hgaussMeanAnalytic : ∀ (b p : ℝ), 0 < b → ∀ f : ℝ → ℝ,
              IsAdmissibleReward p f →
              AnalyticOnNhd ℝ (fun m => ∫ v, f v ∂gaussianReal m b.toNNReal) Set.univ := by
            intro b p hb f hf
            let μ : Measure ℝ := gaussianReal 0 b.toNNReal
            let ν : Measure ℝ := μ.withDensity (fun v => ENNReal.ofReal (f v))
            have hfm : Measurable (fun v => ENNReal.ofReal (f v)) := hf.1.ennreal_ofReal
            have hfin : ∀ᵐ v : ℝ ∂μ, ENNReal.ofReal (f v) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
            have hexp : ∀ t : ℝ, Integrable (fun v : ℝ => Real.exp (t * v)) ν := by
              intro t
              rw [integrable_withDensity_iff_integrable_smul' hfm hfin]
              simp only [ENNReal.toReal_ofReal (hf.2 _).1, smul_eq_mul]
              apply ((integrable_exp_mul_gaussianReal t).const_mul p).mono'
              · exact (hf.1.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
              · exact ae_of_all _ fun v => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf.2 v).1 (Real.exp_pos _).le)]
                  exact mul_le_mul_of_nonneg_right (hf.2 v).2 (Real.exp_pos _).le
            have hdom : integrableExpSet id ν = Set.univ := by
              ext t
              simp only [Set.mem_univ, iff_true, integrableExpSet, Set.mem_setOf_eq, id_eq]
              exact hexp t
            have heq : (fun m => ∫ v, f v ∂gaussianReal m b.toNNReal) =
                fun m => Real.exp (-m ^ 2 / (2 * b)) * mgf id ν (m / b) := by
              funext m
              rw [mgf, integral_withDensity_eq_integral_toReal_smul hfm hfin]
              simp only [ENNReal.toReal_ofReal (hf.2 _).1, smul_eq_mul, id_eq]
              rw [← integral_const_mul]
              rw [integral_gaussianReal_eq_integral_smul (ne_of_gt (Real.toNNReal_pos.mpr hb)),
                integral_gaussianReal_eq_integral_smul (ne_of_gt (Real.toNNReal_pos.mpr hb))]
              apply integral_congr_ae
              exact ae_of_all _ fun v => by
                simp only [gaussianPDFReal, Real.toNNReal_of_nonneg hb.le, NNReal.coe_mk, smul_eq_mul, sub_zero]
                rw [show -((v - m) ^ 2) / (2 * b) = -v ^ 2 / (2 * b) + (-m ^ 2 / (2 * b) + m / b * v) by ring]
                rw [Real.exp_add, Real.exp_add]
                ring
            rw [heq]
            intro m hm
            have he : AnalyticAt ℝ (fun m : ℝ => Real.exp (-m ^ 2 / (2 * b))) m := by fun_prop
            exact he.mul ((analyticAt_mgf (X := id) (μ := ν) (by simp [hdom])).comp (analyticAt_id.div_const))
          have hcondAnalytic : ∀ (M : Model), M.Valid → ∀ p r,
              IsAdmissibleReward p r → AnalyticOnNhd ℝ (M.condReward r) Set.univ := by
            intro M hM p r hr x hx
            have hm : AnalyticAt ℝ (M.postMean) x := by
              unfold Model.postMean
              fun_prop
            exact (hgaussMeanAnalytic M.σv2 p (hvariancePos M hM) r hr
              (M.postMean x) (Set.mem_univ _)).comp hm
          have hfiniteZeros : ∀ (f : ℝ → ℝ), AnalyticOnNhd ℝ f Set.univ →
              (∃ x, f x ≠ 0) → ∀ a b : ℝ, {x ∈ Set.Icc a b | f x = 0}.Finite := by
            intro f hf hn a b
            have hcod : ∀ᶠ x in codiscreteWithin (Set.univ : Set ℝ), f x ≠ 0 := by
              rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h | h
              · rcases hn with ⟨x, hx⟩
                exact False.elim (hx (h (Set.mem_univ x)))
              · exact h
            have hk := (Filter.codiscreteWithin_mono (Set.subset_univ (Set.Icc a b))) hcod
            have ht := (isCompact_Icc : IsCompact (Set.Icc a b)).finite_sdiff_of_mem_codiscreteWithin hk
            convert ht using 1
            ext x
            simp
          have hfiniteActive : ∀ (M : Model), M.Valid → ∀ p r,
              IsAdmissibleReward p r → {x | M.condReward r x + x - p = 0}.Finite := by
            intro M hM p r hr
            let U : ℝ → ℝ := fun x => M.condReward r x + x - p
            have ha : AnalyticOnNhd ℝ U Set.univ := by
              intro x hx
              exact (((hcondAnalytic M hM p r hr) x hx).add analyticAt_id).sub analyticAt_const
            have hn : ∃ x, U x ≠ 0 := by
              refine ⟨p + 1, ?_⟩
              have hb := (hrewardBounds M p r hr (p + 1)).1
              dsimp [U]
              linarith
            have heq : {x | U x = 0} = {x ∈ Set.Icc 0 p | U x = 0} := by
              ext x
              constructor
              · intro hx
                have hb := hrewardBounds M p r hr x
                exact ⟨⟨by dsimp [U] at hx; linarith,
                  by dsimp [U] at hx; linarith⟩, hx⟩
              · exact fun hx => hx.2
            change {x | U x = 0}.Finite
            rw [heq]
            exact hfiniteZeros U ha hn 0 p
          have hcondLip : ∀ (M : Model) (p : ℝ) (r : ℝ → ℝ), IsAdmissibleReward p r →
              ∀ k : NNReal, LipschitzWith k r → ∀ x y : ℝ,
              ‖M.condReward r x - M.condReward r y‖ ≤ k * |M.postMean x - M.postMean y| := by
            intro M p r hr k hk x y
            have : IsProbabilityMeasure (M.posterior y) := by unfold Model.posterior; infer_instance
            have hpost : M.posterior x = (M.posterior y).map
                (fun v => v + (M.postMean x - M.postMean y)) := by
              unfold Model.posterior
              rw [gaussianReal_map_add_const]
              congr 1
              ring
            have hp : 0 ≤ p := (hr.2 0).1.trans (hr.2 0).2
            have hi : Integrable r (M.posterior y) := by
              apply (integrable_const p).mono' hr.1.aestronglyMeasurable
              exact ae_of_all _ fun v => by
                rw [Real.norm_eq_abs, abs_of_nonneg (hr.2 v).1]
                exact (hr.2 v).2
            have hi' : Integrable (fun v => r (v + (M.postMean x - M.postMean y))) (M.posterior y) := by
              apply (integrable_const p).mono' ((hr.1.comp (measurable_id.add_const _)).aestronglyMeasurable)
              exact ae_of_all _ fun v => by
                change |r (v + (M.postMean x - M.postMean y))| ≤ p
                rw [abs_of_nonneg (hr.2 _).1]
                exact (hr.2 _).2
            change ‖(∫ v, r v ∂M.posterior x) - (∫ v, r v ∂M.posterior y)‖ ≤ _
            rw [hpost,
              integral_map (by fun_prop) hr.1.aestronglyMeasurable, ← integral_sub hi' hi]
            have hb : ∀ᵐ v : ℝ ∂M.posterior y,
                ‖r (v + (M.postMean x - M.postMean y)) - r v‖ ≤ k * |M.postMean x - M.postMean y| :=
              ae_of_all _ fun v => by
                simpa only [Real.norm_eq_abs, add_sub_cancel_left] using hk.norm_sub_le (v + (M.postMean x - M.postMean y)) v
            simpa using norm_integral_le_of_norm_le_const hb
          have hrootFeasible : ∀ (M : Model), M.Valid → ∀ p : ℝ, 0 ≤ p → ∀ r : ℝ → ℝ,
              IsAdmissibleReward p r → ∀ k : NNReal, (k : ℝ) < 1 → LipschitzWith k r →
              ∃ c, Feasible3 M p r c ∧ ∀ x y : ℝ, x ≤ y →
                (1 - (k : ℝ)) * (y - x) ≤ (M.condReward r y + y - p) - (M.condReward r x + x - p) := by
            intro M hM p hp r hr k hk hkr
            have hLip := hcondLip M p r hr k hkr
            have hCont := hcondBoundedCont M hM p r hr
            have hBounds := hrewardBounds M p r hr
            have htau : 0 ≤ M.tau ∧ M.tau ≤ 1 := by
              have hden : 0 < M.σε ^ 2 + M.σθ ^ 2 :=
                add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hM.σθ_pos)
              constructor
              · unfold Model.tau; positivity
              · unfold Model.tau
                rw [div_le_one hden]
                linarith [sq_nonneg M.σε]
            let F : ℝ → ℝ := fun x => M.condReward r x + x - p
            have hstrong : ∀ x y : ℝ, x ≤ y → (1 - (k : ℝ)) * (y - x) ≤ F y - F x := by
              intro x y hxy
              have hh := hLip x y
              rw [show M.postMean x - M.postMean y = M.tau * (x - y) by unfold Model.postMean; ring,
                abs_mul, abs_of_nonneg htau.1, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy),
                Real.norm_eq_abs] at hh
              have hh' : |M.condReward r x - M.condReward r y| ≤ (k : ℝ) * (y - x) :=
                hh.trans (by
                  calc (k : ℝ) * (M.tau * (y - x)) ≤ k * (1 * (y - x)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htau.2
                      (sub_nonneg.mpr hxy)) k.coe_nonneg
                       _ = k * (y - x) := by ring)
              have hlow := (abs_le.mp hh').2
              dsimp [F]
              nlinarith
            have hfc : Continuous F := (hCont.add continuous_id).sub continuous_const
            have hF0 : F 0 ≤ 0 := by have hb := (hBounds 0).2; dsimp [F]; linarith
            have hFp : 0 ≤ F p := by have hb := (hBounds p).1; dsimp [F]; linarith
            obtain ⟨c, hc, hroot⟩ := intermediate_value_Icc hp hfc.continuousOn ⟨hF0, hFp⟩
            refine ⟨c, ⟨hr, ?_, ?_⟩, hstrong⟩
            · intro x hx
              have hh := hstrong c x hx
              have hn : 0 ≤ (1 - (k : ℝ)) * (x - c) := mul_nonneg (by linarith) (sub_nonneg.mpr hx)
              dsimp [F] at hroot hh
              linarith
            · intro x hx
              have hh := hstrong x c hx
              have hn : 0 ≤ (1 - (k : ℝ)) * (c - x) := mul_nonneg (by linarith) (sub_nonneg.mpr hx)
              dsimp [F] at hroot hh
              linarith
          have hcondContinuousSmallNoise : ∀ (θ σ p : ℝ), 0 < σ → ∀ r : ℝ → ℝ,
              IsAdmissibleReward p r → Continuous r → ∀ s x : ℕ → ℝ,
              (∀ n, s n ∈ Set.Ioo 0 σ) → Tendsto s atTop (𝓝 0) → ∀ x₀ : ℝ,
              Tendsto x atTop (𝓝 x₀) →
              Tendsto (fun n => (famModel θ σ (s n)).condReward r (x n)) atTop (𝓝 (r x₀)) := by
            intro θ σ p hσ r hr hrc s x hs hslim x₀ hx
            have hstats := hfamilyStats θ σ hσ s hslim
            have hm : Tendsto (fun n => (famModel θ σ (s n)).postMean (x n)) atTop (𝓝 x₀) := by
              change Tendsto (fun n => (famModel θ σ (s n)).tau * x n +
                (1 - (famModel θ σ (s n)).tau) * θ) atTop (𝓝 x₀)
              simpa only [one_mul, sub_self, zero_mul, add_zero] using
                ((hstats.2.1.mul hx).add (((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hstats.2.1).mul_const θ))
            have hsd : Tendsto (fun n => Real.sqrt (famModel θ σ (s n)).σv2) atTop (𝓝 0) := by
              simpa only [Real.sqrt_zero, Function.comp_def] using
                (Real.continuous_sqrt.tendsto 0).comp hstats.2.2
            have heqn : (fun n => (famModel θ σ (s n)).condReward r (x n)) =
                fun n => ∫ z, r (Real.sqrt (famModel θ σ (s n)).σv2 * z +
                  (famModel θ σ (s n)).postMean (x n)) ∂gaussianReal 0 1 := by
              funext n
              unfold Model.condReward Model.posterior
              convert hgaussIntegral ((famModel θ σ (s n)).postMean (x n))
                (Real.sqrt (famModel θ σ (s n)).σv2) r hr.1 using 1
              rw [Real.sq_sqrt (hvariancePos _ (hfamily θ σ (s n) hσ (hs n)).1).le]
            rw [heqn]
            have ht : Tendsto (fun n => ∫ z, r (Real.sqrt (famModel θ σ (s n)).σv2 * z +
                (famModel θ σ (s n)).postMean (x n)) ∂gaussianReal 0 1) atTop
                (𝓝 (∫ _ : ℝ, r x₀ ∂gaussianReal 0 1)) := by
              apply tendsto_integral_of_dominated_convergence (fun _ => p)
              · intro n
                exact (hr.1.comp ((measurable_const.mul measurable_id).add_const _)).aestronglyMeasurable
              · exact integrable_const _
              · intro n
                exact ae_of_all _ fun z => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (hr.2 _).1]
                  exact (hr.2 _).2
              · exact ae_of_all _ fun z => (hrc.tendsto x₀).comp
                  (by simpa only [zero_mul, zero_add] using (hsd.mul_const z).add hm)
            simpa using ht
          have hprofitContinuousSmallNoise : ∀ (θ σ p : ℝ), 0 < σ → ∀ r : ℝ → ℝ,
              IsAdmissibleReward p r → Continuous r → ∀ s c : ℕ → ℝ,
              (∀ n, s n ∈ Set.Ioo 0 σ) → Tendsto s atTop (𝓝 0) → ∀ c₀ : ℝ,
              Tendsto c atTop (𝓝 c₀) →
              Tendsto (fun n => (famModel θ σ (s n)).expectedProfit p r (c n)) atTop
                (𝓝 (∫ v, (p - r v) * (if c₀ < v then (1 : ℝ) else 0)
                  ∂gaussianReal θ (σ ^ 2).toNNReal)) := by
            intro θ σ p hσ r hr hrc s c hs hslim c₀ hc
            have hp : 0 ≤ p := (hr.2 0).1.trans (hr.2 0).2
            have hstats := hfamilyStats θ σ hσ s hslim
            let G : ℝ → ℝ := fun v => (p - r v) * (if c₀ < v then 1 else 0)
            have hG : Measurable G := (measurable_const.sub hr.1).mul
              (measurable_const.ite measurableSet_Ioi measurable_const)
            have hAC : gaussianReal θ (σ ^ 2).toNNReal ≪ volume :=
              gaussianReal_absolutelyContinuous θ (ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)))
            have hgood : ∀ᵐ z : ℝ ∂gaussianReal 0 1, σ * z + θ ≠ c₀ := by
              apply ae_of_ae_map (μ := gaussianReal 0 1) (f := fun z : ℝ => σ * z + θ)
                (p := fun v : ℝ => v ≠ c₀) (by fun_prop)
              rw [hgaussMap]
              exact hAC.ae_le (volume.ae_ne c₀)
            have heqn : (fun n => (famModel θ σ (s n)).expectedProfit p r (c n)) =
                fun n => ∫ z, (p - r ((famModel θ σ (s n)).σθ * z + θ)) *
                  stdNormalCDF ((((famModel θ σ (s n)).σθ * z + θ) - c n) / s n) ∂gaussianReal 0 1 := by
              funext n
              exact hgaussIntegral θ (famModel θ σ (s n)).σθ _
                ((measurable_const.sub hr.1).mul
                  (hcdfMeas.comp ((measurable_id.sub_const (c n)).div_const (s n))))
            rw [heqn, hgaussIntegral θ σ G hG]
            apply tendsto_integral_of_dominated_convergence (fun _ => p)
            · intro n
              exact ((measurable_const.sub (hr.1.comp ((measurable_const.mul measurable_id).add_const θ))).mul
                (hcdfMeas.comp ((((measurable_const.mul measurable_id).add_const θ).sub_const (c n)).div_const (s n)))).aestronglyMeasurable
            · exact integrable_const _
            · intro n
              exact ae_of_all _ fun z => by
                rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (hr.2 _).2) (hcdfBounds _).1)]
                calc (p - r _) * stdNormalCDF _ ≤ (p - r _) * 1 :=
                        mul_le_mul_of_nonneg_left (hcdfBounds _).2 (sub_nonneg.mpr (hr.2 _).2)
                     _ ≤ p := by linarith [(hr.2 ((famModel θ σ (s n)).σθ * z + θ)).1]
            · filter_upwards [hgood] with z hz
              have hv : Tendsto (fun n => (famModel θ σ (s n)).σθ * z + θ) atTop (𝓝 (σ * z + θ)) :=
                (hstats.1.mul_const z).add_const θ
              have hcdf := hcdfScale s (fun n => ((famModel θ σ (s n)).σθ * z + θ) - c n)
                (σ * z + θ - c₀) (fun n => (hs n).1) hslim (hv.sub hc) (sub_ne_zero.mpr hz)
              simpa only [G, sub_pos, Function.comp_def] using (tendsto_const_nhds.sub ((hrc.tendsto _).comp hv)).mul hcdf
          have hcontinuousCandidateLimit : ∀ (θ σ p : ℝ), 0 < σ → 0 ≤ p →
              ∀ (k : NNReal) (r : ℝ → ℝ) (a : ℝ), (k : ℝ) < 1 →
              IsAdmissibleReward p r → LipschitzWith k r → r a + a = p →
              ∃ c : ℝ → ℝ, (∀ s ∈ Set.Ioo 0 σ, Feasible3 (famModel θ σ s) p r (c s)) ∧
                Tendsto (fun s => (famModel θ σ s).expectedProfit p r (c s)) (𝓝[>] 0)
                  (𝓝 (∫ v, (p - r v) * (if a < v then (1 : ℝ) else 0)
                    ∂gaussianReal θ (σ ^ 2).toNNReal)) := by
            intro θ σ p hσ hp k r a hk hr hkr hroot
            let c : ℝ → ℝ := fun s => if hs : s ∈ Set.Ioo 0 σ then
              (hrootFeasible (famModel θ σ s) (hfamily θ σ s hσ hs).1 p hp r hr k hk hkr).choose else a
            have hc : ∀ s (hs : s ∈ Set.Ioo 0 σ),
                Feasible3 (famModel θ σ s) p r (c s) ∧ ∀ x y : ℝ, x ≤ y →
                  (1 - (k : ℝ)) * (y - x) ≤
                    ((famModel θ σ s).condReward r y + y - p) -
                      ((famModel θ σ s).condReward r x + x - p) := by
              intro s hs
              dsimp only [c]
              rw [dif_pos hs]
              exact (hrootFeasible (famModel θ σ s) (hfamily θ σ s hσ hs).1 p hp r hr k hk hkr).choose_spec
            refine ⟨c, fun s hs => (hc s hs).1, ?_⟩
            apply tendsto_of_subseq_tendsto
            intro s hs
            have hdom : ∀ᶠ n in atTop, s n ∈ Set.Ioo 0 σ :=
              (tendsto_nhdsWithin_iff.mp hs).2.and
                ((tendsto_nhdsWithin_iff.mp hs).1.eventually (Iio_mem_nhds hσ))
            obtain ⟨N, hN⟩ := eventually_atTop.mp hdom
            let t : ℕ → ℝ := fun n => s (n + N)
            have htDom : ∀ n, t n ∈ Set.Ioo 0 σ := fun n => hN (n + N) (by omega)
            have hshift : Tendsto (fun n : ℕ => n + N) atTop atTop := by
              apply tendsto_atTop.mpr
              intro b
              exact eventually_atTop.mpr ⟨b, by intro n hn; omega⟩
            have ht : Tendsto t atTop (𝓝 0) := ((tendsto_nhdsWithin_iff.mp hs).1).comp hshift
            have hFa : Tendsto (fun n => (famModel θ σ (t n)).condReward r a + a - p) atTop (𝓝 0) := by
              have hh := ((hcondContinuousSmallNoise θ σ p hσ r hr hkr.continuous t
                (fun _ => a) htDom ht a tendsto_const_nhds).add_const a).sub_const p
              simpa only [hroot, sub_self] using hh
            have hcLim : Tendsto (fun n => c (t n)) atTop (𝓝 a) := by
              apply tendsto_iff_norm_sub_tendsto_zero.mpr
              apply squeeze_zero (fun n => norm_nonneg _) _
                (by simpa using hFa.norm.div_const (1 - (k : ℝ)))
              intro n
              change |c (t n) - a| ≤ |(famModel θ σ (t n)).condReward r a + a - p| / (1 - (k : ℝ))
              rw [le_div_iff₀ (sub_pos.mpr hk)]
              have hcb := (hcutoffBounds _ p r (c (t n)) (hc (t n) (htDom n)).1).2.2
              rcases le_total (c (t n)) a with hca | hac
              · have hh := (hc (t n) (htDom n)).2 (c (t n)) a hca
                rw [abs_of_nonpos (sub_nonpos.mpr hca)]
                have hab := le_abs_self ((famModel θ σ (t n)).condReward r a + a - p)
                nlinarith
              · have hh := (hc (t n) (htDom n)).2 a (c (t n)) hac
                rw [abs_of_nonneg (sub_nonneg.mpr hac)]
                have hab := neg_le_abs ((famModel θ σ (t n)).condReward r a + a - p)
                nlinarith
            refine ⟨fun n => n + N, ?_⟩
            exact hprofitContinuousSmallNoise θ σ p hσ r hr hkr.continuous t
              (fun n => c (t n)) htDom ht a hcLim
          have hIdealBetter : ∀ (θ σ p : ℝ), 0 < σ → 0 < p →
              ∃ (k : NNReal) (r : ℝ → ℝ), (k : ℝ) < 1 ∧ IsAdmissibleReward p r ∧
                LipschitzWith k r ∧ r (p / 2) + p / 2 = p ∧
                p * stdNormalCDF ((θ - p) / σ) <
                  ∫ v, (p - r v) * (if p / 2 < v then (1 : ℝ) else 0)
                    ∂gaussianReal θ (σ ^ 2).toNNReal := by
            intro θ σ p hσ hp
            have hTail := hgaussTail θ σ p hσ
            classical
            let μ : Measure ℝ := gaussianReal θ (σ ^ 2).toNNReal
            have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
            let a : ℝ := p / 2
            let q : ℝ → ℝ → ℝ := fun k v => max 0 (min p (k * v + (1-k) * a))
            have hqBounds : ∀ k v, 0 ≤ q k v ∧ q k v ≤ p := by
              intro k v
              exact ⟨le_max_left _ _, max_le hp.le (min_le_left _ _)⟩
            have hqMeas : ∀ k, Measurable (q k) := by intro k; dsimp [q]; fun_prop
            have hqInt : ∀ k, Integrable (fun v => q k v * (if a < v then (1 : ℝ) else 0)) μ := by
              intro k
              apply (integrable_const p).mono'
              · exact ((hqMeas k).mul (measurable_const.ite measurableSet_Ioi measurable_const)).aestronglyMeasurable
              · exact ae_of_all _ fun v => by
                  split_ifs <;> simp only [mul_one, mul_zero, norm_zero]
                  · rw [Real.norm_eq_abs, abs_of_nonneg (hqBounds k v).1]
                    exact (hqBounds k v).2
                  · exact hp.le
            have hRInt : Integrable (fun v : ℝ => p * (if p < v then (1 : ℝ) else 0)) μ := by
              apply ((integrable_const p : Integrable (fun _ : ℝ => p) μ).indicator (s := Set.Ioi p) measurableSet_Ioi).congr
              exact ae_of_all _ fun v => by simp [Set.indicator_apply, mul_ite]
            let D : ℝ → ℝ := fun v => q 1 v * (if a < v then 1 else 0) - p * (if p < v then 1 else 0)
            have hDInt : Integrable D μ := (hqInt 1).sub hRInt
            have hDNonneg : ∀ v, 0 ≤ D v := by
              intro v
              dsimp [D]
              by_cases hpv : p < v
              · have hav : a < v := by dsimp [a]; linarith
                simp only [q, one_mul, sub_self, zero_mul, add_zero,
                  min_eq_left hpv.le, max_eq_right hp.le, if_pos hpv, if_pos hav, mul_one, sub_self, le_refl]
              · rw [if_neg hpv, mul_zero, sub_zero]
                split_ifs <;> simp only [mul_one, mul_zero, (hqBounds 1 v).1, le_refl]
            have hSupport : Set.Ioo a p ⊆ Function.support D := by
              intro v hv
              have hvp : v ≤ p := hv.2.le
              have hv0 : 0 < v := by dsimp [a] at hv; linarith [hv.1]
              change D v ≠ 0
              dsimp [D, q]
              simp only [one_mul, sub_self, zero_mul, add_zero, min_eq_right hvp,
                max_eq_right hv0.le, if_pos hv.1, if_neg (not_lt_of_ge hvp), mul_one, mul_zero, sub_zero]
              exact hv0.ne'
            have hMass : 0 < μ (Set.Ioo a p) := by
              have hac : volume ≪ μ := gaussianReal_absolutelyContinuous' θ
                (ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)))
              apply pos_iff_ne_zero.mpr
              intro hz
              have hv := hac hz
              have hap : 0 < p - a := by dsimp [a]; linarith
              simpa only [Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le.mpr hap] using hv
            have hDpos : 0 < ∫ v, D v ∂μ := by
              rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hDNonneg) hDInt]
              exact hMass.trans_le (measure_mono hSupport)
            have hJ1 : p * stdNormalCDF ((θ - p) / σ) <
                ∫ v, q 1 v * (if a < v then (1 : ℝ) else 0) ∂μ := by
              have heq : (∫ v, D v ∂μ) = (∫ v, q 1 v * (if a < v then (1 : ℝ) else 0) ∂μ) -
                  p * stdNormalCDF ((θ - p) / σ) := by
                rw [integral_sub (hqInt 1) hRInt, integral_const_mul, hTail]
              linarith
            let kn : ℕ → ℝ := fun n => 1 - ((n : ℝ) + 2)⁻¹
            have hkn : Tendsto kn atTop (𝓝 1) := by
              have ht : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
                tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
              simpa only [sub_zero, kn, Function.comp_def] using (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp ht))
            have hkBounds : ∀ n, 0 ≤ kn n ∧ kn n < 1 := by
              intro n
              have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
              have hpos : 0 < (n : ℝ) + 2 := by linarith
              have hinv : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr hpos
              have hle : ((n : ℝ) + 2)⁻¹ ≤ 1 := by
                rw [inv_le_one₀ hpos]
                linarith
              dsimp [kn]
              constructor <;> linarith
            have hJLim : Tendsto (fun n => ∫ v, q (kn n) v * (if a < v then (1 : ℝ) else 0) ∂μ) atTop
                (𝓝 (∫ v, q 1 v * (if a < v then (1 : ℝ) else 0) ∂μ)) := by
              apply tendsto_integral_of_dominated_convergence (fun _ => p)
              · intro n
                exact ((hqMeas (kn n)).mul (measurable_const.ite measurableSet_Ioi measurable_const)).aestronglyMeasurable
              · exact integrable_const _
              · intro n
                exact ae_of_all _ fun v => by
                  split_ifs <;> simp only [mul_one, mul_zero, norm_zero]
                  · rw [Real.norm_eq_abs, abs_of_nonneg (hqBounds (kn n) v).1]
                    exact (hqBounds (kn n) v).2
                  · exact hp.le
              · exact ae_of_all _ fun v => by
                  have hc : Continuous (fun k : ℝ => q k v) := by dsimp [q]; fun_prop
                  exact ((hc.tendsto 1).comp hkn).mul_const _
            obtain ⟨N, hN⟩ := eventually_atTop.mp (hJLim.eventually_const_lt hJ1)
            let k : NNReal := (kn N).toNNReal
            let r : ℝ → ℝ := fun v => p - q (kn N) v
            have hkc : (k : ℝ) = kn N := by
              simp only [k, Real.toNNReal_of_nonneg (hkBounds N).1, NNReal.coe_mk]
            have hqLip : LipschitzWith k (q (kn N)) := by
              have haff : LipschitzWith k (fun v : ℝ => kn N * v + (1 - kn N) * a) := by
                apply LipschitzWith.of_dist_le_mul
                intro x y
                rw [Real.dist_eq, Real.dist_eq, show (kn N * x + (1-kn N) * a) - (kn N * y + (1-kn N) * a) = kn N * (x-y) by ring,
                  abs_mul, abs_of_nonneg (hkBounds N).1, hkc]
              simpa only [max_eq_right (show (0 : NNReal) ≤ k from zero_le), q] using (LipschitzWith.const (0 : ℝ)).max
                ((LipschitzWith.const p).min haff)
            refine ⟨k, r, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hkc]; exact (hkBounds N).2
            · refine ⟨measurable_const.sub (hqMeas _), fun v => ?_⟩
              exact ⟨sub_nonneg.mpr (hqBounds (kn N) v).2, by linarith [(hqBounds (kn N) v).1]⟩
            · simpa only [zero_add] using (LipschitzWith.const p).sub hqLip
            · have ha0 : 0 ≤ a := by dsimp [a]; linarith
              have hap : a ≤ p := by dsimp [a]; linarith
              have hq : q (kn N) a = a := by
                dsimp [q]
                rw [show kn N * a + (1-kn N) * a = a by ring,
                  min_eq_right hap, max_eq_right ha0]
              change p - q (kn N) a + a = p
              rw [hq]
              ring
            · simpa only [r, sub_sub_cancel] using hN N le_rfl
          have hUniformGap : ∀ θ σ p : ℝ, 0 < σ → 0 < p →
              ∃ ε > 0, ∃ δ > 0, ∀ s ∈ Set.Ioo 0 σ, s < δ → ∀ r c,
                IsOptimal3 (famModel θ σ s) p r c →
                p * stdNormalCDF ((θ - p) / σ) + ε ≤ (famModel θ σ s).expectedProfit p r c := by
            intro θ σ p hσ hp
            obtain ⟨k, r, hk, hr, hkr, hroot, hbetter⟩ := hIdealBetter θ σ p hσ hp
            obtain ⟨c, hc, hlim⟩ := hcontinuousCandidateLimit θ σ p hσ hp.le k r (p / 2) hk hr hkr hroot
            let L : ℝ := ∫ v, (p - r v) * (if p / 2 < v then (1 : ℝ) else 0)
              ∂gaussianReal θ (σ ^ 2).toNNReal
            let B : ℝ := p * stdNormalCDF ((θ - p) / σ)
            let ε : ℝ := (L - B) / 2
            have hε : 0 < ε := by dsimp [ε, L, B]; linarith
            have hBL : B + ε < L := by dsimp [ε, L, B]; linarith
            have he : ∀ᶠ s in 𝓝[>] (0 : ℝ),
                B + ε < (famModel θ σ s).expectedProfit p r (c s) := hlim.eventually_const_lt hBL
            obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
            refine ⟨ε, hε, δ, hδ, ?_⟩
            intro s hs hsδ r' c' ho
            exact (hδs ⟨hs.1, hsδ⟩).le.trans (ho.2 r (c s) (hc s hs))
          have hNoFixedOptimal : ∀ θ σ p : ℝ, 0 < σ → 0 < p → ∀ l : ℕ,
              ∃ δ > 0, ∀ s ∈ Set.Ioo 0 σ, s < δ → ∀ r c,
                IsOptimal3 (famModel θ σ s) p r c → ¬IsFullRefundPolicy p l r := by
            intro θ σ p hσ hp l
            obtain ⟨ε, hε, δ, hδ, hgap⟩ := hUniformGap θ σ p hσ hp
            have hlim := hfixedLimit θ σ p hσ hp.le l
            have he : ∀ᶠ s in 𝓝[>] (0 : ℝ), optValueRefund (famModel θ σ s) p l <
                p * stdNormalCDF ((θ - p) / σ) + ε := hlim.eventually_lt_const (by linarith)
            obtain ⟨δ', hδ', hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
            refine ⟨min δ δ', lt_min hδ hδ', ?_⟩
            intro s hs hsδ r c ho hr
            have hlow := hgap s hs (lt_of_lt_of_le hsδ (min_le_left _ _)) r c ho
            have hup := hh ⟨hs.1, lt_of_lt_of_le hsδ (min_le_right _ _)⟩
            have hv : optValueRefund (famModel θ σ s) p l = (famModel θ σ s).expectedProfit p r c :=
              hoptimalRefundValue _ p l r c ⟨ho.1, hr, fun r' c' hf _ => ho.2 r' c' hf⟩
            change optValueRefund (famModel θ σ s) p l < p * stdNormalCDF ((θ - p) / σ) + ε at hup
            rw [hv] at hup
            linarith
          have hintervalLocal : ∀ (a b : EReal) (v y δ : ℝ), 0 ≤ δ →
              δ < |v - a.toReal| → δ < |v - b.toReal| → |y-v| ≤ δ →
              ((a ≤ (v : EReal) ∧ (v : EReal) ≤ b) ↔ (a ≤ (y : EReal) ∧ (y : EReal) ≤ b)) := by
            intro a b v y δ hδ ha hb hy
            have hLow : ∀ t : ℝ, δ < |v-t| → (t ≤ v ↔ t ≤ y) := by
              intro t ht
              have hnear := abs_le.mp hy
              rcases le_total v t with hvt | htv
              · rw [abs_of_nonpos (sub_nonpos.mpr hvt)] at ht
                exact iff_of_false (by intro h; linarith) (by intro h; linarith)
              · rw [abs_of_nonneg (sub_nonneg.mpr htv)] at ht
                exact iff_of_true htv (by linarith)
            have hHigh : ∀ t : ℝ, δ < |v-t| → (v ≤ t ↔ y ≤ t) := by
              intro t ht
              have hnear := abs_le.mp hy
              rcases le_total v t with hvt | htv
              · rw [abs_of_nonpos (sub_nonpos.mpr hvt)] at ht
                exact iff_of_true hvt (by linarith)
              · rw [abs_of_nonneg (sub_nonneg.mpr htv)] at ht
                exact iff_of_false (by intro h; linarith) (by intro h; linarith)
            have hla : a ≤ (v : EReal) ↔ a ≤ (y : EReal) := by
              induction a using EReal.rec with
              | bot => simp
              | top => simp
              | coe a => exact_mod_cast hLow a ha
            have hhb : (v : EReal) ≤ b ↔ (y : EReal) ≤ b := by
              induction b using EReal.rec with
              | bot => simp
              | top => simp
              | coe b => exact_mod_cast hHigh b hb
            exact and_congr hla hhb
          have hGaussianOutsideBound : ∀ (v b δ p : ℝ), 0 ≤ b → 0 < δ → ∀ r : ℝ → ℝ,
              IsAdmissibleReward p r →
              (∀ᵐ y : ℝ ∂gaussianReal v b.toNNReal, |y-v| ≤ δ → r y = 0) →
              (∫ y, r y ∂gaussianReal v b.toNNReal) ≤ p * b / δ ^ 2 := by
            intro v b δ p hb hδ r hr hz
            let μ := gaussianReal v b.toNNReal
            have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
            have hp : 0 ≤ p := (hr.2 0).1.trans (hr.2 0).2
            have hi : Integrable r μ := by
              apply (integrable_const p).mono' hr.1.aestronglyMeasurable
              exact ae_of_all _ fun y => by
                rw [Real.norm_eq_abs, abs_of_nonneg (hr.2 y).1]
                exact (hr.2 y).2
            have hi2 : Integrable (fun y : ℝ => (y-v)^2) μ := by
              exact ((memLp_id_gaussianReal' 2 (by norm_num)).sub (memLp_const v)).integrable_sq
            have hm : (∫ y : ℝ, (y-v)^2 ∂μ) = b := by
              have hv := (variance_fun_id_gaussianReal (μ := v) (v := b.toNNReal))
              rw [variance_eq_integral (X := fun y : ℝ => y) (measurable_id.aemeasurable), integral_id_gaussianReal] at hv
              simpa only [μ, Real.toNNReal_of_nonneg hb, NNReal.coe_mk] using hv
            calc
              (∫ y, r y ∂μ) ≤ ∫ y, (p / δ ^ 2) * (y-v)^2 ∂μ := by
                apply integral_mono_ae hi (hi2.const_mul _)
                filter_upwards [hz] with y hy
                by_cases hnear : |y-v| ≤ δ
                · rw [hy hnear]
                  positivity
                · have hsq : δ ^ 2 ≤ (y-v)^2 := by
                    have hh : δ ≤ |y-v| := le_of_not_ge hnear
                    nlinarith [sq_abs (y-v)]
                  calc r y ≤ p := (hr.2 y).2
                       _ ≤ p * (y-v)^2 / δ^2 := by
                         rw [le_div_iff₀ (sq_pos_of_pos hδ)]
                         exact mul_le_mul_of_nonneg_left hsq hp
                       _ = _ := by ring
              _ = p * b / δ^2 := by rw [integral_const_mul, hm]; ring
          have hEndpointVolume : ∀ (l : ℕ) (wL wH : Fin l → EReal) (δ : ℝ), 0 ≤ δ →
              volume {v : ℝ | ∃ j : Fin l, |v - (wL j).toReal| ≤ δ ∨ |v - (wH j).toReal| ≤ δ} ≤
                (l : ENNReal) * ENNReal.ofReal (4 * δ) := by
            intro l wL wH δ hδ
            classical
            let B : Fin l → Set ℝ := fun j => Set.Icc ((wL j).toReal - δ) ((wL j).toReal + δ) ∪
              Set.Icc ((wH j).toReal - δ) ((wH j).toReal + δ)
            have heq : {v : ℝ | ∃ j : Fin l, |v - (wL j).toReal| ≤ δ ∨ |v - (wH j).toReal| ≤ δ} = ⋃ j, B j := by
              ext v
              simp only [Set.mem_setOf_eq, Set.mem_iUnion, B, Set.mem_union, Set.mem_Icc]
              apply exists_congr
              intro j
              constructor
              · rintro (h | h)
                · exact Or.inl ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
                · exact Or.inr ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
              · rintro (h | h)
                · exact Or.inl (abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩)
                · exact Or.inr (abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩)
            rw [heq]
            calc
              volume (⋃ j, B j) ≤ ∑ j, volume (B j) := measure_iUnion_fintype_le _ _
              _ ≤ ∑ _j : Fin l, ENNReal.ofReal (4 * δ) := by
                apply Finset.sum_le_sum
                intro j hj
                dsimp [B]
                calc volume (_ ∪ _) ≤ volume _ + volume _ := measure_union_le _ _
                     _ = ENNReal.ofReal (4 * δ) := by
                       rw [Real.volume_Icc, Real.volume_Icc]
                       simp only [show (wL j).toReal + δ - ((wL j).toReal - δ) = 2 * δ by ring,
                         show (wH j).toReal + δ - ((wH j).toReal - δ) = 2 * δ by ring]
                       rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 2 * δ) (by positivity : 0 ≤ 2 * δ)]
                       congr 1
                       ring
              _ = (l : ENNReal) * ENNReal.ofReal (4 * δ) := by simp
          have hStdDom : gaussianReal 0 1 ≤ volume := by
            rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0)]
            have hle : ∀ᵐ x : ℝ ∂volume, gaussianPDF 0 1 x ≤ (1 : ENNReal) := by
              apply ae_of_all
              intro x
              have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
              have hs1 : 1 ≤ Real.sqrt (2 * Real.pi) := by
                have hh := Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)
                nlinarith [Real.pi_gt_three, Real.sqrt_nonneg (2 * Real.pi)]
              have hconst : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := (inv_le_one₀ hs).mpr hs1
              have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 := by
                rw [Real.exp_le_one_iff]
                nlinarith [sq_nonneg x]
              have hpdf : gaussianPDFReal 0 1 x ≤ 1 := by
                simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
                exact (mul_le_mul hconst hexp (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
              rw [gaussianPDF_def]
              exact ENNReal.ofReal_le_one.mpr hpdf
            calc volume.withDensity (gaussianPDF 0 1) ≤ volume.withDensity (fun _ : ℝ => (1 : ENNReal)) := withDensity_mono hle
                 _ = volume := withDensity_one
          have hpolicyLocal : ∀ (p : ℝ) (l : ℕ) (wL wH : Fin l → EReal) (v y δ : ℝ),
              0 ≤ δ → (∀ j, δ < |v - (wL j).toReal| ∧ δ < |v - (wH j).toReal|) →
              |y-v| ≤ δ → policy p l wL wH y = policy p l wL wH v := by
            intro p l wL wH v y δ hδ hfar hy
            dsimp [policy]
            congr 1
            apply Finset.sum_congr rfl
            intro j hj
            have hh := hintervalLocal (wL j) (wH j) v y δ hδ (hfar j).1 (hfar j).2 hy
            simp only [intervalReward, hh]
          have hpolicyBinary : ∀ (p : ℝ), 0 < p → ∀ (l : ℕ) (wL wH : Fin l → EReal) (v : ℝ),
              policy p l wL wH v ≤ p → policy p l wL wH v = 0 ∨ policy p l wL wH v = p := by
            intro p hp l wL wH v hle
            by_cases hz : policy p l wL wH v = 0
            · exact Or.inl hz
            · right
              have hex : ∃ j : Fin l, intervalReward (wL j) (wH j) v = 1 := by
                by_contra hno
                apply hz
                dsimp [policy]
                rw [Finset.sum_eq_zero (fun j hj => ?_), mul_zero]
                dsimp [intervalReward]
                split_ifs with hmem
                · exact False.elim (hno ⟨j, by simp [intervalReward, hmem]⟩)
                · rfl
              rcases hex with ⟨j, hj⟩
              have hsum : (1 : ℝ) ≤ ∑ k : Fin l, intervalReward (wL k) (wH k) v := by
                rw [← hj]
                apply Finset.single_le_sum (s := Finset.univ) (f := fun k : Fin l => intervalReward (wL k) (wH k) v)
                · intro k hk
                  dsimp [intervalReward]
                  split_ifs <;> norm_num
                · exact Finset.mem_univ j
              apply le_antisymm hle
              simpa only [mul_one, policy] using mul_le_mul_of_nonneg_left hsum hp.le
          have hEndpointEstimate : ∀ (M : Model), M.Valid → ∀ (p : ℝ) (r : ℝ → ℝ),
              IsAdmissibleReward p r → ∀ (l : ℕ) (wL wH : Fin l → EReal),
              r =ᵐ[volume] policy p l wL wH → ∀ (x v δ : ℝ), 0 < δ → M.postMean x = v →
              (∀ j, δ < |v - (wL j).toReal| ∧ δ < |v - (wH j).toReal|) →
              policy p l wL wH v = 0 → M.condReward r x ≤ p * M.σv2 / δ ^ 2 := by
            intro M hM p r hr l wL wH heq x v δ hδ hmean hfar hzero
            change (∫ y, r y ∂gaussianReal (M.postMean x) M.σv2.toNNReal) ≤ _
            rw [hmean]
            apply hGaussianOutsideBound v M.σv2 δ p (hvariancePos M hM).le hδ r hr
            have hAC : gaussianReal v M.σv2.toNNReal ≪ volume :=
              gaussianReal_absolutelyContinuous v (ne_of_gt (Real.toNNReal_pos.mpr (hvariancePos M hM)))
            filter_upwards [hAC.ae_eq heq] with y hy
            intro hnear
            rw [hy, hpolicyLocal p l wL wH v y δ hδ.le hfar hnear, hzero]
          have hEndpointProb : ∀ (l : ℕ) (wL wH : Fin l → EReal) (δ : ℝ), 0 ≤ δ →
              (gaussianReal 0 1).real {v : ℝ | ∃ j : Fin l, |v - (wL j).toReal| ≤ δ ∨
                |v - (wH j).toReal| ≤ δ} ≤ 4 * (l : ℝ) * δ := by
            intro l wL wH δ hδ
            have hb := (Measure.le_iff'.mp hStdDom _).trans (hEndpointVolume l wL wH δ hδ)
            have heq : (l : ENNReal) * ENNReal.ofReal (4 * δ) = ENNReal.ofReal (4 * (l : ℝ) * δ) := by
              rw [show 4 * (l : ℝ) * δ = (l : ℝ) * (4 * δ) by ring,
                ENNReal.ofReal_mul (Nat.cast_nonneg l), ENNReal.ofReal_natCast]
            rw [heq] at hb
            have ht := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hb
            simpa only [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * (l : ℝ) * δ)] using ht
          have hEndpointAE : ∀ (θ σ : ℝ), 0 < σ → ∀ (sd d : ℕ → ℝ) (l : ℕ → ℕ),
              (∀ n, 0 < sd n) → (∀ n, 0 < d n) → Tendsto sd atTop (𝓝 σ) →
              Tendsto (fun n => (l n : ℝ) * d n) atTop (𝓝 0) →
              ∀ (wL wH : (n : ℕ) → Fin (l n) → EReal),
              ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z : ℝ ∂gaussianReal 0 1,
                ∀ᶠ n in atTop, ∀ j : Fin (l (φ n)),
                  d (φ n) < |sd (φ n) * z + θ - (wL (φ n) j).toReal| ∧
                  d (φ n) < |sd (φ n) * z + θ - (wH (φ n) j).toReal| := by
            intro θ σ hσ sd d l hsd hd hsdl hld wL wH
            clear hpdf hpdfInt hpdfPos hcdfIntegral hcdfBounds hcdfPos hcdfEq hcdfMeas hcdfCont hgaussCDF hconvCDF hpricePos hzeroFeasible hzeroRefund hrewardInt hrewardBounds hcutoffBounds hvariancePos hposteriorAC hpriorAC hprofitInt hprofitBounds hsigmaPos hsigmaSq hsalesMean hbaseline hfamily hvalueBounds hoptimalRefundValue hintervalMeas hendpoint hintervalLimit hpolicyMeas hpolicyBound hpolicyPointwiseLimit hpolicyIntegralLimit hpolicyProfitLimit hintervalContAt hpolicyContAt hpolicyCondCont hcondCongr hprofitCongr hpolicyRepresent hpolicyOfRepresent hfixedExist hgaussMap hgaussIntegral hleEventually hintervalMovingLimit hpolicyMovingLimit hfamilyStats hcondSmallNoise hcdfTop hcdfBot hcdfScale hgaussTail hprofitSmallNoise hfixedLimit hweakCompact hLpBoxCompact hgaussRatioBound hvarianceLess hkernelMemLp hcdfLip hkernelIntegral hrewardMemLp hcondInner hsalesMemLp hsalesL2Cont hcondBoundedCont hweakEvalJoint hprofitInner hgaussMeanAnalytic hcondAnalytic hfiniteZeros hfiniteActive hcondLip hrootFeasible hcondContinuousSmallNoise hprofitContinuousSmallNoise hcontinuousCandidateLimit hIdealBetter hUniformGap hNoFixedOptimal hintervalLocal hGaussianOutsideBound hEndpointVolume hStdDom hpolicyLocal hpolicyBinary hEndpointEstimate
            let L : (n : ℕ) → Fin (l n) → EReal := fun n j =>
              (((wL n j).toReal - θ) / sd n : ℝ)
            let H : (n : ℕ) → Fin (l n) → EReal := fun n j =>
              (((wH n j).toReal - θ) / sd n : ℝ)
            let B : ℕ → Set ℝ := fun n => {z | ∃ j : Fin (l n),
              |z - (L n j).toReal| ≤ d n / sd n ∨ |z - (H n j).toReal| ≤ d n / sd n}
            have hbound : ∀ n, (gaussianReal 0 1).real (B n) ≤ 4 * ((l n : ℝ) * d n) / sd n := by
              intro n
              convert hEndpointProb (l n) (L n) (H n) (d n / sd n)
                (div_nonneg (hd n).le (hsd n).le) using 1 <;> ring
            have hmeasure : Tendsto (fun n => (gaussianReal 0 1).real (B n)) atTop (𝓝 0) := by
              apply squeeze_zero (fun n => measureReal_nonneg) hbound
              simpa only [mul_zero, zero_div, Pi.div_def] using (hld.const_mul 4).div hsdl hσ.ne'
            have hInMeasure : TendstoInMeasure (gaussianReal 0 1)
                (fun n => (B n).indicator (fun _ : ℝ => (1 : ℝ))) atTop (fun _ => 0) := by
              rw [tendstoInMeasure_iff_measureReal_norm]
              intro ε hε
              apply squeeze_zero (fun n => measureReal_nonneg) _ hmeasure
              intro n
              refine measureReal_mono ?_ (by finiteness)
              intro z hz
              by_contra hnot
              change ε ≤ ‖(B n).indicator (fun _ : ℝ => (1 : ℝ)) z - 0‖ at hz
              simp only [Set.indicator_of_notMem hnot, sub_zero, norm_zero] at hz
              linarith
            obtain ⟨φ, hφ, hφlim⟩ := hInMeasure.exists_seq_tendsto_ae
            refine ⟨φ, hφ, ?_⟩
            filter_upwards [hφlim] with z hz
            have he : ∀ᶠ n in atTop, z ∉ B (φ n) := by
              filter_upwards [hz.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
              intro hmem
              simp only [Set.indicator_of_mem hmem] at hn
              norm_num at hn
            filter_upwards [he] with n hn
            intro j
            have hfar : d (φ n) / sd (φ n) < |z - (L (φ n) j).toReal| ∧
                d (φ n) / sd (φ n) < |z - (H (φ n) j).toReal| := by
              constructor <;> apply lt_of_not_ge <;> intro hh
              · exact hn ⟨j, Or.inl hh⟩
              · exact hn ⟨j, Or.inr hh⟩
            have hmul : ∀ e : ℝ, |sd (φ n) * z + θ - e| =
                sd (φ n) * |z - (e-θ)/sd (φ n)| := by
              intro e
              calc |sd (φ n) * z + θ - e| = |sd (φ n) * (z - (e-θ)/sd (φ n))| := by
                     congr 1
                     field_simp [(hsd (φ n)).ne']
                     ring
                   _ = _ := by rw [abs_mul, abs_of_pos (hsd (φ n))]
            simp only [L, H, EReal.toReal_coe] at hfar
            constructor
            · rw [hmul]
              exact (div_lt_iff₀ (hsd (φ n))).mp hfar.1 |>.trans_eq (mul_comm _ _)
            · rw [hmul]
              exact (div_lt_iff₀ (hsd (φ n))).mp hfar.2 |>.trans_eq (mul_comm _ _)
          have hRadius : ∀ (s : ℝ), 0 < s → ∀ l : ℕ,
              0 < Real.sqrt (s / ((l : ℝ) + 1)) ∧
              (l : ℝ) * Real.sqrt (s / ((l : ℝ) + 1)) ≤ Real.sqrt ((l : ℝ) * s) ∧
              ∀ b : ℝ, b ≤ s ^ 2 → b / (Real.sqrt (s / ((l : ℝ) + 1))) ^ 2 ≤ (l : ℝ) * s + s := by
            intro s hs l
            let d := Real.sqrt (s / ((l : ℝ) + 1))
            have hl : 0 ≤ (l : ℝ) := Nat.cast_nonneg l
            have hl1 : 0 < (l : ℝ) + 1 := by positivity
            have hd : 0 < d := Real.sqrt_pos.mpr (div_pos hs hl1)
            have hd2 : d ^ 2 = s / ((l : ℝ) + 1) := Real.sq_sqrt (by positivity)
            have heq : d ^ 2 * ((l : ℝ) + 1) = s := by rw [hd2]; field_simp
            refine ⟨hd, ?_, ?_⟩
            · apply (Real.le_sqrt (mul_nonneg hl hd.le) (mul_nonneg hl hs.le)).mpr
              have heq' := congrArg (fun x : ℝ => (l : ℝ) * x) heq
              nlinarith [mul_nonneg hl (sq_nonneg d)]
            · intro b hb
              change b / d ^ 2 ≤ (l : ℝ) * s + s
              rw [div_le_iff₀ (sq_pos_of_pos hd)]
              have heq' := congrArg (fun x : ℝ => s * x) heq
              nlinarith
          have hLSBound : ∀ (θ σ p ε : ℝ), 0 < σ → 0 < p → 0 < ε →
              ∀ (s c : ℕ → ℝ) (l : ℕ → ℕ) (r : ℕ → ℝ → ℝ) (c₀ : ℝ),
              (∀ n, s n ∈ Set.Ioo 0 σ) → Tendsto s atTop (𝓝 0) →
              Tendsto (fun n => (l n : ℝ) * s n) atTop (𝓝 0) → Tendsto c atTop (𝓝 c₀) →
              (∀ n, Feasible3 (famModel θ σ (s n)) p (r n) (c n)) →
              (∀ n, IsFullRefundPolicy p (l n) (r n)) →
              (∀ n, p * stdNormalCDF ((θ-p)/σ) + ε ≤
                (famModel θ σ (s n)).expectedProfit p (r n) (c n)) → False := by
            intro θ σ p ε hσ hp hε s c l r c₀ hs hslim hls hc hf hrepr hgap
            clear hpdf hpdfInt hpdfPos hcdfIntegral hcdfPos hcdfEq hcdfCont hgaussCDF hconvCDF hpricePos hzeroFeasible hzeroRefund hrewardInt hrewardBounds hcutoffBounds hvariancePos hposteriorAC hprofitInt hprofitBounds hsigmaPos hsigmaSq hsalesMean hbaseline hvalueBounds hoptimalRefundValue hintervalMeas hendpoint hintervalLimit hpolicyMeas hpolicyBound hpolicyPointwiseLimit hpolicyIntegralLimit hpolicyProfitLimit hintervalContAt hpolicyContAt hpolicyCondCont hcondCongr hprofitCongr hpolicyRepresent hfixedExist hleEventually hintervalMovingLimit hpolicyMovingLimit hcondSmallNoise hcdfTop hcdfBot hprofitSmallNoise hfixedLimit hweakCompact hLpBoxCompact hgaussRatioBound hvarianceLess hkernelMemLp hcdfLip hkernelIntegral hrewardMemLp hcondInner hsalesMemLp hsalesL2Cont hcondBoundedCont hweakEvalJoint hprofitInner hgaussMeanAnalytic hcondAnalytic hfiniteZeros hfiniteActive hcondLip hrootFeasible hcondContinuousSmallNoise hprofitContinuousSmallNoise hcontinuousCandidateLimit hIdealBetter hUniformGap hNoFixedOptimal hintervalLocal hGaussianOutsideBound hEndpointVolume hStdDom hpolicyLocal hEndpointProb
            choose wL wH hw using fun n => hpolicyOfRepresent p (l n) (r n) (hrepr n)
            let sd : ℕ → ℝ := fun n => (famModel θ σ (s n)).σθ
            let d : ℕ → ℝ := fun n => Real.sqrt (s n / ((l n : ℝ) + 1))
            have hsd : ∀ n, 0 < sd n := fun n => (hfamily θ σ (s n) hσ (hs n)).1.σθ_pos
            have hd : ∀ n, 0 < d n := fun n => (hRadius (s n) (hs n).1 (l n)).1
            have hstats := hfamilyStats θ σ hσ s hslim
            have hld : Tendsto (fun n => (l n : ℝ) * d n) atTop (𝓝 0) := by
              apply squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg _) (hd n).le)
                (fun n => (hRadius (s n) (hs n).1 (l n)).2.1)
              simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hls
            have hE : Tendsto (fun n => p * ((l n : ℝ) * s n + s n)) atTop (𝓝 0) := by
              simpa only [add_zero, mul_zero] using (hls.add hslim).const_mul p
            obtain ⟨φ, hφ, hfar⟩ := hEndpointAE θ σ hσ sd d l hsd hd hstats.1 hld wL wH
            have hrEq : ∀ᵐ z : ℝ ∂gaussianReal 0 1, ∀ n,
                r n (sd n * z + θ) = policy p (l n) (wL n) (wH n) (sd n * z + θ) := by
              rw [ae_all_iff]
              intro n
              apply ae_of_ae_map (μ := gaussianReal 0 1) (f := fun z : ℝ => sd n * z + θ)
                (p := fun v => r n v = policy p (l n) (wL n) (wH n) v) (by fun_prop)
              rw [hgaussMap]
              exact (hpriorAC _ (hfamily θ σ (s n) hσ (hs n)).1).ae_eq (hw n)
            let F : ℕ → ℝ → ℝ := fun n z => (p - r n (sd n * z + θ)) *
              stdNormalCDF ((sd n * z + θ - c n) / s n)
            have hFMeas : ∀ n, Measurable (F n) := by
              intro n
              exact ((measurable_const.sub ((hf n).1.1.comp
                ((measurable_const.mul measurable_id).add_const θ))).mul
                (hcdfMeas.comp ((((measurable_const.mul measurable_id).add_const θ).sub_const (c n)).div_const (s n))))
            have hFBounds : ∀ n z, 0 ≤ F n z ∧ F n z ≤ p := by
              intro n z
              have hrb := (hf n).1.2 (sd n * z + θ)
              have hrlo := hrb.1
              have hrhi := hrb.2
              have hcb := hcdfBounds ((sd n * z + θ - c n) / s n)
              constructor
              · exact mul_nonneg (by linarith) hcb.1
              · calc F n z ≤ (p - r n (sd n * z + θ)) * 1 :=
                      mul_le_mul_of_nonneg_left hcb.2 (by linarith)
                     _ ≤ p := by linarith
            have hFInt : ∀ n, Integrable (F n) (gaussianReal 0 1) := by
              intro n
              apply (integrable_const p).mono' (hFMeas n).aestronglyMeasurable
              exact ae_of_all _ fun z => by
                rw [Real.norm_eq_abs, abs_of_nonneg (hFBounds n z).1]
                exact (hFBounds n z).2
            let G : ℕ → ℝ → ℝ := fun n z => F n z * (if σ * z + θ ≤ p then 1 else 0)
            have hGMeas : ∀ n, Measurable (G n) := by
              intro n
              exact (hFMeas n).mul (measurable_const.ite
                (measurableSet_le ((measurable_const.mul measurable_id).add_const θ) measurable_const) measurable_const)
            have hGBounds : ∀ n z, 0 ≤ G n z ∧ G n z ≤ p := by
              intro n z
              dsimp [G]
              split_ifs <;> simp only [mul_one, mul_zero]
              · exact hFBounds n z
              · exact ⟨le_rfl, hp.le⟩
            have hGInt : ∀ n, Integrable (G n) (gaussianReal 0 1) := by
              intro n
              apply (integrable_const p).mono' (hGMeas n).aestronglyMeasurable
              exact ae_of_all _ fun z => by
                rw [Real.norm_eq_abs, abs_of_nonneg (hGBounds n z).1]
                exact (hGBounds n z).2
            have hgood : ∀ᵐ z : ℝ ∂gaussianReal 0 1, σ*z+θ ≠ c₀ ∧ σ*z+θ ≠ p := by
              apply ae_of_ae_map (μ := gaussianReal 0 1) (f := fun z : ℝ => σ*z+θ)
                (p := fun v : ℝ => v ≠ c₀ ∧ v ≠ p) (by fun_prop)
              rw [hgaussMap]
              have hac : gaussianReal θ (σ^2).toNNReal ≪ volume := gaussianReal_absolutelyContinuous θ
                (ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)))
              exact hac.ae_le ((volume.ae_ne c₀).and (volume.ae_ne p))
            have hGlim : ∀ᵐ z : ℝ ∂gaussianReal 0 1,
                Tendsto (fun n => G (φ n) z) atTop (𝓝 0) := by
              filter_upwards [hgood, hrEq, hfar] with z hz heq hzf
              let v₀ := σ*z+θ
              have hY : Tendsto (fun n => sd (φ n)*z+θ) atTop (𝓝 v₀) :=
                ((hstats.1.comp hφ.tendsto_atTop).mul_const z).add_const θ
              have hsf := hslim.comp hφ.tendsto_atTop
              have hcf := hc.comp hφ.tendsto_atTop
              by_cases hvp : v₀ ≤ p
              · have hvplt : v₀ < p := lt_of_le_of_ne hvp hz.2
                have hG : ∀ n, G (φ n) z = F (φ n) z := by
                  intro n
                  change F (φ n) z * (if v₀ ≤ p then 1 else 0) = _
                  rw [if_pos hvp, mul_one]
                simp_rw [hG]
                rcases lt_or_gt_of_ne hz.1 with hvc | hcv
                · have hCDF := hcdfScale (fun n => s (φ n)) (fun n => sd (φ n)*z+θ-c (φ n))
                    (v₀-c₀) (fun n => (hs (φ n)).1) hsf (hY.sub hcf) (sub_ne_zero.mpr hz.1)
                  rw [if_neg (by linarith : ¬0 < v₀-c₀)] at hCDF
                  apply squeeze_zero (fun n => (hFBounds (φ n) z).1) _
                    (by simpa only [mul_zero] using hCDF.const_mul p)
                  intro n
                  exact mul_le_mul_of_nonneg_right (by linarith [(hf (φ n)).1.2 (sd (φ n)*z+θ) |>.1])
                    (hcdfBounds _).1
                · let x : ℕ → ℝ := fun n => (sd (φ n)*z+θ - (1-(famModel θ σ (s (φ n))).tau)*θ) /
                      (famModel θ σ (s (φ n))).tau
                  have hx : Tendsto x atTop (𝓝 v₀) := by
                    have htau := hstats.2.1.comp hφ.tendsto_atTop
                    simpa only [sub_self, zero_mul, sub_zero, div_one, x, Pi.div_def, Function.comp_def] using
                      (hY.sub (((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub htau).mul_const θ)).div htau one_ne_zero
                  have hxp : ∀ᶠ n in atTop, p * ((l (φ n) : ℝ)*s (φ n)+s (φ n)) < p-x n :=
                    (hE.comp hφ.tendsto_atTop).eventually_lt (tendsto_const_nhds.sub hx) (by linarith)
                  have hxc : ∀ᶠ n in atTop, c (φ n) < x n := hcf.eventually_lt hx hcv
                  have hevent : ∀ᶠ n in atTop, F (φ n) z = 0 := by
                    filter_upwards [hzf, hxp, hxc] with n hn hnp hnc
                    have hm := hfamily θ σ (s (φ n)) hσ (hs (φ n))
                    have htau : 0 < (famModel θ σ (s (φ n))).tau := by
                      unfold Model.tau
                      have hth := hm.1.σθ_pos
                      have heps := hm.1.σε_pos
                      positivity
                    have hmean : (famModel θ σ (s (φ n))).postMean (x n) = sd (φ n)*z+θ := by
                      change (famModel θ σ (s (φ n))).tau * x n +
                        (1 - (famModel θ σ (s (φ n))).tau) * θ = _
                      dsimp [x]
                      field_simp [htau.ne']
                      ring
                    have hb : (famModel θ σ (s (φ n))).σv2 ≤ s (φ n)^2 := by
                      unfold Model.σv2
                      have hth := hm.1.σθ_pos
                      have heps := hm.1.σε_pos
                      change s (φ n)^2 * (famModel θ σ (s (φ n))).σθ^2 /
                        (s (φ n)^2 + (famModel θ σ (s (φ n))).σθ^2) ≤ s (φ n)^2
                      rw [div_le_iff₀ (by positivity)]
                      nlinarith [sq_nonneg (s (φ n)^2)]
                    have hbinary := hpolicyBinary p hp (l (φ n)) (wL (φ n)) (wH (φ n))
                      (sd (φ n)*z+θ) (by rw [← heq (φ n)]; exact ((hf (φ n)).1.2 _).2)
                    rcases hbinary with hzero | hfull
                    · have he := hEndpointEstimate _ hm.1 p (r (φ n)) (hf (φ n)).1
                        (l (φ n)) (wL (φ n)) (wH (φ n)) (hw (φ n)) (x n) (sd (φ n)*z+θ)
                        (d (φ n)) (hd (φ n)) hmean hn hzero
                      have hrad := (hRadius (s (φ n)) (hs (φ n)).1 (l (φ n))).2.2 _ hb
                      change (famModel θ σ (s (φ n))).σv2 / d (φ n)^2 ≤
                        (l (φ n) : ℝ)*s (φ n)+s (φ n) at hrad
                      have hpay := (hf (φ n)).2.1 (x n) hnc.le
                      have hupper : (famModel θ σ (s (φ n))).condReward (r (φ n)) (x n) ≤
                          p * ((l (φ n) : ℝ)*s (φ n)+s (φ n)) := by
                        calc _ ≤ p * (famModel θ σ (s (φ n))).σv2 / d (φ n)^2 := he
                             _ = p * ((famModel θ σ (s (φ n))).σv2 / d (φ n)^2) := by ring
                             _ ≤ _ := mul_le_mul_of_nonneg_left hrad hp.le
                      linarith
                    · dsimp [F]
                      rw [heq (φ n), hfull, sub_self, zero_mul]
                  have heventEq : (fun n => F (φ n) z) =ᶠ[atTop] (fun _ => 0) := hevent
                  exact tendsto_const_nhds.congr' heventEq.symm
              · have hG : (fun n => G (φ n) z) = fun _ => 0 := by
                  funext n
                  change F (φ n) z * (if v₀ ≤ p then 1 else 0) = _
                  rw [if_neg hvp, mul_zero]
                rw [hG]
                exact tendsto_const_nhds
            have hGIntegral : Tendsto (fun n => ∫ z, G (φ n) z ∂gaussianReal 0 1) atTop (𝓝 0) := by
              have ht := tendsto_integral_of_dominated_convergence (fun _ => p)
                (fun n => (hGMeas (φ n)).aestronglyMeasurable) (integrable_const p)
                (fun n => ae_of_all _ fun z => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (hGBounds (φ n) z).1]
                  exact (hGBounds (φ n) z).2) hGlim
              simpa only [integral_zero] using ht
            have hHInt : Integrable (fun z : ℝ => p * (if p < σ*z+θ then (1 : ℝ) else 0)) (gaussianReal 0 1) := by
              apply (integrable_const p).mono'
              · exact (measurable_const.mul (measurable_const.ite
                  (measurableSet_lt measurable_const ((measurable_const.mul measurable_id).add_const θ)) measurable_const)).aestronglyMeasurable
              · exact ae_of_all _ fun z => by split_ifs <;> simp [abs_of_pos hp, hp.le]
            have hH : (∫ z, p * (if p < σ*z+θ then (1 : ℝ) else 0) ∂gaussianReal 0 1) =
                p * stdNormalCDF ((θ-p)/σ) := by
              rw [← hgaussIntegral θ σ (fun v => p * (if p < v then (1 : ℝ) else 0))
                (measurable_const.mul (measurable_const.ite measurableSet_Ioi measurable_const)),
                integral_const_mul, hgaussTail θ σ p hσ]
            have hbelow : ∀ n, ε ≤ ∫ z, G (φ n) z ∂gaussianReal 0 1 := by
              intro n
              have hprof : (famModel θ σ (s (φ n))).expectedProfit p (r (φ n)) (c (φ n)) =
                  ∫ z, F (φ n) z ∂gaussianReal 0 1 := by
                exact hgaussIntegral θ (sd (φ n)) _
                  ((measurable_const.sub (hf (φ n)).1.1).mul
                    (hcdfMeas.comp ((measurable_id.sub_const (c (φ n))).div_const (s (φ n)))))
              have hup : (∫ z, F (φ n) z ∂gaussianReal 0 1) ≤
                  (∫ z, G (φ n) z ∂gaussianReal 0 1) + p * stdNormalCDF ((θ-p)/σ) := by
                rw [← hH, ← integral_add (hGInt (φ n)) hHInt]
                apply integral_mono_ae (hFInt (φ n)) ((hGInt (φ n)).add hHInt)
                exact ae_of_all _ fun z => by
                  dsimp [G]
                  by_cases hz : p < σ*z+θ
                  · rw [if_neg (not_le_of_gt hz), if_pos hz, mul_zero, mul_one, zero_add]
                    exact (hFBounds (φ n) z).2
                  · rw [if_pos (le_of_not_gt hz), if_neg hz, mul_one, mul_zero, add_zero]
              have hlow := hgap (φ n)
              rw [hprof] at hlow
              linarith
            have := ge_of_tendsto' hGIntegral hbelow
            linarith
          have hQuantitative : ∀ θ σ p : ℝ, 0 < σ → 0 < p →
              ∃ C > 0, ∃ δ > 0, ∀ s ∈ Set.Ioo 0 σ, s < δ → ∀ r c,
                IsOptimal3 (famModel θ σ s) p r c → ∀ l : ℕ, IsFullRefundPolicy p l r → C / s ≤ (l : ℝ) := by
            intro θ σ p hσ hp
            clear hpdf hpdfInt hpdfPos hcdfIntegral hcdfBounds hcdfPos hcdfEq hcdfMeas hcdfCont hgaussCDF hconvCDF hpricePos hzeroFeasible hzeroRefund hrewardInt hrewardBounds hvariancePos hposteriorAC hpriorAC hprofitInt hprofitBounds hsigmaPos hsigmaSq hsalesMean hbaseline hfamily hvalueBounds hoptimalRefundValue hintervalMeas hendpoint hintervalLimit hpolicyMeas hpolicyBound hpolicyPointwiseLimit hpolicyIntegralLimit hpolicyProfitLimit hintervalContAt hpolicyContAt hpolicyCondCont hcondCongr hprofitCongr hpolicyRepresent hpolicyOfRepresent hfixedExist hgaussMap hgaussIntegral hleEventually hintervalMovingLimit hpolicyMovingLimit hfamilyStats hcondSmallNoise hcdfTop hcdfBot hcdfScale hgaussTail hprofitSmallNoise hfixedLimit hweakCompact hLpBoxCompact hgaussRatioBound hvarianceLess hkernelMemLp hcdfLip hkernelIntegral hrewardMemLp hcondInner hsalesMemLp hsalesL2Cont hcondBoundedCont hweakEvalJoint hprofitInner hgaussMeanAnalytic hcondAnalytic hfiniteZeros hfiniteActive hcondLip hrootFeasible hcondContinuousSmallNoise hprofitContinuousSmallNoise hcontinuousCandidateLimit hIdealBetter hNoFixedOptimal hintervalLocal hGaussianOutsideBound hEndpointVolume hStdDom hpolicyLocal hpolicyBinary hEndpointEstimate hEndpointProb hEndpointAE hRadius
            obtain ⟨ε, hε, δ, hδ, hgap⟩ := hUniformGap θ σ p hσ hp
            by_contra hnot
            push_neg at hnot
            let a : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
            have ha : ∀ n, 0 < a n := by intro n; dsimp [a]; positivity
            have halim : Tendsto a atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
            have hseq : ∀ n : ℕ, ∃ (s : ℝ) (r : ℝ → ℝ) (c : ℝ) (l : ℕ),
                s ∈ Set.Ioo 0 σ ∧ s < min δ (a n) ∧ IsOptimal3 (famModel θ σ s) p r c ∧
                  IsFullRefundPolicy p l r ∧ (l : ℝ) * s < a n := by
              intro n
              obtain ⟨s, hs, hsδ, r, c, ho, l, hr, hl⟩ :=
                hnot (a n) (ha n) (min δ (a n)) (lt_min hδ (ha n))
              refine ⟨s, r, c, l, hs, hsδ, ho, hr, ?_⟩
              exact (lt_div_iff₀ hs.1).mp hl
            choose s r c l hs hsmall ho hr hprod using hseq
            have hsLim : Tendsto s atTop (𝓝 0) := by
              apply squeeze_zero (fun n => (hs n).1.le) (fun n => (hsmall n).le.trans (min_le_right _ _)) halim
            have hprodLim : Tendsto (fun n => (l n : ℝ) * s n) atTop (𝓝 0) := by
              exact squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg _) (hs n).1.le)
                (fun n => (hprod n).le) halim
            obtain ⟨c₀, hc₀, φ, hφ, hcLim⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) p)).tendsto_subseq
              (x := c) (fun n => ⟨(hcutoffBounds _ p (r n) (c n) (ho n).1).1,
                (hcutoffBounds _ p (r n) (c n) (ho n).1).2.1⟩)
            apply hLSBound θ σ p ε hσ hp hε (fun n => s (φ n)) (fun n => c (φ n))
              (fun n => l (φ n)) (fun n => r (φ n)) c₀ (fun n => hs (φ n))
              (hsLim.comp hφ.tendsto_atTop) (hprodLim.comp hφ.tendsto_atTop) hcLim
              (fun n => (ho (φ n)).1) (fun n => hr (φ n))
            intro n
            exact hgap (s (φ n)) (hs (φ n)) (lt_of_lt_of_le (hsmall (φ n)) (min_le_left _ _))
              (r (φ n)) (c (φ n)) (ho (φ n))
          have hAnalyticRatio : ∀ (U V : ℝ → ℝ) (z : ℝ), AnalyticAt ℝ U z → AnalyticAt ℝ V z →
              analyticOrderAt U z ≠ ⊤ → analyticOrderAt U z ≤ analyticOrderAt V z →
              ∃ K > 0, ∀ᶠ x in 𝓝 z, |V x| ≤ K * |U x| := by
            intro U V z hU hV hfin horder
            obtain ⟨g, hg, hgz, hUg⟩ := hU.analyticOrderAt_ne_top.mp hfin
            have hNV : (analyticOrderNatAt U z : ℕ∞) ≤ analyticOrderAt V z := by
              simpa only [Nat.cast_analyticOrderNatAt hfin] using horder
            obtain ⟨h, hh, hVh⟩ := (natCast_le_analyticOrderAt hV).mp hNV
            have hgpos : 0 < |g z| := abs_pos.mpr hgz
            let K : ℝ := (|h z| + 1) / (|g z| / 2)
            have hK : 0 < K := by dsimp [K]; positivity
            refine ⟨K, hK, ?_⟩
            have hglow : ∀ᶠ x in 𝓝 z, |g z| / 2 < |g x| :=
              hg.continuousAt.abs.tendsto.eventually_const_lt (by linarith)
            have hhhigh : ∀ᶠ x in 𝓝 z, |h x| < |h z| + 1 :=
              hh.continuousAt.abs.tendsto.eventually_lt_const (by linarith)
            filter_upwards [hUg, hVh, hglow, hhhigh] with x hux hvx hgl hhh
            simp only [smul_eq_mul] at hux hvx
            rw [hux, hvx, abs_mul, abs_mul]
            have hbound : |h x| ≤ K * |g x| := by
              have hKbase : K * (|g z| / 2) = |h z| + 1 := by dsimp [K]; field_simp
              nlinarith
            calc
              |(x-z) ^ analyticOrderNatAt U z| * |h x| ≤
                  |(x-z) ^ analyticOrderNatAt U z| * (K * |g x|) :=
                mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
              _ = _ := by ring
          have hCompactRatio : ∀ (U V : ℝ → ℝ) (S : Set ℝ), IsCompact S →
              (∀ x ∈ S, ∃ K > 0, ∀ᶠ y in 𝓝 x, |V y| ≤ K * |U y|) →
              ∃ K > 0, ∀ x ∈ S, |V x| ≤ K * |U x| := by
            intro U V S hS hloc
            classical
            choose k hk he using fun x : S => hloc x x.2
            obtain ⟨t, ht⟩ := hS.elim_nhds_subcover'
              (fun x hx => {y | |V y| ≤ k ⟨x,hx⟩ * |U y|}) (fun x hx => he ⟨x,hx⟩)
            let K : ℝ := 1 + ∑ i ∈ t, k i
            have hsum : 0 ≤ ∑ i ∈ t, k i := Finset.sum_nonneg (fun i hi => (hk i).le)
            have hK : 0 < K := by dsimp [K]; linarith
            refine ⟨K, hK, ?_⟩
            intro x hx
            obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (ht hx)
            have hki : k i ≤ ∑ j ∈ t, k j := Finset.single_le_sum (fun j hj => (hk j).le) hi
            exact hxi.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (abs_nonneg _))
          have hexist : ∀ (M : Model), M.Valid → ∀ p : ℝ, 0 ≤ p →
              ∃ rhat c, IsOptimal3 M p rhat c := by
            intro M hM p hp
            have : IsProbabilityMeasure M.prior := by unfold Model.prior; infer_instance
            let H := Lp ℝ 2 M.prior
            let W := WeakSpace ℝ H
            let B : Set W := toWeakSpace ℝ H '' Set.Icc 0 (Lp.const 2 M.prior p)
            have hB : IsCompact B := hLpBoxCompact M.prior p hp
            let T := B × Set.Icc (0 : ℝ) p
            have : CompactSpace B := isCompact_iff_compactSpace.mp hB
            have : CompactSpace (Set.Icc (0 : ℝ) p) := isCompact_iff_compactSpace.mp isCompact_Icc
            let u : T → H := fun t => (toWeakSpace ℝ H).symm t.1.1
            let k : ℝ → H := fun x => (hkernelMemLp M hM x).toLp
              (fun v => gaussianPDFReal (M.postMean x) M.σv2.toNNReal v /
                gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v)
            let A : ℝ → T → ℝ := fun x t => inner ℝ (u t) (k x)
            have hA : ∀ x, Continuous (A x) := by
              intro x
              have he : Continuous (fun w : W =>
                  (InnerProductSpace.toDual ℝ H (k x)) ((toWeakSpace ℝ H).symm w)) :=
                WeakBilin.eval_continuous (topDualPairing ℝ H).flip
                  (InnerProductSpace.toDual ℝ H (k x))
              have hh : Continuous (fun t : T => t.1.1) := continuous_subtype_val.comp continuous_fst
              have he' : Continuous (fun t : T => inner ℝ (k x) (u t)) := by
                simpa only [InnerProductSpace.toDual_apply_apply, Function.comp_def, u] using he.comp hh
              have heq : A x = fun t : T => inner ℝ (k x) (u t) := by
                funext t
                exact real_inner_comm _ _
              rw [heq]
              exact he'
            have huBox : ∀ t : T, u t ∈ Set.Icc 0 (Lp.const 2 M.prior p) := by
              intro t
              rcases t.1.2 with ⟨f, hf, he⟩
              simpa only [u, ← he, LinearEquiv.symm_apply_apply] using hf
            have huBound : ∀ t : T, ‖u t‖ ≤ p := by
              intro t
              have hf := huBox t
              have hb : ∀ᵐ v : ℝ ∂M.prior, ‖u t v‖ ≤ p := by
                filter_upwards [(Lp.coeFn_nonneg (u t)).mpr hf.1,
                  (Lp.coeFn_le (u t) (Lp.const 2 M.prior p)).mpr hf.2,
                  Lp.coeFn_const 2 M.prior p] with v hl hh hc
                rw [Real.norm_eq_abs, abs_of_nonneg hl]
                exact hh.trans_eq hc
              simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hp hb
            let S : Set T := {t | ∀ x : ℝ,
              (x ≤ t.2.1 ∨ 0 ≤ A x t + x - p) ∧
              (t.2.1 ≤ x ∨ A x t + x - p ≤ 0)}
            have hSClosed : IsClosed S := by
              have heq : S = ⋂ x : ℝ, {t : T |
                  (x ≤ t.2.1 ∨ 0 ≤ A x t + x - p) ∧
                  (t.2.1 ≤ x ∨ A x t + x - p ≤ 0)} := by ext t; simp [S]
              rw [heq]
              apply isClosed_iInter
              intro x
              have hc : Continuous (fun t : T => t.2.1) := continuous_subtype_val.comp continuous_snd
              have ha : Continuous (fun t : T => A x t + x - p) := ((hA x).add_const x).sub continuous_const
              exact ((isClosed_le continuous_const hc).union (isClosed_le continuous_const ha)).inter
                ((isClosed_le hc continuous_const).union (isClosed_le ha continuous_const))
            let J : T → ℝ := fun t => p * stdNormalCDF ((M.θ - t.2.1) / M.σ) -
              inner ℝ (u t) ((hsalesMemLp M t.2.1).toLp (M.salesVolume t.2.1))
            have hJ : Continuous J := by
              have hc : Continuous (fun t : T => t.2.1) := continuous_subtype_val.comp continuous_snd
              apply Continuous.sub
              · exact continuous_const.mul (hcdfCont.comp ((continuous_const.sub hc).div_const M.σ))
              · exact hweakEvalJoint H T (fun t => t.1.1)
                  (fun t => (hsalesMemLp M t.2.1).toLp (M.salesVolume t.2.1)) p
                  (continuous_subtype_val.comp continuous_fst) ((hsalesL2Cont M hM).comp hc) huBound
            have hparam : ∀ (r : ℝ → ℝ) (c : ℝ), Feasible3 M p r c →
                ∃ t ∈ S, J t = M.expectedProfit p r c := by
              intro r c hf
              let f : H := (hrewardMemLp M p r hf.1).toLp r
              have hfbox : f ∈ Set.Icc 0 (Lp.const 2 M.prior p) := by
                constructor
                · apply (Lp.coeFn_nonneg f).mp
                  filter_upwards [(hrewardMemLp M p r hf.1).coeFn_toLp] with v hv
                  rw [hv]
                  exact (hf.1.2 v).1
                · apply (Lp.coeFn_le f (Lp.const 2 M.prior p)).mp
                  filter_upwards [(hrewardMemLp M p r hf.1).coeFn_toLp,
                    Lp.coeFn_const 2 M.prior p] with v hv hc
                  rw [hv, hc]
                  exact (hf.1.2 v).2
              let t : T := (⟨toWeakSpace ℝ H f, f, hfbox, rfl⟩,
                ⟨c, (hcutoffBounds M p r c hf).1, (hcutoffBounds M p r c hf).2.1⟩)
              have hat : ∀ x, A x t = M.condReward r x := by
                intro x
                exact (hcondInner M hM p r hf.1 x).symm
              refine ⟨t, ?_, ?_⟩
              · intro x
                constructor
                · by_cases hx : x ≤ c
                  · exact Or.inl hx
                  · exact Or.inr (by rw [hat]; exact hf.2.1 x (le_of_not_ge hx))
                · by_cases hx : c ≤ x
                  · exact Or.inl hx
                  · exact Or.inr (by rw [hat]; exact hf.2.2 x (le_of_not_ge hx))
              · exact (hprofitInner M hM p r hf.1 c).symm
            obtain ⟨t₀, ht₀, _⟩ := hparam (fun _ => 0) p (hzeroFeasible M p hp)
            obtain ⟨t, ht, hmax⟩ := hSClosed.isCompact.exists_isMaxOn ⟨t₀, ht₀⟩ hJ.continuousOn
            let r : ℝ → ℝ := fun v => max 0 (min p (u t v))
            have hr : IsAdmissibleReward p r := by
              constructor
              · exact measurable_const.max (measurable_const.min (Lp.stronglyMeasurable (u t)).measurable)
              · intro v
                exact ⟨le_max_left _ _, max_le hp (min_le_left _ _)⟩
            have hrEq : r =ᵐ[M.prior] u t := by
              have hf := huBox t
              filter_upwards [(Lp.coeFn_nonneg (u t)).mpr hf.1,
                (Lp.coeFn_le (u t) (Lp.const 2 M.prior p)).mpr hf.2,
                Lp.coeFn_const 2 M.prior p] with v hl hh hc
              have hhi : u t v ≤ p := hh.trans_eq hc
              have hlo : 0 ≤ u t v := hl
              simp only [r, min_eq_right hhi, max_eq_right hlo]
            have htoLp : (hrewardMemLp M p r hr).toLp r = u t := by
              apply Lp.ext
              exact (hrewardMemLp M p r hr).coeFn_toLp.trans hrEq
            have hAr : ∀ x, A x t = M.condReward r x := by
              intro x
              rw [hcondInner M hM p r hr x, htoLp]
            have hcont : Continuous (fun x => M.condReward r x + x - p) :=
              ((hcondBoundedCont M hM p r hr).add continuous_id).sub continuous_const
            have hright : ∀ x, t.2.1 < x → 0 ≤ M.condReward r x + x - p := by
              intro x hx
              have hh := (ht x).1.resolve_left (not_le_of_gt hx)
              rwa [hAr] at hh
            have hleft : ∀ x, x < t.2.1 → M.condReward r x + x - p ≤ 0 := by
              intro x hx
              have hh := (ht x).2.resolve_left (not_le_of_gt hx)
              rwa [hAr] at hh
            have hrightAt : 0 ≤ M.condReward r t.2.1 + t.2.1 - p := by
              apply ge_of_tendsto (x := 𝓝[>] t.2.1)
                (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
              filter_upwards [self_mem_nhdsWithin] with x hx
              exact hright x hx
            have hleftAt : M.condReward r t.2.1 + t.2.1 - p ≤ 0 := by
              apply le_of_tendsto (x := 𝓝[<] t.2.1)
                (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
              filter_upwards [self_mem_nhdsWithin] with x hx
              exact hleft x hx
            refine ⟨r, t.2.1, ⟨hr, ?_, ?_⟩, ?_⟩
            · intro x hx
              rcases eq_or_lt_of_le hx with he | he
              · simpa only [← he] using hrightAt
              · exact hright x he
            · intro x hx
              rcases eq_or_lt_of_le hx with he | he
              · simpa only [he] using hleftAt
              · exact hleft x he
            · intro r' c' hf'
              obtain ⟨t', ht', he⟩ := hparam r' c' hf'
              rw [← he, hprofitInner M hM p r hr t.2.1, htoLp]
              exact hmax ht'
          have hSignPolicy : ∀ (p : ℝ) (S r : ℝ → ℝ), Continuous S → {x | S x = 0}.Finite →
              (∀ᵐ v ∂(volume : Measure ℝ), S v < 0 → r v = p) →
              (∀ᵐ v ∂(volume : Measure ℝ), 0 < S v → r v = 0) →
              ∃ l : ℕ, IsFullRefundPolicy p l r := by
            intro p S r hS hZ hneg hpos
            let Z : Finset ℝ := hZ.toFinset
            have hZmem : ∀ x, x ∈ Z ↔ S x = 0 := fun x => by simp [Z]
            let E : Finset EReal := insert ⊥ (insert ⊤ (Z.image (fun z : ℝ => (z : EReal))))
            let good : EReal × EReal → Prop := fun q => q.1 < q.2 ∧
              (∀ z ∈ Z, ¬ (q.1 < (z : EReal) ∧ (z : EReal) < q.2)) ∧
              ∃ x : ℝ, q.1 < (x : EReal) ∧ (x : EReal) < q.2 ∧ S x < 0
            let P : Finset (EReal × EReal) := (E ×ˢ E).filter good
            let e : Fin P.card ≃ P := P.equivFin.symm
            refine ⟨P.card, fun j => (e j).1.1, fun j => (e j).1.2, ?_⟩
            have hZnull : ∀ᵐ v ∂(volume : Measure ℝ), v ∉ Z := by
              have : (volume : Measure ℝ) (Z : Set ℝ) = 0 := Z.finite_toSet.measure_zero _
              exact measure_eq_zero_iff_ae_notMem.mp this
            filter_upwards [hneg, hpos, hZnull] with v hvn hvp hvZ
            have hsum : (∑ j : Fin P.card, Set.indicator {x : ℝ | (e j).1.1 ≤ (x : EReal) ∧
                (x : EReal) ≤ (e j).1.2} (fun _ => (1 : ℝ)) v) =
                ∑ q ∈ P, Set.indicator {x : ℝ | q.1 ≤ (x : EReal) ∧ (x : EReal) ≤ q.2}
                  (fun _ => (1 : ℝ)) v := by
              rw [Equiv.sum_comp e (fun q : P => Set.indicator {x : ℝ | q.1.1 ≤ (x : EReal) ∧
                (x : EReal) ≤ q.1.2} (fun _ => (1 : ℝ)) v)]
              exact Finset.sum_coe_sort P (fun q => Set.indicator {x : ℝ | q.1 ≤ (x : EReal) ∧
                (x : EReal) ≤ q.2} (fun _ => (1 : ℝ)) v)
            rw [hsum]
            -- the gap around v
            have hEv : ∀ a ∈ E, (a : EReal) ≠ (v : EReal) := by
              intro a ha hav
              simp only [E, Finset.mem_insert, Finset.mem_image] at ha
              rcases ha with h | h | ⟨z, hz, hzv⟩
              · rw [h] at hav; exact EReal.bot_ne_coe v hav
              · rw [h] at hav; exact EReal.top_ne_coe v hav
              · rw [← hzv] at hav; exact hvZ (by rw [EReal.coe_eq_coe_iff.mp hav] at hz; exact hz)
            let Lo := E.filter (fun a => a < (v : EReal))
            let Hi := E.filter (fun a => (v : EReal) < a)
            have hLo : Lo.Nonempty := ⟨⊥, by simp [Lo, E, EReal.bot_lt_coe]⟩
            have hHi : Hi.Nonempty := ⟨⊤, by simp [Hi, E, EReal.coe_lt_top]⟩
            let a := Lo.max' hLo
            let b := Hi.min' hHi
            have haLo : a ∈ Lo := Lo.max'_mem hLo
            have hbHi : b ∈ Hi := Hi.min'_mem hHi
            have haE : a ∈ E := (Finset.mem_filter.mp haLo).1
            have hbE : b ∈ E := (Finset.mem_filter.mp hbHi).1
            have hav : a < (v : EReal) := (Finset.mem_filter.mp haLo).2
            have hvb : (v : EReal) < b := (Finset.mem_filter.mp hbHi).2
            have hgap : ∀ z ∈ Z, ¬ (a < (z : EReal) ∧ (z : EReal) < b) := by
              intro z hz ⟨h1, h2⟩
              have hzE : (z : EReal) ∈ E := by simp [E, hz]
              rcases lt_trichotomy (z : EReal) (v : EReal) with h | h | h
              · have : (z : EReal) ≤ a := Lo.le_max' _ (Finset.mem_filter.mpr ⟨hzE, h⟩)
                exact absurd h1 (not_lt.mpr this)
              · exact hvZ (by rw [EReal.coe_eq_coe_iff.mp h] at hz; exact hz)
              · have : b ≤ (z : EReal) := Hi.min'_le _ (Finset.mem_filter.mpr ⟨hzE, h⟩)
                exact absurd h2 (not_lt.mpr this)
            -- uniqueness: any pair of P containing v is (a, b)
            have huniq : ∀ q ∈ P, q.1 ≤ (v : EReal) ∧ (v : EReal) ≤ q.2 → q = (a, b) := by
              intro q hq ⟨h1, h2⟩
              obtain ⟨hqE, hqg⟩ := Finset.mem_filter.mp hq
              obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqE
              have h1' : q.1 < (v : EReal) := lt_of_le_of_ne h1 (hEv _ hq1)
              have h2' : (v : EReal) < q.2 := lt_of_le_of_ne h2 (fun h => hEv _ hq2 h.symm)
              have hqa : q.1 ≤ a := Lo.le_max' _ (Finset.mem_filter.mpr ⟨hq1, h1'⟩)
              have hqb : b ≤ q.2 := Hi.min'_le _ (Finset.mem_filter.mpr ⟨hq2, h2'⟩)
              have hzofE : ∀ x ∈ E, x ≠ ⊥ → x ≠ ⊤ → ∃ z ∈ Z, x = (z : EReal) := by
                intro x hx hb ht
                simp only [E, Finset.mem_insert, Finset.mem_image] at hx
                rcases hx with h | h | ⟨z, hz, hzx⟩
                · exact absurd h hb
                · exact absurd h ht
                · exact ⟨z, hz, hzx.symm⟩
              have ha' : q.1 = a := by
                by_contra hne
                have hlt : q.1 < a := lt_of_le_of_ne hqa hne
                obtain ⟨z, hz, hza⟩ := hzofE a haE (ne_bot_of_gt hlt) (ne_top_of_lt hav)
                rw [hza] at hlt hav
                exact hqg.2.1 z hz ⟨hlt, hav.trans h2'⟩
              have hb' : q.2 = b := by
                by_contra hne
                have hlt : b < q.2 := lt_of_le_of_ne hqb (Ne.symm hne)
                obtain ⟨z, hz, hzb⟩ := hzofE b hbE (ne_bot_of_gt hvb) (ne_top_of_lt hlt)
                rw [hzb] at hlt hvb
                exact hqg.2.1 z hz ⟨h1'.trans hvb, hlt⟩
              exact Prod.ext ha' hb'
            -- constant sign on the gap
            let G : Set ℝ := {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b}
            have hGconn : IsPreconnected G := by
              apply Set.OrdConnected.isPreconnected
              constructor
              intro x hx y hy t ht
              exact ⟨lt_of_lt_of_le hx.1 (EReal.coe_le_coe_iff.mpr ht.1),
                lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2) hy.2⟩
            have hGne : ∀ x ∈ G, S x ≠ 0 := fun x hx h0 => hgap x ((hZmem x).mpr h0) hx
            have hsign : ∀ x ∈ G, S x < 0 → S v < 0 := by
              intro x hx hxn
              by_contra hc
              have hv0 : 0 < S v := lt_of_le_of_ne (not_lt.mp hc) (fun h => hGne v ⟨hav, hvb⟩ h.symm)
              obtain ⟨y, hy, hy0⟩ := hGconn.intermediate_value hx ⟨hav, hvb⟩ hS.continuousOn
                ⟨hxn.le, hv0.le⟩
              exact hGne y hy hy0
            have hSv : S v ≠ 0 := fun h => hvZ ((hZmem v).mpr h)
            by_cases hneg' : S v < 0
            · have habP : (a, b) ∈ P := Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨haE, hbE⟩, hav.trans hvb, hgap, v, hav, hvb, hneg'⟩
              rw [Finset.sum_eq_single (a, b)]
              · simp [Set.indicator, hav.le, hvb.le, hvn hneg']
              · intro q hq hne
                simp only [Set.indicator, Set.mem_setOf_eq]
                rw [if_neg (fun h => hne (huniq q hq h))]
              · exact fun h => absurd habP h
            · have hpos' : 0 < S v := lt_of_le_of_ne (not_lt.mp hneg') (Ne.symm hSv)
              rw [hvp hpos', Finset.sum_eq_zero]
              · simp
              · intro q hq
                simp only [Set.indicator, Set.mem_setOf_eq]
                rw [if_neg]
                intro h
                have hq' := huniq q hq h
                obtain ⟨-, -, x, hx1, hx2, hx3⟩ := (Finset.mem_filter.mp hq).2
                rw [hq'] at hx1 hx2
                exact hneg' (hsign x ⟨hx1, hx2⟩ hx3)
          have hBangBang : ∀ (p : ℝ) (S r : ℝ → ℝ), 0 ≤ p → IsAdmissibleReward p r → Continuous S →
              Integrable S (volume : Measure ℝ) →
              (∀ g, IsAdmissibleReward p g → ∫ v, r v * S v ≤ ∫ v, g v * S v) →
              (∀ᵐ v ∂(volume : Measure ℝ), S v < 0 → r v = p) ∧
                (∀ᵐ v ∂(volume : Measure ℝ), 0 < S v → r v = 0) := by
            intro p S r hp hr hS hSi hopt
            have hint : ∀ g, IsAdmissibleReward p g → Integrable (fun v => g v * S v) volume := by
              intro g hg
              refine hSi.bdd_mul (c := p) hg.1.aestronglyMeasurable (ae_of_all _ fun v => ?_)
              rw [Real.norm_eq_abs, abs_of_nonneg (hg.2 v).1]
              exact (hg.2 v).2
            -- general step: replacing r by q on a set where (q - r) S ≤ 0
            have hstep : ∀ (A : Set ℝ) (q : ℝ), MeasurableSet A → q ∈ Set.Icc 0 p →
                (∀ v ∈ A, (q - r v) * S v ≤ 0) →
                ∀ᵐ v ∂(volume : Measure ℝ), v ∈ A → (q - r v) * S v = 0 := by
              intro A q hA hq hsgn
              let g : ℝ → ℝ := A.piecewise (fun _ => q) r
              have hg : IsAdmissibleReward p g := by
                refine ⟨Measurable.piecewise hA measurable_const hr.1, fun v => ?_⟩
                by_cases hv : v ∈ A
                · simp only [g, Set.piecewise_eq_of_mem _ _ _ hv]; exact hq
                · simp only [g, Set.piecewise_eq_of_notMem _ _ _ hv]; exact hr.2 v
              let F : ℝ → ℝ := A.indicator (fun v => (q - r v) * S v)
              have hF : ∀ v, g v * S v - r v * S v = F v := by
                intro v
                by_cases hv : v ∈ A
                · simp only [g, F, Set.piecewise_eq_of_mem _ _ _ hv, Set.indicator_of_mem hv]; ring
                · simp only [g, F, Set.piecewise_eq_of_notMem _ _ _ hv, Set.indicator_of_notMem hv]; ring
              have hFi : Integrable F volume := by
                have := (hint g hg).sub (hint r hr)
                exact this.congr (ae_of_all _ fun v => hF v)
              have hFint : ∫ v, F v = (∫ v, g v * S v) - ∫ v, r v * S v := by
                rw [← integral_sub (hint g hg) (hint r hr)]
                exact integral_congr_ae (ae_of_all _ fun v => (hF v).symm)
              have hFnonpos : ∀ v, F v ≤ 0 := by
                intro v
                by_cases hv : v ∈ A
                · simp only [F, Set.indicator_of_mem hv]; exact hsgn v hv
                · simp [F, Set.indicator_of_notMem hv]
              have hge := hopt g hg
              have hzero : ∫ v, -F v = 0 := by
                rw [integral_neg]
                have : ∫ v, F v ≤ 0 := integral_nonpos hFnonpos
                linarith
              have hae := (integral_eq_zero_iff_of_nonneg (fun v => neg_nonneg.mpr (hFnonpos v))
                hFi.neg).mp hzero
              filter_upwards [hae] with v hv hvA
              have : F v = 0 := by simpa using hv
              simpa only [F, Set.indicator_of_mem hvA] using this
            constructor
            · have h := hstep {v | S v < 0} p (measurableSet_lt hS.measurable measurable_const)
                ⟨hp, le_rfl⟩ (fun v hv => mul_nonpos_of_nonneg_of_nonpos
                  (sub_nonneg.mpr (hr.2 v).2) (le_of_lt hv))
              filter_upwards [h] with v hv hvS
              have := hv hvS
              rcases mul_eq_zero.mp this with h0 | h0
              · linarith
              · exact absurd h0 (ne_of_lt hvS)
            · have h := hstep {v | 0 < S v} 0 (measurableSet_lt measurable_const hS.measurable)
                ⟨le_rfl, hp⟩ (fun v hv => mul_nonpos_of_nonpos_of_nonneg
                  (by linarith [(hr.2 v).1]) (le_of_lt hv))
              filter_upwards [h] with v hv hvS
              have := hv hvS
              rcases mul_eq_zero.mp this with h0 | h0
              · linarith
              · exact absurd h0 (ne_of_gt hvS)
          constructor
          · intro M hM p hp
            have hp0 := hpricePos M p hp
            refine ⟨?_, ?_, hfixedExist M hM p hp0.le⟩
            · exact hexist M hM p hp0.le
            · intro r c ho
              have hactive := hfiniteActive M hM p r ho.1.1
              have hcut := hcutoffBounds M p r c ho.1
              have hcutActive : M.condReward r c + c - p = 0 := by linarith [hcut.2.2]
              let U : ℝ → ℝ := fun x => M.condReward r x + x - p
              have hUa : AnalyticOnNhd ℝ U Set.univ := by
                intro x hx
                exact (((hcondAnalytic M hM p r ho.1.1) x hx).add analyticAt_id).sub analyticAt_const
              have hUpos : U (p+1) ≠ 0 := by
                have hb := (hrewardBounds M p r ho.1.1 (p+1)).1
                dsimp [U]
                linarith
              have hUfin : ∀ x, analyticOrderAt U x ≠ ⊤ := by
                intro x
                exact hUa.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
                  (Set.mem_univ (p+1)) (Set.mem_univ x)
                  (by rw [analyticOrderAt_eq_zero.mpr (Or.inr hUpos)]; simp)
              have hZfin : {x | U x = 0}.Finite := hactive
              let N : ℕ := ∑ z ∈ hZfin.toFinset, analyticOrderNatAt U z
              have hN : ∀ x, U x = 0 → analyticOrderNatAt U x ≤ N := by
                intro x hx
                exact Finset.single_le_sum (fun z hz => Nat.zero_le _) (hZfin.mem_toFinset.mpr hx)
              have hJetBound : ∀ g : ℝ → ℝ, IsAdmissibleReward p g →
                  (∀ x, U x = 0 → ∀ i : ℕ, i ≤ N →
                    iteratedDeriv i (M.condReward g) x = iteratedDeriv i (M.condReward r) x) →
                  ∃ K > 0, ∀ x ∈ Set.Icc 0 p,
                    |M.condReward g x - M.condReward r x| ≤ K * |U x| := by
                intro g hg hmatch
                let V : ℝ → ℝ := fun x => M.condReward g x - M.condReward r x
                have hVa : AnalyticOnNhd ℝ V Set.univ := by
                  intro x hx
                  exact ((hcondAnalytic M hM p g hg) x hx).fun_sub ((hcondAnalytic M hM p r ho.1.1) x hx)
                apply hCompactRatio U V (Set.Icc 0 p) isCompact_Icc
                intro x hx
                apply hAnalyticRatio U V x (hUa x (Set.mem_univ x)) (hVa x (Set.mem_univ x)) (hUfin x)
                by_cases hz : U x = 0
                · have hh : (analyticOrderNatAt U x : ℕ∞) ≤ analyticOrderAt V x := by
                    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hVa x (Set.mem_univ x))]
                    intro i hi
                    change iteratedDeriv i (fun y => M.condReward g y - M.condReward r y) x = 0
                    rw [iteratedDeriv_fun_sub
                      ((hcondAnalytic M hM p g hg) x (Set.mem_univ x)).contDiffAt
                      ((hcondAnalytic M hM p r ho.1.1) x (Set.mem_univ x)).contDiffAt,
                      hmatch x hz i ((Nat.le_of_lt hi).trans (hN x hz)), sub_self]
                  simpa only [Nat.cast_analyticOrderNatAt (hUfin x)] using hh
                · rw [analyticOrderAt_eq_zero.mpr (Or.inr hz)]
                  exact zero_le
              have hJetOptimal : ∀ g : ℝ → ℝ, IsAdmissibleReward p g →
                  (∀ x, U x = 0 → ∀ i : ℕ, i ≤ N →
                    iteratedDeriv i (M.condReward g) x = iteratedDeriv i (M.condReward r) x) →
                  M.expectedProfit p g c ≤ M.expectedProfit p r c := by
                intro g hg hmatch
                obtain ⟨K, hK, hbound⟩ := hJetBound g hg hmatch
                let t : ℝ := 1 / (K+1)
                have ht : 0 < t := by dsimp [t]; positivity
                have ht1 : t ≤ 1 := by dsimp [t]; rw [div_le_one (by positivity)]; linarith
                have htk : t*K ≤ 1 := by dsimp [t]; rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
                let r' : ℝ → ℝ := fun v => (1-t)*r v + t*g v
                have hr' : IsAdmissibleReward p r' := by
                  refine ⟨(measurable_const.mul ho.1.1.1).add (measurable_const.mul hg.1), ?_⟩
                  intro v
                  have hrb := ho.1.1.2 v
                  have hgb := hg.2 v
                  constructor
                  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hrb.1) (mul_nonneg ht.le hgb.1)
                  · calc r' v ≤ (1-t)*p+t*p := add_le_add
                            (mul_le_mul_of_nonneg_left hrb.2 (sub_nonneg.mpr ht1))
                            (mul_le_mul_of_nonneg_left hgb.2 ht.le)
                         _ = p := by ring
                have hpay : ∀ x, M.condReward r' x + x-p = U x + t*(M.condReward g x - M.condReward r x) := by
                  intro x
                  dsimp only [r', Model.condReward]
                  rw [integral_add ((hrewardInt M p r ho.1.1 x).const_mul _) ((hrewardInt M p g hg x).const_mul _),
                    integral_const_mul, integral_const_mul]
                  dsimp [U, Model.condReward]
                  ring
                have hfeas' : Feasible3 M p r' c := by
                  refine ⟨hr', ?_, ?_⟩
                  · intro x hx
                    by_cases hxp : x ≤ p
                    · have hx0 : 0 ≤ x := hcut.1.trans hx
                      have hu : 0 ≤ U x := ho.1.2.1 x hx
                      have hv := (abs_le.mp (hbound x ⟨hx0,hxp⟩)).1
                      rw [abs_of_nonneg hu] at hv
                      have htv := mul_le_mul_of_nonneg_left hv ht.le
                      have hku := mul_le_mul_of_nonneg_right htk hu
                      rw [hpay]
                      nlinarith
                    · have hb := (hrewardBounds M p r' hr' x).1
                      linarith
                  · intro x hx
                    by_cases hx0 : 0 ≤ x
                    · have hxp : x ≤ p := hx.trans hcut.2.1
                      have hu : U x ≤ 0 := ho.1.2.2 x hx
                      have hv := (abs_le.mp (hbound x ⟨hx0,hxp⟩)).2
                      rw [abs_of_nonpos hu] at hv
                      have htv := mul_le_mul_of_nonneg_left hv ht.le
                      have hku := mul_le_mul_of_nonneg_right htk (neg_nonneg.mpr hu)
                      rw [hpay]
                      nlinarith
                    · have hb := (hrewardBounds M p r' hr' x).2
                      linarith
                have hprof : M.expectedProfit p r' c =
                    (1-t)*M.expectedProfit p r c + t*M.expectedProfit p g c := by
                  unfold Model.expectedProfit
                  rw [← integral_const_mul, ← integral_const_mul,
                    ← integral_add ((hprofitInt M p r c ho.1.1).const_mul _) ((hprofitInt M p g c hg).const_mul _)]
                  apply integral_congr_ae
                  exact ae_of_all _ fun v => by dsimp [r']; ring
                have hopt := ho.2 r' c hfeas'
                rw [hprof] at hopt
                nlinarith
              -- Remaining step: a finite-dimensional separation argument (using hJetOptimal) produces a
              -- nonzero switching function S with finitely many zeros for which r minimizes ∫ g S.
              obtain ⟨S, hSc, hSi, hSz, hSopt⟩ : ∃ S : ℝ → ℝ, Continuous S ∧
                  Integrable S (volume : Measure ℝ) ∧ {x | S x = 0}.Finite ∧
                  ∀ g, IsAdmissibleReward p g → ∫ v, r v * S v ≤ ∫ v, g v * S v := by
                let w : ℝ → ℝ := fun v => stdNormalCDF ((v - c) / M.σε) *
                  gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v
                let T : Finset (ℝ × ℕ) := hZfin.toFinset ×ˢ Finset.range (N+1)
                let κ : ℝ × ℕ → ℝ → ℝ := fun q v => v ^ q.2 * Real.exp (M.postMean q.1 / M.σv2 * v) *
                  gaussianPDFReal 0 M.σv2.toNNReal v
                have hcond : ∀ g ∈ {g | IsAdmissibleReward p g},
                    (∀ q ∈ T, ∫ v, g v * κ q v = ∫ v, r v * κ q v) →
                    ∫ v, r v * w v ≤ ∫ v, g v * w v := by
                  intro g hg hq
                  have hjet : ∀ x, U x = 0 → ∀ i : ℕ, i ≤ N →
                      iteratedDeriv i (M.condReward g) x = iteratedDeriv i (M.condReward r) x := by
                    intro x hx i hi
                    refine hP1 M hM p g r hg ho.1.1 x N ?_ i hi
                    intro k hk
                    exact hq (x, k) (Finset.mem_product.mpr ⟨hZfin.mem_toFinset.mpr hx, hk⟩)
                  have h1 := hJetOptimal g hg hjet
                  rw [(hP2 M hM p c g hg).2.2, (hP2 M hM p c r ho.1.1).2.2] at h1
                  linarith only [h1]
                have hconv : ∀ g ∈ {g | IsAdmissibleReward p g}, ∀ h ∈ {g | IsAdmissibleReward p g},
                    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
                      (fun v => (1 - t) * g v + t * h v) ∈ {g | IsAdmissibleReward p g} := by
                  intro g hg h hh t ht0 ht1
                  refine ⟨(measurable_const.mul hg.1).add (measurable_const.mul hh.1), ?_⟩
                  intro v
                  have hgb := hg.2 v
                  have hhb := hh.2 v
                  constructor
                  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hgb.1) (mul_nonneg ht0 hhb.1)
                  · calc (1 - t) * g v + t * h v ≤ (1-t)*p+t*p := add_le_add
                            (mul_le_mul_of_nonneg_left hgb.2 (sub_nonneg.mpr ht1))
                            (mul_le_mul_of_nonneg_left hhb.2 ht0)
                         _ = p := by ring
                obtain ⟨l0, l, hl, hsep⟩ := hP3 {g | IsAdmissibleReward p g} r w T κ ho.1.1 hconv
                  (fun g hg => (hP2 M hM p c g hg).1) (fun g hg q _ => (hP2 M hM p c g hg).2.1 q.1 q.2) hcond
                have han := hP4an M hM c T l0 l
                obtain ⟨A, hA⟩ := hP4plus M hM c hZfin.toFinset N l0 l hl
                obtain ⟨B, hB⟩ := hP4minus M hM c hZfin.toFinset N l0 l hl
                refine ⟨fun v => l0 * w v + ∑ q ∈ T, l q * κ q v,
                  continuousOn_univ.mp han.1.continuousOn, han.2, ?_, hsep⟩
                have hsub : {x | (fun v => l0 * w v + ∑ q ∈ T, l q * κ q v) x = 0} =
                    {x ∈ Set.Icc B A | (fun v => l0 * w v + ∑ q ∈ T, l q * κ q v) x = 0} := by
                  ext x
                  constructor
                  · intro hx
                    refine ⟨⟨?_, ?_⟩, hx⟩
                    · by_contra hlt
                      exact hB x (le_of_lt (not_le.mp hlt)) hx
                    · by_contra hlt
                      exact hA x (le_of_lt (not_le.mp hlt)) hx
                  · exact fun hx => hx.2
                rw [hsub]
                exact hfiniteZeros _ han.1 ⟨A, hA A le_rfl⟩ B A
              obtain ⟨hn, hps⟩ := hBangBang p S r hp0.le ho.1.1 hSc hSi hSopt
              exact hSignPolicy p S r hSc hSz hn hps
          · intro θ σ p hσ hp
            have hp0 : 0 < p := hpricePos _ p (hp (σ / 2) ⟨by linarith, by linarith⟩)
            constructor
            · exact hQuantitative θ σ p hσ hp0
            · exact hfixedLimit θ σ p hσ hp0.le)
