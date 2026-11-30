-- Prove2me | solution 1 for LargeDelaySGD.MeanSquare.Supplement.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:23:57.418408+00:00
-- url     : https://prove2.me/submissions/3ab39909-f4df-4902-a296-da920d05be4e

import Mathlib
import Definitions.hex_f5.hex_46.Def_LargeDelaySGD_MeanSquare_Model
import Definitions.hex_aa.hex_2a.Def_SolodovSvaiterVI_Alg21_projOnto
import Definitions.hex_04.hex_f0.Def_LargeDelaySGD_MeanSquare_Supplement_Constrained

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

open LargeDelaySGD
open LargeDelaySGD.MeanSquare
open LargeDelaySGD.MeanSquare.Supplement

theorem solution {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (hXc : IsCompact X) (hXcv : Convex ℝ X) (hXne : X.Nonempty)
    (hA1 : ConstrainedAssumption1 F μ X) (hA3 : VariationallyCoherent F μ X)
    (hA4 : Assumption4 X (solutionSet F μ X))
    (Pf : Flow ℝ≥0 (EuclideanSpace ℝ (Fin d))) (hP : IsMeanFieldFlow F μ X Pf) :
    (∀ (y : EuclideanSpace ℝ (Fin d)) (t t' : ℝ≥0), t < t' →
      proj X (Pf t y) ∉ solutionSet F μ X →
        energy X (solutionSet F μ X) (Pf t' y) < energy X (solutionSet F μ X) (Pf t y)) ∧
    (EnergyReciprocity X (solutionSet F μ X) →
      ∀ δ : ℝ, 0 < δ → ∃ T : ℝ≥0, 0 < T ∧ ∀ t : ℝ≥0, T ≤ t → ∀ y : EuclideanSpace ℝ (Fin d),
        δ / 2 ≤ energy X (solutionSet F μ X) (Pf t y) →
          energy X (solutionSet F μ X) (Pf t y) - energy X (solutionSet F μ X) y ≤ -(δ / 2)) := by
            have hproj : ∀ y, proj X y ∈ X ∧ ∀ z ∈ X, ‖y - proj X y‖ ≤ ‖y - z‖ := by
              intro y
              have h : ∃ p ∈ X, ∀ z ∈ X, ‖y - p‖ ≤ ‖y - z‖ := by
                obtain ⟨p, hp, hmin⟩ := hXc.exists_isMinOn hXne
                  (continuous_const.sub continuous_id).norm.continuousOn (f := fun z => ‖y - z‖)
                exact ⟨p, hp, fun z hz => hmin hz⟩
              simp only [proj, SolodovSvaiterVI.Alg21.projOnto, dif_pos h]
              exact Classical.choose_spec h
            have hvi : ∀ y, ∀ w ∈ X, inner ℝ (y - proj X y) (w - proj X y) ≤ 0 := by
              intro y
              refine (norm_eq_iInf_iff_real_inner_le_zero hXcv (hproj y).1).1 ?_
              have : Nonempty X := ⟨⟨_, (hproj y).1⟩⟩
              refine le_antisymm (le_ciInf fun w => (hproj y).2 w w.2) ?_
              have hbdd : BddBelow (Set.range fun w : X => ‖y - (w : EuclideanSpace ℝ (Fin d))‖) := by
                refine ⟨0, ?_⟩
                rintro _ ⟨w, rfl⟩
                exact norm_nonneg _
              exact ciInf_le hbdd ⟨_, (hproj y).1⟩
            have hplip : ∀ y z, ‖proj X y - proj X z‖ ≤ ‖y - z‖ := by
              intro y z
              have h1 := hvi y (proj X z) (hproj z).1
              have h2 := hvi z (proj X y) (hproj y).1
              have h3 : ‖proj X y - proj X z‖ ^ 2 ≤ inner ℝ (y - z) (proj X y - proj X z) := by
                rw [← real_inner_self_eq_norm_sq]
                have e1 : inner ℝ (y - proj X y) (proj X z - proj X y) + inner ℝ (z - proj X z) (proj X y - proj X z)
                    = inner ℝ (proj X y - proj X z) (proj X y - proj X z) - inner ℝ (y - z) (proj X y - proj X z) := by
                  simp only [inner_sub_left, inner_sub_right, real_inner_comm]; ring
                linarith
              have h4 := real_inner_le_norm (y - z) (proj X y - proj X z)
              by_cases h0 : ‖proj X y - proj X z‖ = 0
              · rw [h0]; exact norm_nonneg _
              · have hpos : 0 < ‖proj X y - proj X z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
                nlinarith
            have hEform : ∀ xs y, energyAt X xs y = ‖y - xs‖ ^ 2 - ‖y - proj X y‖ ^ 2 := by
              intro xs y
              simp only [energyAt, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, real_inner_comm]
              ring
            have hEnn : ∀ xs ∈ X, ∀ y, 0 ≤ energyAt X xs y := by
              intro xs hxs y
              rw [hEform]
              have := (hproj y).2 xs hxs
              nlinarith [norm_nonneg (y - proj X y)]
            have hEup : ∀ xs y z, energyAt X xs z - energyAt X xs y ≤ 2 * inner ℝ (z - y) (proj X z - xs) := by
              intro xs y z
              rw [hEform, hEform]
              have h := (hproj y).2 (proj X z) (hproj z).1
              have h' : ‖y - proj X y‖ ^ 2 ≤ ‖y - proj X z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
              have e : ‖z - xs‖ ^ 2 - ‖y - xs‖ ^ 2 - ‖z - proj X z‖ ^ 2 + ‖y - proj X z‖ ^ 2
                  = 2 * inner ℝ (z - y) (proj X z - xs) := by
                simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, real_inner_comm]; ring
              linarith
            have hElo : ∀ xs y z, 2 * inner ℝ (z - y) (proj X y - xs) ≤ energyAt X xs z - energyAt X xs y := by
              intro xs y z
              rw [hEform, hEform]
              have h := (hproj z).2 (proj X y) (hproj y).1
              have h' : ‖z - proj X z‖ ^ 2 ≤ ‖z - proj X y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
              have e : ‖z - xs‖ ^ 2 - ‖y - xs‖ ^ 2 - ‖z - proj X y‖ ^ 2 + ‖y - proj X y‖ ^ 2
                  = 2 * inner ℝ (z - y) (proj X y - xs) := by
                simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, real_inner_comm]; ring
              linarith
            have hEderiv : ∀ xs y, HasFDerivAt (energyAt X xs)
                ((2 : ℝ) • innerSL ℝ (proj X y - xs)) y := by
              intro xs y
              rw [hasFDerivAt_iff_isLittleO_nhds_zero]
              rw [Asymptotics.isLittleO_iff]
              intro c hc
              have hev : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin d)), ‖h‖ ≤ c / 2 :=
                Filter.eventually_of_mem (Metric.closedBall_mem_nhds 0 (by positivity : 0 < c / 2))
                  (fun h hh => by simpa using hh)
              filter_upwards [hev] with h hh
              have u := hEup xs y (y + h)
              have l := hElo xs y (y + h)
              have hl := hplip (y + h) y
              simp only [add_sub_cancel_left] at u l hl
              have key : inner ℝ h (proj X (y + h) - xs) - inner ℝ h (proj X y - xs)
                  = inner ℝ h (proj X (y + h) - proj X y) := by
                rw [← inner_sub_right]; congr 1; abel
              have hb := abs_real_inner_le_norm h (proj X (y + h) - proj X y)
              have hb2 : |inner ℝ h (proj X (y + h) - proj X y)| ≤ ‖h‖ * ‖h‖ :=
                hb.trans (mul_le_mul_of_nonneg_left hl (norm_nonneg _))
              simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs]
              rw [real_inner_comm h (proj X y - xs)]
              rw [abs_le] at hb2 ⊢
              have hn := norm_nonneg h
              have hm := mul_le_mul_of_nonneg_right hh hn
              constructor <;> nlinarith
            have hEc : ∀ xs, Continuous (energyAt X xs) := fun xs =>
              continuous_iff_continuousAt.2 fun y => (hEderiv xs y).continuousAt
            have hpc : Continuous (proj X) :=
              (LipschitzWith.of_dist_le_mul fun y z => by
                simpa [dist_eq_norm] using hplip y z : LipschitzWith 1 (proj X)).continuous
            have hmc : ContinuousOn (meanGrad F μ) X := by
              obtain ⟨L, hL⟩ := hA1.lipschitz
              exact hL.continuousOn
            have hVC : ∀ xs ∈ solutionSet F μ X, ∀ x ∈ X,
                0 ≤ inner ℝ (meanGrad F μ x) (x - xs) ∧
                  (inner ℝ (meanGrad F μ x) (x - xs) = 0 → x ∈ solutionSet F μ X) := by
              intro xs hxs x hx
              have hint : Integrable (stochGrad F x) μ := (hA1.memLp x hx).integrable one_le_two
              have e : ∫ ξ, inner ℝ (stochGrad F x ξ) (x - xs) ∂μ = inner ℝ (meanGrad F μ x) (x - xs) := by
                simp_rw [real_inner_comm (x - xs)]
                rw [integral_inner hint]
                rfl
              rw [← e]
              exact hA3 xs hxs x hx
            have hlip : ∃ K : ℝ, ∀ x ∈ X, ∀ x' ∈ X,
                |objective F μ x' - objective F μ x| ≤ K * ‖x' - x‖ := by
              obtain ⟨B, hB⟩ := hA1.second_moment
              refine ⟨1 + |B|, fun x hx x' hx' => ?_⟩
              obtain ⟨v, hv⟩ : ∃ v, v = x' - x := ⟨_, rfl⟩
              rw [← hv]
              -- bound on first moment of the gradient
              have hfirst : ∀ z ∈ X, ∫⁻ ξ, ENNReal.ofReal ‖stochGrad F z ξ‖ ∂μ ≤ ENNReal.ofReal (1 + |B|) := by
                intro z hz
                have hm := hA1.memLp z hz
                have hi1 : Integrable (stochGrad F z) μ := hm.integrable (by norm_num)
                have hi2 : Integrable (fun ξ => ‖stochGrad F z ξ‖ ^ 2) μ := hm.integrable_norm_pow' 
                rw [← ofReal_integral_eq_lintegral_ofReal hi1.norm (Eventually.of_forall fun _ => norm_nonneg _)]
                apply ENNReal.ofReal_le_ofReal
                have h1 : ∫ ξ, ‖stochGrad F z ξ‖ ∂μ ≤ ∫ ξ, (1 + ‖stochGrad F z ξ‖ ^ 2) ∂μ := by
                  apply integral_mono hi1.norm ((integrable_const _).add hi2)
                  intro ξ
                  simp only [Pi.add_apply]
                  nlinarith [sq_nonneg (‖stochGrad F z ξ‖ - 1), norm_nonneg (stochGrad F z ξ)]
                rw [integral_add (integrable_const _) hi2] at h1
                simp at h1
                linarith [hB z hz, le_abs_self B]
              obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
                γ = fun t => x + ((Set.projIcc (0:ℝ) 1 zero_le_one t : ℝ)) • v := ⟨_, rfl⟩
              have hγX : ∀ t, γ t ∈ X := fun t => by
                rw [hγdef, hv]; exact hXcv.add_smul_sub_mem hx hx' (Set.projIcc (0:ℝ) 1 zero_le_one t).2
              have hγc : Continuous γ := by
                simp only [hγdef]; fun_prop
              have hγeq : ∀ t ∈ Set.Icc (0:ℝ) 1, γ t = x + t • v := by
                intro t ht; simp only [hγdef, Set.projIcc_of_mem _ ht]
              have hraw : Measurable (fun q : ℝ × Ξ => stochGrad F (γ q.1) q.2) := by
                have h1 : Measurable (fun q : ℝ × Ξ => ((⟨γ q.1, hγX q.1⟩ : X), q.2)) :=
                  (Measurable.subtype_mk (hγc.measurable.comp measurable_fst)).prodMk measurable_snd
                exact hA1.measurable_grad.comp h1
              obtain ⟨G, hG⟩ : ∃ G : ℝ → Ξ → ENNReal, G = fun t ξ => ‖stochGrad F (γ t) ξ‖ₑ := ⟨_, rfl⟩
              have hGm : Measurable (Function.uncurry G) := hG ▸ hraw.enorm
              have hGm' : Measurable (Function.uncurry fun ξ t => G t ξ) := hGm.comp measurable_swap
              have hint_meas : Measurable (fun ξ => ∫⁻ t in Set.Icc (0:ℝ) 1, G t ξ) :=
                hGm'.lintegral_prod_right'
              have htot : ∫⁻ ξ, (∫⁻ t in Set.Icc (0:ℝ) 1, G t ξ) ∂μ ≤ ENNReal.ofReal (1 + |B|) := by
                rw [lintegral_lintegral_swap hGm'.aemeasurable]
                calc ∫⁻ t in Set.Icc (0:ℝ) 1, ∫⁻ ξ, G t ξ ∂μ
                    ≤ ∫⁻ t in Set.Icc (0:ℝ) 1, ENNReal.ofReal (1 + |B|) := by
                      apply lintegral_mono
                      intro t
                      have := hfirst (γ t) (hγX t)
                      simp only [hG]
                      simpa [ofReal_norm] using this
                  _ = ENNReal.ofReal (1 + |B|) := by simp
              have hfin : ∀ᵐ ξ ∂μ, ∫⁻ t in Set.Icc (0:ℝ) 1, G t ξ < ⊤ :=
                ae_lt_top hint_meas (ne_top_of_le_ne_top ENNReal.ofReal_ne_top htot)
              have hpt : ∀ᵐ ξ ∂μ, ‖F x' ξ - F x ξ‖ₑ ≤ ‖v‖ₑ * ∫⁻ t in Set.Icc (0:ℝ) 1, G t ξ := by
                filter_upwards [hfin, hA1.differentiable] with ξ hξfin hξd
                have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => F (x + t • v) ξ)
                    (inner ℝ (stochGrad F (x + t • v) ξ) v) t := by
                  intro t ht
                  rw [Set.uIcc_of_le zero_le_one] at ht
                  have hmem : x + t • v ∈ X := by rw [← hγeq t ht]; exact hγX t
                  have hg := (hξd _ hmem).hasGradientAt
                  have hp : HasDerivAt (fun t : ℝ => x + t • v) v t := by
                    simpa using ((hasDerivAt_id t).smul_const v).const_add x
                  have := hg.hasFDerivAt.comp_hasDerivAt t hp
                  have e : inner ℝ (stochGrad F (x + t • v) ξ) v =
                      (InnerProductSpace.toDual ℝ _ (gradient (fun y => F y ξ) (x + t • v))) v := rfl
                  rw [e]
                  exact this
                have hm : Measurable (fun t => stochGrad F (γ t) ξ) :=
                  hraw.comp (measurable_id.prodMk measurable_const)
                have hint : IntervalIntegrable (fun t : ℝ => inner ℝ (stochGrad F (x + t • v) ξ) v) volume 0 1 := by
                  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
                  have hI : Integrable (fun t => stochGrad F (γ t) ξ) (volume.restrict (Set.Icc (0:ℝ) 1)) :=
                    ⟨hm.aestronglyMeasurable, by rw [hasFiniteIntegral_iff_enorm]; simpa [hG] using hξfin⟩
                  have : IntegrableOn (fun t => inner ℝ (stochGrad F (γ t) ξ) v) (Set.Icc (0:ℝ) 1) := by
                    refine (hI.norm.mul_const ‖v‖).mono' ?_ ?_
                    · exact (hm.inner measurable_const).aestronglyMeasurable
                    · exact Eventually.of_forall fun t => by
                        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (stochGrad F (γ t) ξ) v
                  exact this.congr_fun (fun t ht => by simp only [hγeq t ht]) measurableSet_Icc
                have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
                have hx1 : x + (1:ℝ) • v = x' := by rw [hv]; simp
                simp only [hx1, zero_smul, add_zero] at hFTC
                rw [← hFTC, intervalIntegral.integral_of_le zero_le_one]
                calc ‖∫ t in Set.Ioc (0:ℝ) 1, inner ℝ (stochGrad F (x + t • v) ξ) v‖ₑ
                    ≤ ∫⁻ t in Set.Ioc (0:ℝ) 1, ‖inner ℝ (stochGrad F (x + t • v) ξ) v‖ₑ :=
                      enorm_integral_le_lintegral_enorm _
                  _ ≤ ∫⁻ t in Set.Ioc (0:ℝ) 1, ‖v‖ₑ * G t ξ := by
                      refine setLIntegral_mono' measurableSet_Ioc (fun t ht => ?_)
                      rw [hG]
                      simp only
                      rw [hγeq t ⟨ht.1.le, ht.2⟩, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
                        ← ENNReal.ofReal_mul (norm_nonneg _)]
                      apply ENNReal.ofReal_le_ofReal
                      rw [Real.norm_eq_abs, mul_comm]
                      exact abs_real_inner_le_norm _ _
                  _ ≤ ∫⁻ t in Set.Icc (0:ℝ) 1, ‖v‖ₑ * G t ξ := lintegral_mono_set Set.Ioc_subset_Icc_self
                  _ = ‖v‖ₑ * ∫⁻ t in Set.Icc (0:ℝ) 1, G t ξ := lintegral_const_mul' _ _ enorm_ne_top
              have hdiff : objective F μ x' - objective F μ x = ∫ ξ, (F x' ξ - F x ξ) ∂μ := by
                unfold objective
                rw [integral_sub (hA1.integrable x' hx') (hA1.integrable x hx)]
              have hE : ‖objective F μ x' - objective F μ x‖ₑ ≤ ENNReal.ofReal (‖v‖ * (1 + |B|)) := by
                rw [hdiff]
                calc ‖∫ ξ, (F x' ξ - F x ξ) ∂μ‖ₑ ≤ ∫⁻ ξ, ‖F x' ξ - F x ξ‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
                  _ ≤ ∫⁻ ξ, ‖v‖ₑ * (∫⁻ t in Set.Icc (0:ℝ) 1, G t ξ) ∂μ := lintegral_mono_ae hpt
                  _ = ‖v‖ₑ * ∫⁻ ξ, (∫⁻ t in Set.Icc (0:ℝ) 1, G t ξ) ∂μ := lintegral_const_mul' _ _ enorm_ne_top
                  _ ≤ ‖v‖ₑ * ENNReal.ofReal (1 + |B|) := by gcongr
                  _ = ENNReal.ofReal (‖v‖ * (1 + |B|)) := by
                      rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
              rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hE
              rw [Real.norm_eq_abs] at hE
              linarith [hE]
            have hfc : ContinuousOn (objective F μ) X := by
              obtain ⟨K, hK⟩ := hlip
              intro x hx
              rw [Metric.continuousWithinAt_iff]
              intro e he
              refine ⟨e / (|K| + 1), by positivity, fun {x'} hx' hd => ?_⟩
              rw [Real.dist_eq]
              have h1 := hK x hx x' hx'
              rw [dist_eq_norm] at hd
              have h2 : K * ‖x' - x‖ ≤ |K| * ‖x' - x‖ :=
                mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _)
              have h3 : |K| * ‖x' - x‖ < e := by
                have h4 : (|K| + 1) * ‖x' - x‖ < e := by
                  rw [lt_div_iff₀ (by positivity)] at hd; linarith
                nlinarith [norm_nonneg (x' - x), abs_nonneg K]
              linarith
            set S := solutionSet F μ X with hSdef
            have hSX : S ⊆ X := fun x hx => hx.1
            have hSclosed : IsClosed S := by
              have : S = ⋂ z ∈ X, (X ∩ objective F μ ⁻¹' Set.Iic (objective F μ z)) := by
                ext x
                simp only [hSdef, solutionSet, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_inter_iff,
                  Set.mem_preimage, Set.mem_Iic]
                constructor
                · rintro ⟨hx, h⟩ z hz; exact ⟨hx, h z hz⟩
                · intro h
                  obtain ⟨z0, hz0⟩ := hXne
                  exact ⟨(h z0 hz0).1, fun z hz => (h z hz).2⟩
              rw [this]
              exact isClosed_biInter fun z _ => hfc.preimage_isClosed_of_isClosed hXc.isClosed isClosed_Iic
            have hSc : IsCompact S := hXc.of_isClosed_subset hSclosed hSX
            have hSne : S.Nonempty := by
              obtain ⟨x, hx, hmin⟩ := hXc.exists_isMinOn hXne hfc
              exact ⟨x, hx, fun z hz => hmin hz⟩
            have hbdd : ∀ z, BddBelow (Set.range fun xs : S => energyAt X (xs : EuclideanSpace ℝ (Fin d)) z) := by
              intro z
              refine ⟨0, ?_⟩
              rintro _ ⟨xs, rfl⟩
              exact hEnn xs (hSX xs.2) z
            have hEle : ∀ xs ∈ S, ∀ z, energy X S z ≤ energyAt X xs z := fun xs hxs z =>
              ciInf_le (hbdd z) ⟨xs, hxs⟩
            have hEge : ∀ z c, (∀ xs ∈ S, c ≤ energyAt X xs z) → c ≤ energy X S z := by
              intro z c h
              have : Nonempty S := ⟨⟨_, hSne.some_mem⟩⟩
              exact le_ciInf fun xs => h xs xs.2
            have hEc' : ∀ z, Continuous fun xs => energyAt X xs z := by
              intro z
              simp_rw [hEform]
              fun_prop
            have hEatt : ∀ z, ∃ xs ∈ S, energy X S z = energyAt X xs z := by
              intro z
              obtain ⟨xs, hxs, hmin⟩ := hSc.exists_isMinOn hSne (hEc' z).continuousOn
              exact ⟨xs, hxs, le_antisymm (hEle xs hxs z) (hEge z _ fun x hx => hmin hx)⟩
            set γ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) :=
              fun y τ => Pf (Real.toNNReal τ) y with hγdef
            have hγc : ∀ y, Continuous (γ y) := fun y =>
              Pf.continuous continuous_real_toNNReal continuous_const
            have hγt : ∀ y (t : ℝ≥0), γ y (t : ℝ) = Pf t y := by
              intro y t; simp [hγdef]
            have hγd : ∀ y s, 0 ≤ s → HasDerivWithinAt (γ y) (-meanGrad F μ (proj X (γ y s))) (Set.Ici s) s := by
              intro y s hs
              have h := hP y (Real.toNNReal s)
              rw [Real.coe_toNNReal _ hs] at h
              exact h
            have hdecr : ∀ xs ∈ S, ∀ y (a b c : ℝ), 0 ≤ a → a ≤ b →
                (∀ s ∈ Set.Ico a b, c ≤ inner ℝ (meanGrad F μ (proj X (γ y s))) (proj X (γ y s) - xs)) →
                energyAt X xs (γ y b) ≤ energyAt X xs (γ y a) - 2 * c * (b - a) := by
              intro xs hxs y a b c ha hab hc
              have key := image_le_of_deriv_right_le_deriv_boundary
                (f := fun τ => energyAt X xs (γ y τ))
                (f' := fun s => ((2 : ℝ) • innerSL ℝ (proj X (γ y s) - xs)) (-meanGrad F μ (proj X (γ y s))))
                (a := a) (b := b)
                ((hEc xs).comp (hγc y)).continuousOn
                (fun s hs => (hEderiv xs (γ y s)).comp_hasDerivWithinAt s (hγd y s (ha.trans hs.1)))
                (B := fun s => energyAt X xs (γ y a) - 2 * c * (s - a))
                (B' := fun _ => -(2 * c * 1))
                (by simp) (by fun_prop)
                (fun s _ => (((hasDerivAt_id s).sub_const a).const_mul (2 * c)).const_sub _ |>.hasDerivWithinAt)
                (by
                  intro s hs
                  have := hc s hs
                  simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul, inner_neg_right]
                  rw [real_inner_comm]
                  linarith)
                (Set.right_mem_Icc.2 hab)
              simpa using key
            have hgc : ∀ y xs, Continuous fun s => inner ℝ (meanGrad F μ (proj X (γ y s))) (proj X (γ y s) - xs) := by
              intro y xs
              have h1 : Continuous fun s => meanGrad F μ (proj X (γ y s)) :=
                hmc.comp_continuous (hpc.comp (hγc y)) fun s => (hproj _).1
              exact h1.inner ((hpc.comp (hγc y)).sub continuous_const)
            have hmono : ∀ y (a b : ℝ), 0 ≤ a → a ≤ b → energy X S (γ y b) ≤ energy X S (γ y a) := by
              intro y a b ha hab
              refine hEge _ _ fun xs hxs => ?_
              have h := hdecr xs hxs y a b 0 ha hab fun s _ => (hVC xs hxs _ (hproj _).1).1
              have h2 := hEle xs hxs (γ y b)
              linarith
            refine ⟨?_, ?_⟩
            · intro y t t' htt' hnot
              obtain ⟨xs, hxs, hEq⟩ := hEatt (Pf t y)
              have hpos : 0 < inner ℝ (meanGrad F μ (proj X (γ y t))) (proj X (γ y t) - xs) := by
                rw [hγt]
                obtain ⟨h1, h2⟩ := hVC xs hxs _ (hproj (Pf t y)).1
                rcases h1.lt_or_eq with h | h
                · exact h
                · exact absurd (h2 h.symm) hnot
              set G0 := inner ℝ (meanGrad F μ (proj X (γ y t))) (proj X (γ y t) - xs)
              obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
                ((hgc y xs).continuousAt.eventually (lt_mem_nhds (half_lt_self hpos)) : ∀ᶠ s in 𝓝 (t : ℝ),
                  G0 / 2 < inner ℝ (meanGrad F μ (proj X (γ y s))) (proj X (γ y s) - xs))
              have htt'r : (t : ℝ) < t' := htt'
              set t1 := min (t' : ℝ) ((t : ℝ) + ε / 2)
              have ht1a : (t : ℝ) < t1 := lt_min htt'r (by linarith)
              have ht1b : t1 ≤ t' := min_le_left _ _
              have hA := hdecr xs hxs y t t1 (G0 / 2) t.2 ht1a.le (by
                intro s hs
                refine (hball ?_).le
                rw [Real.dist_eq, abs_lt]
                have : t1 ≤ (t : ℝ) + ε / 2 := min_le_right _ _
                constructor <;> linarith [hs.1, hs.2])
              have hB := hdecr xs hxs y t1 t' 0 (by linarith [t.2]) ht1b
                fun s _ => (hVC xs hxs _ (hproj _).1).1
              have hC := hEle xs hxs (Pf t' y)
              simp only [hγt] at hA hB
              rw [hEq]
              have : 0 < 2 * (G0 / 2) * (t1 - t) := by
                have := sub_pos.2 ht1a; positivity
              linarith
            · intro hrec δ hδ
              obtain ⟨ε, hε, hεE⟩ : ∃ ε > 0, ∀ z, δ / 2 ≤ energy X S z → ε ≤ Metric.infDist (proj X z) S := by
                by_contra hne
                push_neg at hne
                choose z hz1 hz2 using fun n : ℕ => hne (1 / ((n : ℝ) + 1)) (by positivity)
                have ht : Tendsto (fun n => Metric.infDist (proj X (z n)) S) atTop (𝓝 0) :=
                  squeeze_zero (fun n => Metric.infDist_nonneg) (fun n => (hz2 n).le)
                    tendsto_one_div_add_atTop_nhds_zero_nat
                have := ge_of_tendsto' (hrec z ht) hz1
                linarith
              obtain ⟨c, hc, hcK⟩ : ∃ c > 0, ∀ x ∈ X, ε ≤ Metric.infDist x S → ∀ xs ∈ S,
                  c ≤ inner ℝ (meanGrad F μ x) (x - xs) := by
                set K := X ∩ {x | ε ≤ Metric.infDist x S}
                have hK : IsCompact K :=
                  hXc.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
                by_cases hne : (K ×ˢ S).Nonempty
                · have hcont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
                      inner ℝ (meanGrad F μ q.1) (q.1 - q.2)) (K ×ˢ S) := by
                    have h1 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
                        meanGrad F μ q.1) (K ×ˢ S) :=
                      hmc.comp continuousOn_fst fun q hq => hq.1.1
                    exact h1.inner (continuousOn_fst.sub continuousOn_snd)
                  obtain ⟨q, hq, hmin⟩ := (hK.prod hSc).exists_isMinOn hne hcont
                  refine ⟨inner ℝ (meanGrad F μ q.1) (q.1 - q.2), ?_, fun x hx hxe xs hxs =>
                    hmin (show (x, xs) ∈ K ×ˢ S from ⟨⟨hx, hxe⟩, hxs⟩)⟩
                  obtain ⟨h1, h2⟩ := hVC q.2 hq.2 q.1 hq.1.1
                  rcases h1.lt_or_eq with h | h
                  · exact h
                  · have := Metric.infDist_zero_of_mem (h2 h.symm)
                    have := hq.1.2
                    simp only [Set.mem_setOf_eq] at this
                    linarith
                · refine ⟨1, one_pos, fun x hx hxe xs hxs => absurd ⟨(x, xs), ⟨⟨hx, hxe⟩, hxs⟩⟩ hne⟩
              refine ⟨Real.toNNReal (δ / (4 * c)), Real.toNNReal_pos.2 (by positivity), ?_⟩
              intro t hT y hE
              have hTr : δ / (4 * c) ≤ (t : ℝ) := by
                have := (Real.toNNReal_le_iff_le_coe).1 hT
                exact this
              rw [← hγt] at hE ⊢
              have hy0 : γ y 0 = y := by simp [hγdef]
              have hall : ∀ xs ∈ S, energy X S (γ y t) + 2 * c * t ≤ energyAt X xs y := by
                intro xs hxs
                have h := hdecr xs hxs y 0 t c le_rfl t.2 (by
                  intro s hs
                  refine hcK _ (hproj _).1 (hεE _ ?_) xs hxs
                  exact hE.trans (hmono y s t hs.1 hs.2.le))
                rw [hy0] at h
                have h2 := hEle xs hxs (γ y t)
                linarith
              have h3 := hEge y _ hall
              have h4 : δ / 2 ≤ 2 * c * t := by
                have : 2 * c * (δ / (4 * c)) = δ / 2 := by field_simp; ring
                nlinarith
              linarith
