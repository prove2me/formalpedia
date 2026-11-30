-- Prove2me | solution 1 for RegMT.Classif.Supplement.theorem_3_9
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:27:58.509783+00:00
-- url     : https://prove2.me/submissions/a170dfe4-7862-44eb-b1e2-fe17b3efd990

import Mathlib
import Definitions.hex_fc.hex_d2.Def_RegMT_Classif_Supplement_Perturbation

open scoped ENNReal

open RegMT
open RegMT.Classif
open RegMT.Classif.Supplement

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n N : ℕ}
    (e : E ≃L[ℝ] (Fin n → ℝ) × ℝ) (hN : 0 < N) (z : Fin N → E)
    (L : ℝ → ℝ) (hconvex : ConvexOn ℝ Set.univ L) (hnonneg : ∀ t, 0 ≤ L t)
    (hlip : ∃ K, LipschitzWith K L) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∀ w : Fin n → ℝ,
      robustReg z L (RegMT.Regress.pairing e w) ρ ≤
        normRisk Set.univ z ρ (fun ξ => L (RegMT.Regress.pairing e w ξ)) ∧
      (MinimalDispersion e z L →
        normRisk Set.univ z ρ (fun ξ => L (RegMT.Regress.pairing e w ξ)) =
          robustReg z L (RegMT.Regress.pairing e w) ρ) := by
            intro w
            set r := RegMT.Regress.pairing e w with hr
            have hNpos : (0:ℝ) < N := by exact_mod_cast hN
            have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
            have hconv : ∀ g : Fin N → ℝ, (∀ i, 0 ≤ g i) →
                (N:ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (g i) = ENNReal.ofReal ((N:ℝ)⁻¹ * ∑ i, g i) := by
              intro g hg
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun i _ => hg i),
                ENNReal.ofReal_inv_of_pos hNpos, ENNReal.ofReal_natCast]
            obtain ⟨K, hK⟩ := hlip
            have hLc : Continuous L := hK.continuous
            have hfm : Measurable (fun ξ : E => ENNReal.ofReal (L (r ξ))) :=
              (ENNReal.continuous_ofReal.comp (hLc.comp r.continuous)).measurable
            have hemp : ∀ g : E → ℝ≥0∞, ∀ y : Fin N → E,
                ∫⁻ ξ, g ξ ∂(WassersteinDRO.Duality.empiricalDistribution y)
                  = (N:ℝ≥0∞)⁻¹ * ∑ i, g (y i) := by
              intro g y
              simp [WassersteinDRO.Duality.empiricalDistribution, MeasureTheory.lintegral_smul_measure,
                MeasureTheory.lintegral_finsetSum_measure, MeasureTheory.lintegral_dirac]
            have part1 : robustReg z L r ρ ≤ normRisk Set.univ z ρ (fun ξ => L (r ξ)) := by
              refine iSup₂_le fun d hd => ?_
              set Q := WassersteinDRO.Duality.empiricalDistribution (fun i => z i + d i) with hQ
              have hQmem : Q ∈ WassersteinDRO.Duality.ambiguitySet ρ 1 Set.univ
                  (WassersteinDRO.Duality.empiricalDistribution z) := by
                refine ⟨?_, by simp, ?_⟩
                · simp [hQ, WassersteinDRO.Duality.empiricalDistribution, hN0]
                  exact ENNReal.inv_mul_cancel hN0 (ENNReal.natCast_ne_top N)
                · unfold WassersteinDRO.Duality.wassersteinDistance
                  rw [div_one, ENNReal.rpow_one]
                  let π : MeasureTheory.Measure (E × E) :=
                    (N:ℝ≥0∞)⁻¹ • ∑ i, MeasureTheory.Measure.dirac (z i + d i, z i)
                  have h1 : π.map Prod.fst = Q := by
                    ext s hs
                    rw [MeasureTheory.Measure.map_apply measurable_fst hs]
                    simp [π, hQ, WassersteinDRO.Duality.empiricalDistribution, Set.indicator, Set.mem_preimage]
                    rfl
                  have h2 : π.map Prod.snd = WassersteinDRO.Duality.empiricalDistribution z := by
                    ext s hs
                    rw [MeasureTheory.Measure.map_apply measurable_snd hs]
                    simp [π, WassersteinDRO.Duality.empiricalDistribution, Set.indicator, Set.mem_preimage]
                    rfl
                  refine (iInf₂_le π ⟨h1, h2⟩).trans ?_
                  have : ∫⁻ x : E × E, ENNReal.ofReal (‖x.1 - x.2‖ ^ (1:ℝ)) ∂π
                      = (N:ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal ‖d i‖ := by
                    simp [π, MeasureTheory.lintegral_smul_measure,
                      MeasureTheory.lintegral_finsetSum_measure, MeasureTheory.lintegral_dirac]
                  rw [this, hconv _ (fun i => norm_nonneg _)]
                  exact ENNReal.ofReal_le_ofReal hd
              refine le_trans ?_ (le_iSup₂_of_le Q hQmem le_rfl)
              unfold expected
              rw [hemp, hconv _ (fun i => hnonneg _)]
            refine ⟨part1, fun hMD => le_antisymm ?_ part1⟩
            obtain ⟨i, t, ht, hLip⟩ := hMD w
            have hLreal : ∀ a b : ℝ, |L a - L b| ≤ |t| * |a - b| := by
              intro a b
              rcases eq_or_ne a b with hab | hab
              · simp [hab]
              · have hle : ENNReal.ofReal (|L a - L b| / ‖a - b‖) ≤ ENNReal.ofReal |t| := by
                  rw [hLip]
                  unfold WassersteinDRO.Duality.lipschitzModulus
                  exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hab le_rfl))
                rw [ENNReal.ofReal_le_ofReal_iff (abs_nonneg _), Real.norm_eq_abs,
                  div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hab))] at hle
                exact hle
            have htan : ∀ s, L (r (z i)) + t * (s - r (z i)) ≤ L s := by
              intro s
              rcases lt_trichotomy s (r (z i)) with hs | hs | hs
              · have := hconvex.slope_le_of_hasDerivAt (Set.mem_univ s) (Set.mem_univ _) hs ht
                rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hs)] at this
                nlinarith
              · simp [hs]
              · have := hconvex.le_slope_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ s) hs ht
                rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hs)] at this
                nlinarith
            have hv : ∃ v : E, ‖v‖ ≤ 1 ∧ ‖r‖ ≤ r v := by
              obtain ⟨v, hvmem, hvmax⟩ := (isCompact_closedBall (0:E) 1).exists_isMaxOn
                (Metric.nonempty_closedBall.mpr zero_le_one) r.continuous.continuousOn
              refine ⟨v, by simpa using hvmem, ?_⟩
              have h0 : r 0 ≤ r v := isMaxOn_iff.mp hvmax _ (Metric.mem_closedBall_self zero_le_one)
              rw [map_zero] at h0
              refine r.opNorm_le_bound h0 (fun x => ?_)
              rcases eq_or_ne x 0 with hx | hx
              · simp [hx]
              · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
                have m1 : ‖x‖⁻¹ • x ∈ Metric.closedBall (0:E) 1 := by
                  simp [norm_smul, hxn.ne']
                have m2 : -(‖x‖⁻¹ • x) ∈ Metric.closedBall (0:E) 1 := by
                  simp [norm_smul, hxn.ne']
                have e1 := isMaxOn_iff.mp hvmax _ m1
                have e2 := isMaxOn_iff.mp hvmax _ m2
                simp only [map_smul, map_neg, smul_eq_mul] at e1 e2
                have f1 := (inv_mul_le_iff₀ hxn).mp e1
                have f2 := (inv_mul_le_iff₀ hxn).mp (by linarith : ‖x‖⁻¹ * (-r x) ≤ r v)
                rw [Real.norm_eq_abs, abs_le]
                constructor <;> nlinarith
            set emp := (N:ℝ)⁻¹ * ∑ j, L (r (z j)) with hemp_def
            obtain ⟨v, hv1, hv2⟩ := hv
            have hlow : ENNReal.ofReal (emp + |t| * ‖r‖ * ρ) ≤ robustReg z L r ρ := by
              set u : E := if 0 ≤ t then v else -v with hu
              have hu1 : ‖u‖ ≤ 1 := by by_cases h : 0 ≤ t <;> simp [u, h, hv1]
              have hu2 : t * r u = |t| * r v := by
                by_cases h : 0 ≤ t
                · simp [u, h, abs_of_nonneg h]
                · simp [u, h, abs_of_neg (not_le.mp h)]
              set x : E := ((N:ℝ) * ρ) • u with hx
              set d : Fin N → E := Pi.single i x with hd
              have hdn : ∑ j, ‖d j‖ = ‖x‖ := by
                rw [Finset.sum_eq_single i]
                · simp [d]
                · intro j _ hj; simp [d, Pi.single_eq_of_ne hj]
                · simp
              have hdL : ∑ j, (L (r (z j + d j)) - L (r (z j))) = L (r (z i + x)) - L (r (z i)) := by
                rw [Finset.sum_eq_single i]
                · simp [d]
                · intro j _ hj; simp [d, Pi.single_eq_of_ne hj]
                · simp
              have hdc : (N:ℝ)⁻¹ * ∑ j, ‖d j‖ ≤ ρ := by
                rw [hdn, hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
                have : (N:ℝ)⁻¹ * ((N:ℝ) * ρ * ‖u‖) = ρ * ‖u‖ := by field_simp
                rw [this]
                nlinarith
              unfold robustReg
              refine le_iSup₂_of_le d hdc ?_
              apply ENNReal.ofReal_le_ofReal
              have hkey : (N:ℝ) * ρ * (|t| * ‖r‖) ≤ L (r (z i + x)) - L (r (z i)) := by
                have h1 := htan (r (z i + x))
                have h2 : r (z i + x) - r (z i) = (N:ℝ) * ρ * r u := by
                  rw [map_add, hx, map_smul, smul_eq_mul]; ring
                rw [h2] at h1
                have h3 : t * ((N:ℝ) * ρ * r u) = (N:ℝ) * ρ * (|t| * r v) := by rw [← hu2]; ring
                have h4 : (N:ℝ) * ρ * (|t| * ‖r‖) ≤ (N:ℝ) * ρ * (|t| * r v) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  exact mul_le_mul_of_nonneg_left hv2 (abs_nonneg t)
                linarith
              have hsum : ∑ j, L (r (z j + d j)) = ∑ j, L (r (z j)) + (L (r (z i + x)) - L (r (z i))) := by
                rw [← hdL, ← Finset.sum_add_distrib]
                congr 1; ext j; ring
              rw [hsum, mul_add, hemp_def]
              have : (N:ℝ)⁻¹ * ((N:ℝ) * ρ * (|t| * ‖r‖)) = |t| * ‖r‖ * ρ := by field_simp
              have h5 := mul_le_mul_of_nonneg_left hkey (inv_nonneg.mpr hNpos.le)
              linarith
            unfold normRisk
            refine iSup₂_le fun Q hQ => ?_
            obtain ⟨_, -, hW⟩ := hQ
            unfold WassersteinDRO.Duality.wassersteinDistance at hW
            rw [div_one, ENNReal.rpow_one] at hW
            set Kc := ENNReal.ofReal (|t| * ‖r‖) with hKc
            have key : ∀ π : MeasureTheory.Measure (E × E), π.map Prod.fst = Q ∧
                π.map Prod.snd = WassersteinDRO.Duality.empiricalDistribution z →
                expected Q (fun ξ => L (r ξ)) ≤ ENNReal.ofReal emp +
                  Kc * ∫⁻ x : E × E, ENNReal.ofReal (‖x.1 - x.2‖ ^ (1:ℝ)) ∂π := by
              rintro π ⟨h1, h2⟩
              unfold expected
              rw [← h1, MeasureTheory.lintegral_map hfm measurable_fst]
              have hpt : ∀ p : E × E, ENNReal.ofReal (L (r p.1)) ≤ ENNReal.ofReal (L (r p.2)) +
                  Kc * ENNReal.ofReal (‖p.1 - p.2‖ ^ (1:ℝ)) := by
                intro p
                rw [Real.rpow_one, hKc, ← ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_add (hnonneg _) (by positivity)]
                apply ENNReal.ofReal_le_ofReal
                have h1 := hLreal (r p.1) (r p.2)
                have h2 : |r p.1 - r p.2| ≤ ‖r‖ * ‖p.1 - p.2‖ := by
                  rw [← map_sub, ← Real.norm_eq_abs]; exact r.le_opNorm _
                have h3 := (abs_le.mp h1).2
                nlinarith [abs_nonneg t, mul_le_mul_of_nonneg_left h2 (abs_nonneg t)]
              have hm := MeasureTheory.lintegral_map hfm measurable_snd (μ := π)
              rw [h2, hemp, hconv _ (fun j => hnonneg _)] at hm
              calc ∫⁻ p, ENNReal.ofReal (L (r p.1)) ∂π
                  ≤ ∫⁻ p, (ENNReal.ofReal (L (r p.2)) + Kc * ENNReal.ofReal (‖p.1 - p.2‖ ^ (1:ℝ))) ∂π :=
                    MeasureTheory.lintegral_mono hpt
                _ = ∫⁻ p, ENNReal.ofReal (L (r p.2)) ∂π +
                      Kc * ∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ (1:ℝ)) ∂π := by
                    rw [MeasureTheory.lintegral_add_left (f := fun p : E × E => ENNReal.ofReal (L (r p.2)))
                        (hfm.comp measurable_snd),
                      MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                _ = _ := by
                    congr 1
                    rw [hm]
            have hexists : ∃ π : MeasureTheory.Measure (E × E), π.map Prod.fst = Q ∧
                π.map Prod.snd = WassersteinDRO.Duality.empiricalDistribution z := by
              by_contra hne
              push Not at hne
              have htop : (⨅ (π : MeasureTheory.Measure (E × E)) (_ : π.map Prod.fst = Q ∧
                  π.map Prod.snd = WassersteinDRO.Duality.empiricalDistribution z),
                  ∫⁻ x : E × E, ENNReal.ofReal (‖x.1 - x.2‖ ^ (1:ℝ)) ∂π) = ⊤ := by
                simp only [iInf_eq_top]
                intro π h
                exact absurd h.2 (hne π h.1)
              rw [htop] at hW
              simp at hW
            calc expected Q (fun ξ => L (r ξ))
                ≤ ENNReal.ofReal emp + Kc * (⨅ (π : MeasureTheory.Measure (E × E))
                    (_ : π.map Prod.fst = Q ∧
                      π.map Prod.snd = WassersteinDRO.Duality.empiricalDistribution z),
                    ∫⁻ x : E × E, ENNReal.ofReal (‖x.1 - x.2‖ ^ (1:ℝ)) ∂π) := by
                  by_cases hK0 : Kc = 0
                  · obtain ⟨π, hπ⟩ := hexists
                    have := key π hπ
                    simpa [hK0] using this
                  · rw [ENNReal.mul_iInf_of_ne hK0 ENNReal.ofReal_ne_top, ENNReal.add_iInf]
                    refine le_iInf fun π => ?_
                    rw [ENNReal.mul_iInf_of_ne hK0 ENNReal.ofReal_ne_top, ENNReal.add_iInf]
                    exact le_iInf fun hπ => key π hπ
              _ ≤ ENNReal.ofReal emp + Kc * ENNReal.ofReal ρ := by gcongr
              _ = ENNReal.ofReal (emp + |t| * ‖r‖ * ρ) := by
                  rw [hKc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
                    (mul_nonneg (inv_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun j _ => hnonneg _))
                    (by positivity)]
              _ ≤ robustReg z L r ρ := hlow
