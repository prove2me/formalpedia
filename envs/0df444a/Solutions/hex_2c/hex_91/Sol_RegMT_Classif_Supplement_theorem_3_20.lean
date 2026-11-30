-- Prove2me | solution 1 for RegMT.Classif.Supplement.theorem_3_20
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:28:35.007307+00:00
-- url     : https://prove2.me/submissions/710b1185-e0ff-4a45-bc8b-95352929fbac

import Mathlib
import Definitions.hex_fc.hex_d2.Def_RegMT_Classif_Supplement_Perturbation

open scoped ENNReal

open RegMT
open RegMT.Classif
open RegMT.Classif.Supplement

theorem solution {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {N : ℕ}
    (hN : 0 < N) (x : Fin N → V) (y : Fin N → Bool) (L : ℝ → ℝ)
    (hconvex : ConvexOn ℝ Set.univ L) (hnonneg : ∀ t, 0 ≤ L t)
    (hlip : ∃ K, LipschitzWith K L) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∀ w : V →L[ℝ] ℝ,
      robustClass x y L w ρ ≤ costRisk labelPreservingCost Set.univ (fun i => (x i, y i)) ρ
        (fun ξ => L (DRLogReg.Reformulation.sgn ξ.2 * w ξ.1)) ∧
      (Nonseparability x y L →
        costRisk labelPreservingCost Set.univ (fun i => (x i, y i)) ρ
          (fun ξ => L (DRLogReg.Reformulation.sgn ξ.2 * w ξ.1)) =
            robustClass x y L w ρ) := by
              intro w
              obtain ⟨K, hK⟩ := hlip
              have hNr : (0 : ℝ) < N := by exact_mod_cast hN
              have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
              have hsgn : ∀ b : Bool, |DRLogReg.Reformulation.sgn b| = 1 := by
                intro b; cases b <;> simp [DRLogReg.Reformulation.sgn]
              have hsgn2 : ∀ b : Bool, DRLogReg.Reformulation.sgn b * DRLogReg.Reformulation.sgn b = 1 := by
                intro b; cases b <;> simp [DRLogReg.Reformulation.sgn]
              set f : V × Bool → ℝ := fun ξ => L (DRLogReg.Reformulation.sgn ξ.2 * w ξ.1) with hf
              have hfm : Measurable (fun ξ : V × Bool => ENNReal.ofReal (f ξ)) := by
                have h1 : Measurable (fun ξ : V × Bool => DRLogReg.Reformulation.sgn ξ.2) :=
                  (measurable_of_countable DRLogReg.Reformulation.sgn).comp measurable_snd
                have h2 : Measurable (fun ξ : V × Bool => w ξ.1) := w.continuous.measurable.comp measurable_fst
                exact (hK.continuous.measurable.comp (h1.mul h2)).ennreal_ofReal
              -- integral against an empirical distribution
              have hemp : ∀ (z : Fin N → V × Bool) (g : V × Bool → ℝ≥0∞),
                  ∫⁻ ξ, g ξ ∂(WassersteinDRO.Duality.empiricalDistribution z) = (N : ℝ≥0∞)⁻¹ * ∑ i, g (z i) := by
                intro z g
                unfold WassersteinDRO.Duality.empiricalDistribution
                rw [MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_finsetSum_measure]
                simp [MeasureTheory.lintegral_dirac]
              have hempR : ∀ (z : Fin N → V × Bool),
                  (N : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (f (z i)) = ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i, f (z i)) := by
                intro z
                rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun i _ => hnonneg _),
                  ENNReal.ofReal_inv_of_pos hNr, ENNReal.ofReal_natCast]
              set P := WassersteinDRO.Duality.empiricalDistribution (fun i => (x i, y i)) with hP
              have part1 : robustClass x y L w ρ ≤ costRisk labelPreservingCost Set.univ (fun i => (x i, y i)) ρ f := by
                unfold robustClass costRisk
                refine iSup₂_le fun d hd => ?_
                set Q := WassersteinDRO.Duality.empiricalDistribution (fun i => (x i + d i, y i)) with hQdef
                have hQ : Q ∈ costBall labelPreservingCost Set.univ P ρ := by
                  refine ⟨⟨?_⟩, by simp, ?_⟩
                  · rw [show Q Set.univ = ∫⁻ _, 1 ∂Q from (MeasureTheory.lintegral_one).symm, hQdef, hemp]
                    simp [ENNReal.inv_mul_cancel hN0 (ENNReal.natCast_ne_top N)]
                  · set π := WassersteinDRO.Duality.empiricalDistribution
                      (fun i => ((x i + d i, y i), (x i, y i))) with hπdef
                    have hmap : ∀ (g : (V × Bool) × (V × Bool) → V × Bool), Measurable g →
                        π.map g = WassersteinDRO.Duality.empiricalDistribution
                          (fun i => g ((x i + d i, y i), (x i, y i))) := by
                      intro g hg
                      simp only [π, WassersteinDRO.Duality.empiricalDistribution]
                      rw [MeasureTheory.Measure.map_smul, MeasureTheory.Measure.map_finset_sum hg.aemeasurable]
                      simp [MeasureTheory.Measure.map_dirac' hg]
                    refine iInf₂_le_of_le π ⟨hmap _ measurable_fst, hmap _ measurable_snd⟩ ?_
                    simp only [π, WassersteinDRO.Duality.empiricalDistribution]
                    rw [MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_finsetSum_measure]
                    simp only [MeasureTheory.lintegral_dirac, labelPreservingCost, if_true, add_sub_cancel_left,
                      smul_eq_mul]
                    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _), ← ENNReal.ofReal_natCast,
                      ← ENNReal.ofReal_inv_of_pos hNr, ← ENNReal.ofReal_mul (by positivity)]
                    exact ENNReal.ofReal_le_ofReal hd
                refine le_iSup₂_of_le Q hQ (le_of_eq ?_)
                unfold expected
                rw [hQdef, hemp, hempR]
              refine ⟨part1, fun hns => le_antisymm ?_ part1⟩
              obtain ⟨i, t, hder, ht⟩ := hns w
              set E : ℝ := (N:ℝ)⁻¹ * ∑ j, f (x j, y j) with hE
              have hE0 : 0 ≤ E := mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hnonneg _)
              have hLlip : ∀ p q, |L p - L q| ≤ |t| * |p - q| := by
                intro p q
                rcases eq_or_ne p q with rfl | hpq
                · simp
                have h1 : ENNReal.ofReal (|L p - L q| / ‖p - q‖) ≤ ENNReal.ofReal |t| := by
                  rw [ht]; unfold WassersteinDRO.Duality.lipschitzModulus
                  exact le_iSup₂_of_le p q (le_iSup_of_le hpq le_rfl)
                rw [ENNReal.ofReal_le_ofReal_iff (abs_nonneg _), Real.norm_eq_abs,
                  div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hpq))] at h1
                exact h1
              set C : ℝ≥0∞ := ENNReal.ofReal (|t| * ‖w‖) with hCdef
              have hpt : ∀ z1 z2 : V × Bool,
                  ENNReal.ofReal (f z1) ≤ ENNReal.ofReal (f z2) + C * labelPreservingCost z1 z2 := by
                rintro ⟨a1, b1⟩ ⟨a2, b2⟩
                unfold labelPreservingCost
                simp only
                split_ifs with hb
                · subst hb
                  have key : f (a1, b1) ≤ f (a2, b1) + |t| * ‖w‖ * ‖a1 - a2‖ := by
                    have h1 := hLlip (DRLogReg.Reformulation.sgn b1 * w a1) (DRLogReg.Reformulation.sgn b1 * w a2)
                    have h2 : |DRLogReg.Reformulation.sgn b1 * w a1 - DRLogReg.Reformulation.sgn b1 * w a2|
                        ≤ ‖w‖ * ‖a1 - a2‖ := by
                      rw [← mul_sub, abs_mul, hsgn, one_mul, ← map_sub, ← Real.norm_eq_abs]
                      exact w.le_opNorm _
                    have h3 : |t| * |DRLogReg.Reformulation.sgn b1 * w a1 - DRLogReg.Reformulation.sgn b1 * w a2|
                        ≤ |t| * (‖w‖ * ‖a1 - a2‖) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
                    simp only [hf]
                    nlinarith [le_abs_self (L (DRLogReg.Reformulation.sgn b1 * w a1) -
                      L (DRLogReg.Reformulation.sgn b1 * w a2))]
                  calc ENNReal.ofReal (f (a1, b1)) ≤ ENNReal.ofReal (f (a2, b1) + |t| * ‖w‖ * ‖a1 - a2‖) :=
                        ENNReal.ofReal_le_ofReal key
                    _ = _ := by
                      rw [ENNReal.ofReal_add (hnonneg _) (by positivity), ENNReal.ofReal_mul (by positivity)]
                · by_cases hC : C = 0
                  · have h0 : |t| * ‖w‖ = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hC) (by positivity)
                    have key : f (a1, b1) ≤ f (a2, b2) := by
                      have h1 := hLlip (DRLogReg.Reformulation.sgn b1 * w a1) (DRLogReg.Reformulation.sgn b2 * w a2)
                      have h2 : |DRLogReg.Reformulation.sgn b1 * w a1 - DRLogReg.Reformulation.sgn b2 * w a2|
                          ≤ ‖w‖ * ‖a1‖ + ‖w‖ * ‖a2‖ := by
                        calc _ ≤ |DRLogReg.Reformulation.sgn b1 * w a1| + |DRLogReg.Reformulation.sgn b2 * w a2| :=
                              abs_sub _ _
                          _ ≤ _ := by
                            rw [abs_mul, abs_mul, hsgn, hsgn, one_mul, one_mul, ← Real.norm_eq_abs,
                              ← Real.norm_eq_abs]
                            exact add_le_add (w.le_opNorm a1) (w.le_opNorm a2)
                      have h3 : |t| * |DRLogReg.Reformulation.sgn b1 * w a1 - DRLogReg.Reformulation.sgn b2 * w a2|
                          ≤ 0 := by
                        calc _ ≤ |t| * (‖w‖ * ‖a1‖ + ‖w‖ * ‖a2‖) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
                          _ = (|t| * ‖w‖) * (‖a1‖ + ‖a2‖) := by ring
                          _ = 0 := by rw [h0, zero_mul]
                      simp only [hf]
                      linarith [le_abs_self (L (DRLogReg.Reformulation.sgn b1 * w a1) -
                        L (DRLogReg.Reformulation.sgn b2 * w a2))]
                    exact le_trans (ENNReal.ofReal_le_ofReal key) le_self_add
                  · rw [ENNReal.mul_top hC]; exact le_top
              have hupper : ∀ Q ∈ costBall labelPreservingCost Set.univ P ρ,
                  expected Q f ≤ ENNReal.ofReal (E + |t| * ‖w‖ * ρ) := by
                intro Q hQ
                obtain ⟨hQp, -, hT⟩ := hQ
                have hX : ∫⁻ ξ, ENNReal.ofReal (f ξ) ∂P = ENNReal.ofReal E := by rw [hP, hemp, hempR]
                have hfm2 : Measurable (fun z : (V × Bool) × (V × Bool) => ENNReal.ofReal (f z.2)) :=
                  hfm.comp measurable_snd
                have hπ : ∀ π : MeasureTheory.Measure ((V × Bool) × (V × Bool)),
                    π.map Prod.fst = Q ∧ π.map Prod.snd = P →
                    expected Q f ≤ ENNReal.ofReal E + C * ∫⁻ z, labelPreservingCost z.1 z.2 ∂π := by
                  rintro π ⟨h1, h2⟩
                  unfold expected
                  rw [← h1, MeasureTheory.lintegral_map hfm measurable_fst, ← hX, ← h2,
                    MeasureTheory.lintegral_map hfm measurable_snd]
                  calc ∫⁻ z, ENNReal.ofReal (f z.1) ∂π
                      ≤ ∫⁻ z, (ENNReal.ofReal (f z.2) + C * labelPreservingCost z.1 z.2) ∂π :=
                        MeasureTheory.lintegral_mono fun z => hpt z.1 z.2
                    _ = ∫⁻ z, ENNReal.ofReal (f z.2) ∂π + C * ∫⁻ z, labelPreservingCost z.1 z.2 ∂π := by
                        rw [MeasureTheory.lintegral_add_left hfm2,
                          MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                have hle : expected Q f ≤ ENNReal.ofReal E + C * costTransport labelPreservingCost Q P := by
                  by_cases hC : C = 0
                  · have hTlt : costTransport labelPreservingCost Q P < ⊤ := lt_of_le_of_lt hT ENNReal.ofReal_lt_top
                    unfold costTransport at hTlt
                    obtain ⟨π, hπ'⟩ := iInf_lt_iff.mp hTlt
                    obtain ⟨h, -⟩ := iInf_lt_iff.mp hπ'
                    have := hπ π h
                    rw [hC, zero_mul, add_zero] at this ⊢
                    exact this
                  · unfold costTransport
                    rw [ENNReal.mul_iInf_of_ne hC ENNReal.ofReal_ne_top, ENNReal.add_iInf]
                    refine le_iInf fun π => ?_
                    rw [ENNReal.mul_iInf_of_ne hC ENNReal.ofReal_ne_top, ENNReal.add_iInf]
                    exact le_iInf fun h => hπ π h
                calc expected Q f ≤ ENNReal.ofReal E + C * costTransport labelPreservingCost Q P := hle
                  _ ≤ ENNReal.ofReal E + C * ENNReal.ofReal ρ := by gcongr
                  _ = ENNReal.ofReal (E + |t| * ‖w‖ * ρ) := by
                      rw [ENNReal.ofReal_add hE0 (by positivity),
                        ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ |t| * ‖w‖)]
              have hlower : ENNReal.ofReal (E + |t| * ‖w‖ * ρ) ≤ robustClass x y L w ρ := by
                obtain ⟨v, hvB, hvmax⟩ := (isCompact_closedBall (0:V) 1).exists_isMaxOn
                  (Metric.nonempty_closedBall.mpr zero_le_one) w.continuous.continuousOn
                have hv1 : ‖v‖ ≤ 1 := by simpa using hvB
                have hwv : ‖w‖ ≤ w v := by
                  have h0 : 0 ≤ w v := by
                    simpa using isMaxOn_iff.mp hvmax 0 (Metric.mem_closedBall_self zero_le_one)
                  refine w.opNorm_le_bound h0 fun u => ?_
                  rcases eq_or_ne u 0 with rfl | hu
                  · simp
                  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
                  have hm1 : ‖u‖⁻¹ • u ∈ Metric.closedBall (0:V) 1 := by
                    simp [norm_smul, inv_mul_cancel₀ hnu.ne']
                  have hm2 : -(‖u‖⁻¹ • u) ∈ Metric.closedBall (0:V) 1 := by
                    simp [norm_smul, inv_mul_cancel₀ hnu.ne']
                  have e1 := isMaxOn_iff.mp hvmax _ hm1
                  have e2 := isMaxOn_iff.mp hvmax _ hm2
                  simp only [map_neg, map_smul, smul_eq_mul] at e1 e2
                  rw [Real.norm_eq_abs, abs_le]
                  have e1' : w u ≤ w v * ‖u‖ := by
                    have := mul_le_mul_of_nonneg_left e1 hnu.le
                    rwa [← mul_assoc, mul_inv_cancel₀ hnu.ne', one_mul, mul_comm] at this
                  have e2' : -w u ≤ w v * ‖u‖ := by
                    have := mul_le_mul_of_nonneg_left e2 hnu.le
                    rwa [mul_neg, ← mul_assoc, mul_inv_cancel₀ hnu.ne', one_mul, mul_comm] at this
                  constructor <;> linarith
                set s := DRLogReg.Reformulation.sgn (y i) * w (x i) with hs
                set σ : ℝ := if 0 ≤ t then 1 else -1 with hσdef
                have hσt : σ * t = |t| := by
                  simp only [σ]; split_ifs with h
                  · simp [abs_of_nonneg h]
                  · simp [abs_of_neg (not_le.mp h)]
                have hσ : |σ| = 1 := by simp only [σ]; split_ifs <;> simp
                set a : ℝ := σ * DRLogReg.Reformulation.sgn (y i) * (N * ρ) with hadef
                set d : Fin N → V := Pi.single i (a • v) with hddef
                have hd : (N:ℝ)⁻¹ * ∑ j, ‖d j‖ ≤ ρ := by
                  have hsum : ∑ j, ‖d j‖ = ‖a • v‖ := by
                    rw [Finset.sum_eq_single i (fun j _ hj => by simp [d, hj]) (by simp)]
                    simp [d]
                  rw [hsum, norm_smul, Real.norm_eq_abs]
                  have ha : |a| = N * ρ := by
                    simp only [a]; rw [abs_mul, abs_mul, hσ, hsgn, one_mul, one_mul, abs_of_nonneg (by positivity)]
                  rw [ha]
                  calc (N:ℝ)⁻¹ * (N * ρ * ‖v‖) ≤ (N:ℝ)⁻¹ * (N * ρ * 1) := by gcongr
                    _ = ρ := by field_simp
                have hgrad : ∀ h, L s + t * h ≤ L (s + h) := by
                  intro h
                  rcases lt_trichotomy h 0 with hh | rfl | hh
                  · have h1 := hconvex.slope_le_of_hasDerivAt (Set.mem_univ (s+h)) (Set.mem_univ s)
                      (by linarith) hder
                    rw [slope_def_field] at h1
                    have h2 := (div_le_iff₀ (by linarith : (0:ℝ) < s - (s + h))).mp h1
                    nlinarith
                  · simp
                  · have h1 := hconvex.le_slope_of_hasDerivAt (Set.mem_univ s) (Set.mem_univ (s+h))
                      (by linarith) hder
                    rw [slope_def_field] at h1
                    have h2 := (le_div_iff₀ (by linarith : (0:ℝ) < s + h - s)).mp h1
                    nlinarith
                have harg : DRLogReg.Reformulation.sgn (y i) * w (x i + a • v) = s + σ * (N * ρ) * w v := by
                  simp only [map_add, map_smul, smul_eq_mul, s, a]
                  linear_combination (σ * (N * ρ) * w v) * hsgn2 (y i)
                have hsum : ∑ j, L (DRLogReg.Reformulation.sgn (y j) * w (x j + d j)) =
                    ∑ j, f (x j, y j) + (L (s + σ * (N * ρ) * w v) - L s) := by
                  have h1 : ∑ j, (L (DRLogReg.Reformulation.sgn (y j) * w (x j + d j)) - f (x j, y j)) =
                      L (s + σ * (N * ρ) * w v) - L s := by
                    rw [Finset.sum_eq_single i (fun j _ hj => by simp [d, hj, f]) (by simp)]
                    simp only [d, Pi.single_eq_same]
                    rw [harg]
                  rw [Finset.sum_sub_distrib] at h1
                  linarith
                unfold robustClass
                refine le_iSup₂_of_le d hd (ENNReal.ofReal_le_ofReal ?_)
                rw [hsum]
                have hg := hgrad (σ * (N * ρ) * w v)
                have ht2 : t * (σ * (N * ρ) * w v) = |t| * (N * ρ) * w v := by rw [← hσt]; ring
                rw [mul_add]
                have h2 : |t| * ‖w‖ * ρ ≤ (N:ℝ)⁻¹ * (L (s + σ * (N * ρ) * w v) - L s) := by
                  rw [le_inv_mul_iff₀ hNr]
                  have : |t| * (N * ρ) * ‖w‖ ≤ |t| * (N * ρ) * w v := by gcongr
                  nlinarith
                linarith
              calc costRisk labelPreservingCost Set.univ (fun i => (x i, y i)) ρ f
                  ≤ ENNReal.ofReal (E + |t| * ‖w‖ * ρ) := by unfold costRisk; exact iSup₂_le hupper
                _ ≤ robustClass x y L w ρ := hlower
