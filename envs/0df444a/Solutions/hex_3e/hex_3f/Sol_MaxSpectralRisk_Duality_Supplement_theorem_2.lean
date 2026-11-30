-- Prove2me | solution 1 for MaxSpectralRisk.Duality.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:18:44.626491+00:00
-- url     : https://prove2.me/submissions/59e1fa07-e8a4-4858-88d6-0821f979b94f

import Mathlib
import Definitions.hex_ac.hex_dd.Def_MaxSpectralRisk_Duality_Supplement_Correspondence
import Definitions.hex_ac.hex_7d.Def_MaxSpectralRisk_Duality_Supplement_Envelope

open MaxSpectralRisk
open MaxSpectralRisk.Duality
open MaxSpectralRisk.Duality.Supplement

open MeasureTheory Filter Topology

/-- Theorem 2, p. 16: continuity means both halves of Definition 2. -/
theorem solution {W : Type*} [TopologicalSpace W] [PolishSpace W]
    [MeasurableSpace W] [BorelSpace W]
    (α : ℝ) (hα : 0 < α ∧ α < 1) :
    ContinuousCorrespondence (Galpha (W := W) α) := by
      set c : ENNReal := ENNReal.ofReal ((1 - α)⁻¹) with hc_def
      have hc_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
      have hclosed : ∀ (π Θ : ProbabilityMeasure W) (ps Θs : ℕ → ProbabilityMeasure W),
          Tendsto ps atTop (𝓝 π) → Tendsto Θs atTop (𝓝 Θ) →
          (∀ n, (Θs n : Measure W) ≤ c • (ps n : Measure W)) → (Θ : Measure W) ≤ c • (π : Measure W) := by
        intro π Θ ps Θs hps hΘs hle
        have h1 : ∀ f : BoundedContinuousFunction W NNReal,
            ∫⁻ x, (f x : ENNReal) ∂(Θ : Measure W) ≤ c * ∫⁻ x, (f x : ENNReal) ∂(π : Measure W) := by
          intro f
          refine le_of_tendsto_of_tendsto' (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hΘs f)
            (ENNReal.Tendsto.const_mul (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hps f)
              (Or.inr hc_top)) (fun n => ?_)
          exact (lintegral_mono' (hle n) le_rfl).trans_eq (lintegral_smul_measure _ _)
        have h2 : ∀ F : Set W, IsClosed F → (Θ : Measure W) F ≤ c * (π : Measure W) F := by
          intro F hF
          exact le_of_tendsto_of_tendsto' (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF _)
            (ENNReal.Tendsto.const_mul (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF _)
              (Or.inr hc_top)) (fun n => h1 _)
        rw [Measure.le_iff]
        intro s hs
        rw [Measure.smul_apply, smul_eq_mul]
        refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
        obtain ⟨K, hKs, hK, hlt⟩ := hs.exists_isClosed_lt_add (μ := (Θ : Measure W))
          (measure_ne_top _ _) (ε := (ε : ENNReal)) (by exact_mod_cast hε.ne')
        calc (Θ : Measure W) s ≤ (Θ : Measure W) K + ε := hlt.le
          _ ≤ c * (π : Measure W) K + ε := by gcongr; exact h2 K hK
          _ ≤ c * (π : Measure W) s + ε := by gcongr
      refine ⟨?_, ?_⟩
      · intro π _ V hV hsub
        rw [nhdsWithin_univ]
        by_contra hcon
        rw [not_eventually] at hcon
        obtain ⟨ps, hps, hpsP⟩ := exists_seq_forall_of_frequently hcon
        choose Θs hΘs hΘV using (fun n => Set.not_subset.mp (hpsP n))
        letI := TopologicalSpace.upgradeIsCompletelyMetrizable W
        have hKc := hps.isCompact_insert_range
        have htight := isTightMeasureSet_of_isCompact_closure (by rwa [hKc.isClosed.closure_eq])
        rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
        have htight2 : IsTightMeasureSet {x | ∃ μ ∈ Set.range Θs, (μ : Measure W) = x} := by
          rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
          intro ε hε
          obtain ⟨K, hK, hKle⟩ := htight (ε / c) (ENNReal.div_pos_iff.mpr ⟨hε.ne', hc_top⟩)
          refine ⟨K, hK, ?_⟩
          rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
          calc (Θs n : Measure W) Kᶜ ≤ (c • (ps n : Measure W)) Kᶜ := hΘs n Kᶜ
            _ = c * (ps n : Measure W) Kᶜ := by rw [Measure.smul_apply, smul_eq_mul]
            _ ≤ c * (ε / c) := by gcongr; exact hKle _ ⟨ps n, Set.mem_insert_of_mem _ ⟨n, rfl⟩, rfl⟩
            _ ≤ ε := ENNReal.mul_div_le
        have hcpt := isCompact_closure_of_isTightMeasureSet htight2
        obtain ⟨Θ, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (x := Θs) (fun n => subset_closure ⟨n, rfl⟩)
        have hΘG : Θ ∈ Galpha α π := hclosed π Θ (ps ∘ φ) (Θs ∘ φ) (hps.comp hφ.tendsto_atTop) hlim
          (fun n => hΘs (φ n))
        obtain ⟨n, hn⟩ := (hlim.eventually (hV.mem_nhds (hsub hΘG))).exists
        exact hΘV _ hn
      · intro π O hO ⟨Θ, hΘG, hΘO⟩
        haveI : Nonempty W := by
          by_contra hne
          rw [not_nonempty_iff] at hne
          have := measure_univ (μ := (π : Measure W))
          rw [Set.univ_eq_empty_iff.mpr hne, measure_empty] at this
          exact zero_ne_one this
        set c₀ : ℝ := (1 - α)⁻¹ with hc₀
        have hc₀1 : 1 < c₀ := by
          rw [hc₀]; exact one_lt_inv₀ (by linarith) |>.mpr (by linarith)
        -- the measure with density g
        let M : (BoundedContinuousFunction W ℝ) → ProbabilityMeasure W → Measure W := fun g π' =>
          (π' : Measure W).withDensity (fun x => ((g x).toNNReal : ENNReal))
        have hMfin : ∀ g π', IsFiniteMeasure (M g π') := by
          intro g π'
          refine isFiniteMeasure_withDensity ?_
          refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (g := fun _ => ((‖g‖).toNNReal : ENNReal)) ?_) ?_)
          · intro x
            exact ENNReal.coe_le_coe.mpr (Real.toNNReal_le_toNNReal ((le_abs_self _).trans (g.norm_coe_le_norm x)))
          · rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
        let FM : (BoundedContinuousFunction W ℝ) → ProbabilityMeasure W → FiniteMeasure W := fun g π' => ⟨M g π', hMfin g π'⟩
        have hint : ∀ g : BoundedContinuousFunction W ℝ, (∀ x, 0 ≤ g x) → ∀ π' (f : BoundedContinuousFunction W ℝ),
            ∫ x, f x ∂(FM g π' : Measure W) = ∫ x, (g * f) x ∂(π' : Measure W) := by
          intro g hg π' f
          change ∫ x, f x ∂(M g π') = _
          simp only [M]
          rw [integral_withDensity_eq_integral_smul (by fun_prop)]
          congr 1; ext x
          simp [NNReal.smul_def, Real.coe_toNNReal _ (hg x)]
        have hB : ∀ g : BoundedContinuousFunction W ℝ, (∀ x, 0 ≤ g x) → ∀ b : ℝ, (∀ x, g x ≤ b) →
            b < c₀ * ∫ x, g x ∂(π : Measure W) → (FM g π).normalize ∈ O →
            ∀ᶠ π' in 𝓝 π, (Galpha α π' ∩ O).Nonempty := by
          intro g hg b hgb hbZ hO'
          have hcont : Tendsto (fun π' => FM g π') (𝓝 π) (𝓝 (FM g π)) := by
            rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
            intro f
            simp only [hint g hg]
            exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id (g * f)
          have hZ : ∀ π' : ProbabilityMeasure W, ∫ x, g x ∂(π' : Measure W) = ((FM g π').mass : ℝ) := by
            intro π'
            have := hint g hg π' (BoundedContinuousFunction.const W 1)
            simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one] at this
            rw [show (g * BoundedContinuousFunction.const W (1:ℝ)) = g by ext; simp] at this
            rw [← this]
            rfl
          have hne : FM g π ≠ 0 := by
            intro h0
            have := hZ π
            rw [h0] at this
            simp at this
            have hb0 : 0 ≤ b := (hg (Classical.arbitrary W)).trans (hgb _)
            rw [this] at hbZ; simp at hbZ; linarith
          have hnorm := FiniteMeasure.tendsto_normalize_of_tendsto hcont hne
          have hZcont : Tendsto (fun π' : ProbabilityMeasure W => ∫ x, g x ∂(π' : Measure W)) (𝓝 π) (𝓝 (∫ x, g x ∂(π : Measure W))) :=
            ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id g
          have hev1 : ∀ᶠ π' : ProbabilityMeasure W in 𝓝 π, b < c₀ * ∫ x, g x ∂(π' : Measure W) :=
            (hZcont.const_mul c₀).eventually (lt_mem_nhds hbZ)
          filter_upwards [hev1, hnorm.eventually (hO.mem_nhds hO')] with π' h1 h2
          refine ⟨(FM g π').normalize, ?_, h2⟩
          have hb0 : 0 ≤ b := (hg (Classical.arbitrary W)).trans (hgb _)
          have hne' : FM g π' ≠ 0 := by
            intro h0
            have := hZ π'
            rw [h0] at this
            simp at this
            rw [this] at h1; simp at h1; linarith
          show ((FM g π').normalize : Measure W) ≤ c • (π' : Measure W)
          rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ hne', Measure.le_iff]
          intro s hs
          rw [Measure.smul_apply, Measure.smul_apply]
          change ((FM g π').mass⁻¹ : NNReal) • (M g π') s ≤ c • (π' : Measure W) s
          simp only [M]
          rw [withDensity_apply _ hs]
          have hmpos : (0:ℝ) < (FM g π').mass := by rw [← hZ]; nlinarith [inv_pos.mpr (show (0:ℝ) < 1 - α by linarith)]
          have hle1 : ∫⁻ x in s, ((g x).toNNReal : ENNReal) ∂(π' : Measure W) ≤ ENNReal.ofReal b * (π' : Measure W) s := by
            calc ∫⁻ x in s, ((g x).toNNReal : ENNReal) ∂(π' : Measure W)
                ≤ ∫⁻ x in s, ENNReal.ofReal b ∂(π' : Measure W) := by
                  refine lintegral_mono (fun x => ?_)
                  exact ENNReal.coe_le_coe.mpr (Real.toNNReal_le_toNNReal (hgb x))
              _ = _ := by rw [setLIntegral_const]
          have hkey : ((FM g π').mass⁻¹ : NNReal) * ENNReal.ofReal b ≤ c := by
            rw [hc_def, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            rw [NNReal.coe_inv, ← hZ, inv_mul_le_iff₀ (by rw [hZ]; exact hmpos)]
            linarith
          calc ((FM g π').mass⁻¹ : NNReal) • ∫⁻ x in s, ((g x).toNNReal : ENNReal) ∂(π' : Measure W)
              ≤ ((FM g π').mass⁻¹ : NNReal) • (ENNReal.ofReal b * (π' : Measure W) s) := by
                rw [ENNReal.smul_def, ENNReal.smul_def]; gcongr
            _ = (((FM g π').mass⁻¹ : NNReal) * ENNReal.ofReal b) * (π' : Measure W) s := by
                rw [ENNReal.smul_def, smul_eq_mul, mul_assoc]
            _ ≤ c * (π' : Measure W) s := by gcongr
            _ = c • (π' : Measure W) s := rfl
        have hac : (Θ : Measure W) ≪ (π : Measure W) :=
          Measure.absolutelyContinuous_of_le_smul hΘG
        set h : W → ℝ := fun x => ((Θ : Measure W).rnDeriv π x).toReal with hh
        have hF1 : Integrable h (π : Measure W) := Measure.integrable_toReal_rnDeriv
        have hF2 : ∀ f : BoundedContinuousFunction W ℝ,
            ∫ x, f x ∂(Θ : Measure W) = ∫ x, h x * f x ∂(π : Measure W) := by
          intro f
          rw [← integral_rnDeriv_smul hac]; rfl
        have hF3 : ∀ᵐ x ∂(π : Measure W), 0 ≤ h x ∧ h x ≤ c₀ := by
          have hle : ∀ᵐ x ∂(π : Measure W), (Θ : Measure W).rnDeriv π x ≤ c := by
            refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _) ?_
            intro s hs _
            rw [Measure.setLIntegral_rnDeriv hac, setLIntegral_const]
            have := hΘG s
            rw [Measure.smul_apply, smul_eq_mul] at this
            exact this
          filter_upwards [hle] with x hx
          refine ⟨ENNReal.toReal_nonneg, ?_⟩
          have := ENNReal.toReal_mono hc_top hx
          exact this.trans_eq (ENNReal.toReal_ofReal (by linarith))
        have hint1 : ∫ x, h x ∂(π : Measure W) = 1 := by
          have := hF2 (BoundedContinuousFunction.const W 1)
          simpa using this.symm
        have hseq : ∀ k : ℕ, ∃ g : BoundedContinuousFunction W ℝ, (∀ x, 0 ≤ g x) ∧
            (∀ x, g x ≤ c₀ + 1 / ((k:ℝ) + 1)) ∧
            c₀ + 1 / ((k:ℝ) + 1) < c₀ * ∫ x, g x ∂(π : Measure W) ∧
            ∫ x, |g x - h x| ∂(π : Measure W) ≤ 2 / ((k:ℝ) + 1) := by
          intro k
          set t : ℝ := 1 / ((k:ℝ) + 1) with ht
          have htpos : 0 < t := by positivity
          have ht1 : t ≤ 1 := by rw [ht, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
          set δ : ℝ := t * (c₀ - 1) / (2 * c₀) with hδ
          have hδpos : 0 < δ := by rw [hδ]; apply div_pos <;> nlinarith
          have hδle : δ ≤ t := by
            rw [hδ, div_le_iff₀ (by linarith)]; nlinarith
          obtain ⟨g₀, hg₀, hg₀i⟩ := hF1.exists_boundedContinuous_integral_sub_le hδpos
          let g1 : BoundedContinuousFunction W ℝ := (g₀ ⊔ 0) ⊓ BoundedContinuousFunction.const W c₀
          have hg1x : ∀ x, g1 x = min (max (g₀ x) 0) c₀ := fun x => rfl
          let g : BoundedContinuousFunction W ℝ := g1 + BoundedContinuousFunction.const W t
          have hgx : ∀ x, g x = g1 x + t := fun x => rfl
          have hclip : ∀ᵐ x ∂(π : Measure W), |g1 x - h x| ≤ |h x - g₀ x| := by
            filter_upwards [hF3] with x hx
            rw [hg1x]
            rw [abs_sub_comm (h x)]
            obtain ⟨hx0, hxc⟩ := hx
            rw [abs_sub_le_iff]
            have a1 := le_abs_self (g₀ x - h x)
            have a2 := neg_abs_le (g₀ x - h x)
            rcases max_cases (g₀ x) 0 with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rw [e1] <;>
            rcases min_cases (g₀ x) c₀ with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
            rcases min_cases (0:ℝ) c₀ with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
            simp only [e2, e3] <;> constructor <;> linarith
          have hg1int : Integrable g1 (π : Measure W) := g1.integrable _
          have i1 : Integrable (fun x => |g1 x - h x|) (π : Measure W) := (hg1int.sub hF1).abs
          have i0 : Integrable (fun x => |h x - g₀ x|) (π : Measure W) := (hF1.sub hg₀i).abs
          have hd1 : ∫ x, |g1 x - h x| ∂(π : Measure W) ≤ δ := by
            have hA : ∫ x, |g1 x - h x| ∂(π : Measure W) ≤ ∫ x, |h x - g₀ x| ∂(π : Measure W) :=
              integral_mono_ae i1 i0 hclip
            have hB' : ∫ x, |h x - g₀ x| ∂(π : Measure W) ≤ δ := by simpa [Real.norm_eq_abs] using hg₀
            linarith
          have hI1 : 1 - δ ≤ ∫ x, g1 x ∂(π : Measure W) := by
            have e : ∫ x, (g1 x - h x) ∂(π : Measure W) = ∫ x, g1 x ∂(π : Measure W) - ∫ x, h x ∂(π : Measure W) :=
              integral_sub hg1int hF1
            have e2 := abs_integral_le_integral_abs (f := fun x => g1 x - h x) (μ := (π : Measure W))
            have e3 := neg_abs_le (∫ x, (g1 x - h x) ∂(π : Measure W))
            linarith
          have hIg : ∫ x, g x ∂(π : Measure W) = ∫ x, g1 x ∂(π : Measure W) + t := by
            show ∫ x, (g1 x + t) ∂(π : Measure W) = _
            rw [integral_add hg1int (integrable_const t)]
            simp
          have hdiff : ∫ x, |g x - h x| ∂(π : Measure W) ≤ 2 * t := by
            have i2 : Integrable (fun x => |g x - h x|) (π : Measure W) := ((g.integrable _).sub hF1).abs
            have hle : ∀ x, |g x - h x| ≤ |g1 x - h x| + t := by
              intro x
              rw [hgx]
              calc |g1 x + t - h x| = |(g1 x - h x) + t| := by congr 1; ring
                _ ≤ |g1 x - h x| + |t| := abs_add_le _ _
                _ = _ := by rw [abs_of_pos htpos]
            calc ∫ x, |g x - h x| ∂(π : Measure W) ≤ ∫ x, (|g1 x - h x| + t) ∂(π : Measure W) :=
                  integral_mono i2 (i1.add (integrable_const t)) hle
              _ = ∫ x, |g1 x - h x| ∂(π : Measure W) + t := by
                  rw [integral_add i1 (integrable_const t)]; simp
              _ ≤ 2 * t := by linarith
          have hg1nn : ∀ x, 0 ≤ g1 x := fun x => by
            rw [hg1x]; exact le_min (le_max_right _ _) (by linarith)
          have hg1le : ∀ x, g1 x ≤ c₀ := fun x => by rw [hg1x]; exact min_le_right _ _
          refine ⟨g, fun x => by rw [hgx]; linarith [hg1nn x], fun x => by rw [hgx]; linarith [hg1le x], ?_, ?_⟩
          · have hcδ : c₀ * δ = t * (c₀ - 1) / 2 := by rw [hδ]; field_simp
            have hm := mul_le_mul_of_nonneg_left (show 1 - δ + t ≤ ∫ x, g x ∂(π : Measure W) by linarith)
              (show (0:ℝ) ≤ c₀ by linarith)
            have hp : 0 < t * (c₀ - 1) := mul_pos htpos (by linarith)
            nlinarith
          · rw [show 2 / ((k:ℝ) + 1) = 2 * t by rw [ht]; ring]
            exact hdiff
        choose gs hgs0 hgsb hgsZ hgsd using hseq
        have hconv : Tendsto (fun k => FM (gs k) π) atTop (𝓝 Θ.toFiniteMeasure) := by
          rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
          intro f
          simp only [hint _ (hgs0 _)]
          rw [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, hF2 f]
          rw [tendsto_iff_norm_sub_tendsto_zero]
          have hhf : Integrable (fun x => h x * f x) (π : Measure W) := by
            have := hF1.bdd_mul (f := fun x => f x) (c := ‖f‖) f.continuous.aestronglyMeasurable
              (Eventually.of_forall (fun x => f.norm_coe_le_norm x))
            refine this.congr (Eventually.of_forall (fun x => ?_))
            simp only; ring
          refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) (g := fun k : ℕ => ‖f‖ * (2 / ((k:ℝ) + 1))) ?_
          · rw [← integral_sub ((gs k * f).integrable _) hhf]
            have iA : Integrable (fun x => ‖f‖ * |gs k x - h x|) (π : Measure W) :=
              ((((gs k).integrable _).sub hF1).abs).const_mul ‖f‖
            refine (norm_integral_le_of_norm_le iA (Eventually.of_forall (fun x => ?_))).trans ?_
            · simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply, Real.norm_eq_abs]
              rw [← sub_mul, abs_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x) (abs_nonneg _)
            · rw [integral_const_mul]
              exact mul_le_mul_of_nonneg_left (hgsd k) (norm_nonneg _)
          · have e : (fun k : ℕ => ‖f‖ * (2 / ((k:ℝ) + 1))) = fun k : ℕ => (‖f‖ * 2) * (1 / ((k:ℝ) + 1)) := by
              funext k; ring
            rw [e]
            have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (‖f‖ * 2)
            rw [mul_zero] at this
            exact this
        have hnorm := FiniteMeasure.tendsto_normalize_of_tendsto hconv (ProbabilityMeasure.toFiniteMeasure_nonzero Θ)
        rw [ProbabilityMeasure.toFiniteMeasure_normalize_eq_self] at hnorm
        obtain ⟨k, hk⟩ := (hnorm.eventually (hO.mem_nhds hΘO)).exists
        exact hB (gs k) (hgs0 k) _ (hgsb k) (hgsZ k) hk
