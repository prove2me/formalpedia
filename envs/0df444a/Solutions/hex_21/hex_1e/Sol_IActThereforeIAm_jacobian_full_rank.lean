-- Prove2me | solution 1 for IActThereforeIAm.jacobian_full_rank
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:30:56.994149+00:00
-- url     : https://prove2.me/submissions/71735d75-b465-4d20-b465-9c242af3d038

import Mathlib
import Definitions.hex_a4.hex_61.Def_IActThereforeIAm_Basic

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace IActThereforeIAm

theorem _root_.solution {d : ℕ} {A X Θ : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    (M : LatentSCM d A) (hM : M.IsValid) (hsupp : M.prev.IsOpenPosMeasure)
    (dens : Fin d → (Fin d → ℝ) → A → ℝ → ℝ) (hdens : HasTransitionDensities M dens)
    (hreg : IsRegularDensity dens) (hvar : ActionVariability dens)
    (g : (Fin d → ℝ) → X) (hg : ObsRegular g)
    (lam : ℝ) (hlam : 1 < lam) (model : Θ → (Fin d → ℝ) × A → (Fin d → ℝ) → ℝ)
    (hmodel : ∀ φ, IsRegularFactorizedModel (model φ))
    (h : X → Fin d → ℝ) (hsmooth : ContDiff ℝ ∞ h) (φ : Θ)
    (hmin : IsGlobalMin M g lam model h φ)
    (hattain : ((objective M g lam h (model φ) : ℝ) : EReal) = -((latentInfo M : ℝ≥0∞) : EReal)) :
    ∀ s : Fin d → ℝ, Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun y => h (g y)) s : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) = d := by
  classical
  have hunif : reprLaw M g h = volume.restrict (unitCube d) := by
    classical
    have hadm := hmin.1
    have en_le (x : ℝ) (hx : 0 ≤ x) : Real.negMulLog x ≤ 1 - x := by
      rcases hx.eq_or_lt with rfl | hx
      · simp
      · have h := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
        rw [Real.log_inv] at h
        have : x * (-Real.log x) ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left h hx.le
        rw [mul_sub, mul_inv_cancel₀ hx.ne'] at this
        unfold Real.negMulLog; linarith
    
    have en_eq (x : ℝ) (hx : 0 ≤ x) (h : Real.negMulLog x = 1 - x) : x = 1 := by
      rcases hx.eq_or_lt with rfl | hx
      · simp at h
      · by_contra hne
        have h1 := Real.log_lt_sub_one_of_pos (inv_pos.2 hx) (by simpa using hne)
        rw [Real.log_inv] at h1
        have : x * (-Real.log x) < x * (x⁻¹ - 1) := mul_lt_mul_of_pos_left h1 hx
        rw [mul_sub, mul_inv_cancel₀ hx.ne'] at this
        unfold Real.negMulLog at h; linarith
    
    have en_meas (d : ℕ) : MeasurableSet (unitCube d) := by
      unfold unitCube; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    
    have en_vol (d : ℕ) : volume (unitCube d) = 1 := by
      unfold unitCube; rw [Real.volume_pi_Ioo]; simp
    
    have en_cube (d : ℕ) :
        ((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) ≪ volume ∧
        (fun z => Real.negMulLog
          (((volume : Measure (Fin d → ℝ)).restrict (unitCube d)).rnDeriv volume z).toReal)
          =ᵐ[volume] 0 := by
      refine ⟨Measure.absolutelyContinuous_of_le Measure.restrict_le_self, ?_⟩
      filter_upwards [Measure.rnDeriv_restrict_self (volume : Measure (Fin d → ℝ)) (en_meas d)]
        with z hz
      rw [hz]
      by_cases hzC : z ∈ unitCube d <;> simp [Set.indicator, hzC]
    
    have entropy_cube {d : ℕ} (μ : MeasureTheory.Measure (Fin d → ℝ)) [MeasureTheory.IsProbabilityMeasure μ]
        (hμ : μ (unitCube d)ᶜ = 0) :
        diffEntropy μ ≤ 0 ∧ (diffEntropy μ = 0 ↔ μ = MeasureTheory.volume.restrict (unitCube d)) := by
      classical
      have hC : MeasurableSet (unitCube d) := en_meas d
      have hvC : volume (unitCube d) = 1 := en_vol d
      obtain ⟨hνac, hνz⟩ := en_cube d
      have hνint : Integrable (fun z => Real.negMulLog
          (((volume : Measure (Fin d → ℝ)).restrict (unitCube d)).rnDeriv volume z).toReal) volume :=
        (integrable_zero _ _ _).congr hνz.symm
      have hν0 : diffEntropy ((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) = 0 := by
        unfold diffEntropy; rw [if_pos ⟨hνac, hνint⟩, integral_congr_ae hνz]; simp
      by_cases hcond : μ ≪ volume ∧
          Integrable (fun z => Real.negMulLog (μ.rnDeriv volume z).toReal) volume
      swap
      · have hb : diffEntropy μ = ⊥ := by unfold diffEntropy; rw [if_neg hcond]
        refine ⟨by rw [hb]; exact bot_le, ?_⟩
        rw [hb]; constructor
        · intro h; exact absurd h EReal.bot_ne_zero
        · intro h; subst h; exact absurd ⟨hνac, hνint⟩ hcond
      obtain ⟨hac, hint⟩ := hcond
      have hE : diffEntropy μ = ((∫ z, Real.negMulLog (μ.rnDeriv volume z).toReal : ℝ) : EReal) := by
        unfold diffEntropy; rw [if_pos ⟨hac, hint⟩]
      have hoff : ∀ᵐ z ∂(volume : Measure (Fin d → ℝ)), z ∈ (unitCube d)ᶜ → μ.rnDeriv volume z = 0 := by
        have h1 : ∫⁻ z in (unitCube d)ᶜ, μ.rnDeriv volume z ∂volume = 0 := by
          rw [Measure.setLIntegral_rnDeriv hac]; exact hμ
        rw [lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)] at h1
        exact (ae_restrict_iff' hC.compl).1 h1
      have hfin := Measure.rnDeriv_lt_top μ (volume : Measure (Fin d → ℝ))
      set f : (Fin d → ℝ) → ℝ := fun z => (μ.rnDeriv volume z).toReal with hf
      have hf0 : ∀ z, 0 ≤ f z := fun z => ENNReal.toReal_nonneg
      have hfi : Integrable f volume := Measure.integrable_toReal_rnDeriv
      set h : (Fin d → ℝ) → ℝ := fun z =>
        (unitCube d).indicator (fun z => 1 - f z) z - Real.negMulLog (f z) with hh
      have hh0 : 0 ≤ᵐ[volume] h := by
        filter_upwards [hoff] with z hz
        by_cases hzC : z ∈ unitCube d
        · simp only [hh, Pi.zero_apply, Set.indicator_of_mem hzC]
          linarith [en_le _ (hf0 z)]
        · have : f z = 0 := by simp [hf, hz hzC]
          simp [hh, Set.indicator, hzC, this]
      have hc1 : IntegrableOn (fun _ => (1:ℝ)) (unitCube d) volume :=
        integrableOn_const (by rw [hvC]; exact ENNReal.one_ne_top)
      have hion : IntegrableOn (fun z => 1 - f z) (unitCube d) volume := hc1.sub hfi.integrableOn
      have hhi : Integrable h volume := (hion.integrable_indicator hC).sub hint
      have hμC : μ (unitCube d) = 1 := (prob_compl_eq_zero_iff hC).1 hμ
      have hint_h : ∫ z, h z = - ∫ z, Real.negMulLog (f z) := by
        simp only [hh]
        rw [integral_sub (hion.integrable_indicator hC) hint, integral_indicator hC,
          integral_sub hc1 hfi.integrableOn,
          setIntegral_const, Measure.setIntegral_toReal_rnDeriv hac]
        simp [Measure.real, hvC, hμC]
        rfl
      have hEle : ∫ z, Real.negMulLog (f z) ≤ 0 := by
        have := integral_nonneg_of_ae hh0; linarith
      refine ⟨by rw [hE]; exact_mod_cast hEle, ?_⟩
      constructor
      · intro h0
        rw [hE] at h0
        have h0' : ∫ z, Real.negMulLog (f z) = 0 := by exact_mod_cast h0
        have hz : h =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg_ae hh0 hhi).1 (by linarith)
        have hrn : μ.rnDeriv volume =ᵐ[volume] (unitCube d).indicator 1 := by
          filter_upwards [hz, hoff, hfin] with z h1 h2 h3
          by_cases hzC : z ∈ unitCube d
          · simp only [hh, Pi.zero_apply, Set.indicator_of_mem hzC] at h1
            have hf1 : f z = 1 := en_eq _ (hf0 z) (by linarith)
            rw [Set.indicator_of_mem hzC]
            simp only [hf] at hf1
            simpa using (ENNReal.toReal_eq_one_iff _).1 hf1
          · rw [h2 hzC]; simp [Set.indicator, hzC]
        rw [← Measure.withDensity_rnDeriv_eq μ volume hac, withDensity_congr_ae hrn,
          withDensity_indicator_one hC]
      · intro h1
        rw [h1]; exact hν0
    haveI := hM.1
    haveI := hM.2.1
    have hm : Measurable (fun x : ((Fin d → ℝ) × A) × (Fin d → ℝ) =>
        (x.1, fun i => M.mech i x.1.1 x.1.2 (x.2 i))) :=
      measurable_fst.prodMk (measurable_pi_lambda _ fun i =>
        (hM.2.2.1 i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
    haveI : IsProbabilityMeasure M.jointLaw := Measure.isProbabilityMeasure_map hm.aemeasurable
    have hmz : Measurable (fun w : ((Fin d → ℝ) × A) × (Fin d → ℝ) => h (g w.2)) := (hadm.1.comp hg.1.continuous.measurable).comp (measurable_snd (α := (Fin d → ℝ) × A))
    haveI : IsProbabilityMeasure (reprLaw M g h) := Measure.isProbabilityMeasure_map hmz.aemeasurable
    have hc : reprLaw M g h (unitCube d)ᶜ = 0 := by
      rw [reprLaw, Measure.map_apply hmz (en_meas d).compl]
      have he : (fun w : ((Fin d → ℝ) × A) × (Fin d → ℝ) => h (g w.2)) ⁻¹' (unitCube d)ᶜ = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro w hw
        exact hw (fun i _ => hadm.2.1 _ i)
      rw [he, measure_empty]
    obtain ⟨hEnt, hUni⟩ := entropy_cube _ hc
    apply hUni.mp
    suffices hone : -((latentInfo M : ℝ≥0∞) : EReal) ≤
        ((objective M g 1 h (model φ) : ℝ) : EReal) by
      rw [← hattain, EReal.coe_le_coe_iff] at hone
      unfold objective at hone
      have hval := EReal.toReal_nonpos hEnt
      have hz : (diffEntropy (reprLaw M g h)).toReal = 0 := by
        by_contra hn
        have := mul_pos (sub_pos.mpr hlam) (neg_pos.mpr (lt_of_le_of_ne hval hn))
        nlinarith
      rw [← EReal.coe_toReal (ne_top_of_le_ne_top (by simp) hEnt) hadm.2.2.2.2.2, hz]
      rfl
    let f := fun s : Fin d → ℝ => h (g s)
    let q := fun c : (Fin d → ℝ) × A => (f c.1, c.2)
    have hf : Measurable f := hadm.1.comp hg.1.continuous.measurable
    have hq : Measurable q := (hf.comp measurable_fst).prodMk measurable_snd
    have hdp : reprInfo M g h ≤ latentInfo M := by
      let P := M.jointLaw
      change InformationTheory.klDiv (P.map (fun w => (f w.2, q w.1)))
          ((P.map (fun w => f w.2)).prod (P.map (fun w => q w.1))) ≤ _
      have hJ : P.map (fun w => (f w.2, q w.1)) = (P.map Prod.swap).map (Prod.map f q) := by
        rw [Measure.map_map (hf.prodMap hq) measurable_swap]; rfl
      have hR : (P.map (fun w => f w.2)).prod (P.map (fun w => q w.1)) =
          ((P.map Prod.snd).prod (P.map Prod.fst)).map (Prod.map f q) := by
        rw [← Measure.map_prod_map _ _ hf hq, Measure.map_map hf measurable_snd,
          Measure.map_map hq measurable_fst]; rfl
      rw [hJ, hR]
      exact InformationTheory.klDiv_map_le _ _ (hf.prodMap hq)
    by_cases hInf : latentInfo M = ⊤
    · simp [hInf]
    have hrep : reprInfo M g h ≠ ⊤ := ne_top_of_le_ne_top hInf hdp
    have hgap := ENNReal.toReal_mono hInf hdp
    suffices hb : -(reprInfo M g h).toReal ≤ objective M g 1 h (model φ) by
      rw [← EReal.coe_ennreal_toReal hInf, ← EReal.coe_neg, EReal.coe_le_coe_iff]
      exact le_trans (neg_le_neg hgap) hb
    let p := model φ
    let Z := reprLaw M g h
    let T := fun w : ((Fin d → ℝ) × A) × (Fin d → ℝ) => (f w.2, q w.1)
    have hT : Measurable T := (hf.comp measurable_snd).prodMk (hq.comp measurable_fst)
    let C := M.jointLaw.map (fun w => q w.1)
    let J := M.jointLaw.map T
    let S := Z.prod C
    let R := (volume : Measure (Fin d → ℝ)).prod C
    let u := fun x : (Fin d → ℝ) × ((Fin d → ℝ) × A) => p x.2 x.1
    let Q := R.withDensity (fun x => ENNReal.ofReal (u x))
    change IsAdmissible M g h p at hadm
    obtain ⟨_, _, hp, hpos, hlog, hfinite⟩ := hadm
    have hu : Measurable u := hp.1.comp measurable_swap
    haveI : IsProbabilityMeasure C := Measure.isProbabilityMeasure_map (hq.comp measurable_fst).aemeasurable
    haveI : IsProbabilityMeasure J := Measure.isProbabilityMeasure_map hT.aemeasurable
    haveI : IsProbabilityMeasure Z := ‹IsProbabilityMeasure (reprLaw M g h)›
    haveI : IsProbabilityMeasure S := inferInstanceAs (IsProbabilityMeasure (Z.prod C))
    haveI : SigmaFinite R := inferInstanceAs (SigmaFinite (volume.prod C : Measure ((Fin d → ℝ) × _)))
    have hzcond : Z ≪ volume ∧ Integrable (fun z => Real.negMulLog (Z.rnDeriv volume z).toReal) volume := by
      by_contra hn
      exact hfinite (by change diffEntropy Z = ⊥; simp [diffEntropy, hn])
    have hS : S = R.withDensity (fun x => Z.rnDeriv volume x.1) := by
      change Z.prod C = _
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hzcond.1]
      exact prod_withDensity_left (Measure.measurable_rnDeriv _ _)
    have hSR : S ≪ R := hS ▸ withDensity_absolutelyContinuous _ _
    change InformationTheory.klDiv J S ≠ ⊤ at hrep
    obtain ⟨hJS, hiJS⟩ := InformationTheory.klDiv_ne_top_iff.mp hrep
    have hJR := hJS.trans hSR
    have hposJ : ∀ᵐ x ∂J, 0 < u x := (ae_map_iff hT.aemeasurable (hu measurableSet_Ioi)).2 hpos
    have hJQ : J ≪ Q := by
      apply Measure.ae_le_iff_absolutelyContinuous.mp
      intro s hs
      filter_upwards [hJR.ae_le ((ae_withDensity_iff hu.ennreal_ofReal).1 hs), hposJ] with x hx hxpos
      exact hx (ENNReal.ofReal_ne_zero_iff.mpr hxpos)
    have hn (c) : ∫⁻ z, ENNReal.ofReal (p c z) = 1 := by
      have hi : Integrable (p c) := by
        by_contra hn
        simpa [integral_undef hn] using hp.2.2 c
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (hp.2.1 c)), hp.2.2 c]
      simp
    haveI : IsProbabilityMeasure Q := by
      constructor
      change R.withDensity _ Set.univ = 1
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      change (∫⁻ x, ENNReal.ofReal (u x) ∂volume.prod C) = 1
      rw [lintegral_prod_symm' _ hu.ennreal_ofReal]
      simp [u, hn]
    have chain (B : Measure ((Fin d → ℝ) × ((Fin d → ℝ) × A))) [IsProbabilityMeasure B]
        (hJB : J ≪ B) (hBR : B ≪ R) :
        (fun x => llr J B x + llr B R x) =ᵐ[J] llr J R := by
      filter_upwards [hJR.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := R) hJB),
        Measure.rnDeriv_pos hJB, hJB.ae_le (Measure.rnDeriv_ne_top J B),
        hJB.ae_le (Measure.rnDeriv_pos hBR), hJR.ae_le (Measure.rnDeriv_ne_top B R)] with x he h1 h2 h3 h4
      change J.rnDeriv B x * B.rnDeriv R x = J.rnDeriv R x at he
      simp only [llr, ← he, ENNReal.toReal_mul, Real.log_mul (ENNReal.toReal_pos h1.ne' h2).ne'
        (ENNReal.toReal_pos h3.ne' h4).ne']
    have hsRN : S.rnDeriv R =ᵐ[R] fun x => Z.rnDeriv volume x.1 := by
      rw [hS]; exact Measure.rnDeriv_withDensity _ ((Measure.measurable_rnDeriv _ _).comp measurable_fst)
    have hqRN : Q.rnDeriv R =ᵐ[R] fun x => ENNReal.ofReal (u x) :=
      Measure.rnDeriv_withDensity _ hu.ennreal_ofReal
    have heq : llr J Q =ᵐ[J] fun x => llr J S x + llr Z volume x.1 - Real.log (u x) := by
      filter_upwards [chain S hJS hSR, chain Q hJQ (withDensity_absolutelyContinuous _ _),
        hJR.ae_le hsRN, hJR.ae_le hqRN, hposJ] with x hs hq' hrs hrq hx
      change llr J S x + Real.log (S.rnDeriv R x).toReal = _ at hs
      change llr J Q x + Real.log (Q.rnDeriv R x).toReal = _ at hq'
      rw [hrs] at hs
      rw [hrq, ENNReal.toReal_ofReal hx.le] at hq'
      unfold llr at *
      linarith
    have hZint : Integrable (llr Z volume) Z := by
      apply (integrable_rnDeriv_mul_log_iff hzcond.1).mp
      simpa [Real.negMulLog, neg_mul] using hzcond.2.neg
    have hfst : J.map Prod.fst = Z := by
      dsimp [J]; rw [Measure.map_map measurable_fst hT]; rfl
    have hiZ : Integrable (fun x => llr Z volume x.1) J := by
      have hi : Integrable (llr Z volume) (J.map Prod.fst) := by rw [hfst]; exact hZint
      exact hi.comp_measurable measurable_fst
    have hip : Integrable (fun x => Real.log (u x)) J :=
      (integrable_map_measure (hu.log.aestronglyMeasurable) hT.aemeasurable).2 hlog
    have hiQ := ((hiJS.add hiZ).sub hip).congr heq.symm
    have hnon := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hJQ hiQ
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, add_sub_cancel_right] at hnon
    rw [integral_congr_ae heq, integral_sub (show Integrable (fun x => llr J S x + llr Z volume x.1) J from hiJS.add hiZ) hip, integral_add hiJS hiZ] at hnon
    have hzi : (∫ x, llr Z volume x.1 ∂J) = ∫ z, llr Z volume z ∂Z := by
      calc
        _ = ∫ z, llr Z volume z ∂(J.map Prod.fst) := (integral_map measurable_fst.aemeasurable (measurable_llr Z volume).aestronglyMeasurable).symm
        _ = _ := by rw [hfst]
    rw [hzi, ← integral_rnDeriv_mul_log hzcond.1] at hnon
    change -(InformationTheory.klDiv J S).toReal ≤ -(∫ w, Real.log (u (T w)) ∂M.jointLaw) - 1 * (diffEntropy Z).toReal
    rw [InformationTheory.toReal_klDiv_of_measure_eq hJS (by simp)]
    change _ ≤ - (∫ w, (fun x => Real.log (u x)) (T w) ∂M.jointLaw) - _
    rw [← integral_map hT.aemeasurable hu.log.aestronglyMeasurable]
    rw [diffEntropy, if_pos hzcond]
    simp only [EReal.toReal_coe, Real.negMulLog, neg_mul, integral_neg, one_mul]
    change - (∫ x, llr J S x ∂J) ≤ - (∫ x, Real.log (u x) ∂J) - - (∫ z, (Z.rnDeriv volume z).toReal * Real.log (Z.rnDeriv volume z).toReal)
    linarith
  let r := fun y => h (g y)
  have hr : ContDiff ℝ ∞ r := hsmooth.comp hg.1
  have hdr := hr.differentiable (by decide)
  haveI := hM.1
  haveI := hM.2.1
  let F := fun (c : (Fin d → ℝ) × A) (e : Fin d → ℝ) i => M.mech i c.1 c.2 (e i)
  have hm : Measurable (fun x : ((Fin d → ℝ) × A) × (Fin d → ℝ) => (x.1, F x.1 x.2)) :=
    measurable_fst.prodMk (measurable_pi_lambda _ fun i =>
      (hM.2.2.1 i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  intro s
  obtain ⟨acts, _⟩ := hvar s s
  let c₀ : (Fin d → ℝ) × A := (s, acts 0)
  let k := fun i => dens i c₀.1 c₀.2 (s i) / 2
  have hk i : 0 < k i := half_pos ((hreg i).1 _ _ _)
  let G := ⋂ i, {x : ((Fin d → ℝ) × A) × ℝ | k i < dens i x.1.1 x.1.2 (s i + x.2)}
  have hG : IsOpen G := isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    ((hreg i).2.2.comp (continuous_fst.prodMk (continuous_const.add continuous_snd)))
  have hg0 : (c₀, (0:ℝ)) ∈ G := by
    apply Set.mem_iInter.mpr
    intro i
    simpa [k] using half_lt_self ((hreg i).1 c₀.1 c₀.2 (s i))
  obtain ⟨U,W,hU,hW,hc,hw,hUW⟩ := isOpen_prod_iff.mp hG _ _ hg0
  let K := ∏ i, ENNReal.ofReal (k i)
  let C := K * M.prev U
  have hUpos := hU.measure_pos M.prev ⟨_,hc⟩
  have hKpos : 0 < K := pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (ENNReal.ofReal_pos.mpr (hk i)).ne')
  have hCpos : 0 < C := ENNReal.mul_pos hKpos.ne' hUpos.ne'
  have hCfin : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top) (measure_ne_top _ _)
  let D := fun y => (fderiv ℝ r y).det
  suffices hd : D s ≠ 0 by
    let he := LinearMap.equivOfDetNeZero (fderiv ℝ r s).toLinearMap hd
    have hsur : Function.Surjective (fderiv ℝ r s).toLinearMap := he.surjective
    change Module.finrank ℝ (LinearMap.range (fderiv ℝ r s).toLinearMap) = d
    rw [LinearMap.range_eq_top.mpr hsur, finrank_top]
    simp
  intro hd
  let b := C.toReal / 2
  have hb : 0 < b := half_pos (ENNReal.toReal_pos hCpos.ne' hCfin)
  have hbc : ENNReal.ofReal b < C := by
    rw [← ENNReal.ofReal_toReal hCfin]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb.le |>.mpr (half_lt_self (ENNReal.toReal_pos hCpos.ne' hCfin))
  have hD : Continuous D := ContinuousLinearMap.continuous_det.comp (hr.continuous_fderiv (by decide))
  obtain ⟨δ,hδ,hδW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hw)
  obtain ⟨ε,hε,hεD⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt hD.abs continuous_const).mem_nhds (show |D s| < b by simpa [hd] using hb))
  let t := min δ ε / 2
  have ht : 0 < t := half_pos (lt_min hδ hε)
  have htδ : t < δ := (half_lt_self (lt_min hδ hε)).trans_le (min_le_left _ _)
  have htε : t < ε := (half_lt_self (lt_min hδ hε)).trans_le (min_le_right _ _)
  let B := Metric.closedBall s t
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hI : MeasurableSet (r '' B) := ((isCompact_closedBall s t).image hr.continuous).measurableSet
  have hlow (c : (Fin d → ℝ) × A) (hcU : c ∈ U) :
      K * volume B ≤ Measure.pi M.noise (F c ⁻¹' B) := by
    let f := fun i e => M.mech i c.1 c.2 e
    have hf i : Measurable (f i) := (hM.2.2.1 i).comp (measurable_const.prodMk measurable_id)
    haveI (i : Fin d) : IsProbabilityMeasure ((M.noise i).map (f i)) :=
      Measure.isProbabilityMeasure_map (hf i).aemeasurable
    have hmF : Measurable (F c) := measurable_pi_lambda _ fun i => (hf i).comp (measurable_pi_apply i)
    rw [← Measure.map_apply hmF hB]
    change _ ≤ ((Measure.pi M.noise).map (fun x i => f i (x i))) B
    rw [Measure.pi_map_pi (fun i => (hf i).aemeasurable), Measure.pi_closedBall _ _ ht.le,
      volume_pi_closedBall _ ht.le]
    unfold K
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod' 
    intro i _
    change _ ≤ ((M.noise i).map (fun e => M.mech i c.1 c.2 e)) _
    rw [hdens, withDensity_apply _ Metric.isClosed_closedBall.measurableSet]
    calc
      _ = ∫⁻ _ in Metric.closedBall (s i) t, ENNReal.ofReal (k i) ∂volume := by simp
      _ ≤ _ := by
        apply setLIntegral_mono' Metric.isClosed_closedBall.measurableSet
        intro u hu
        have hdiff : u - s i ∈ W := hδW (by simpa [Real.dist_eq] using
          (Metric.mem_closedBall.mp hu).trans_lt htδ)
        have hx := Set.mem_iInter.mp (hUW (show (c,u-s i) ∈ U ×ˢ W from ⟨hcU, hdiff⟩)) i
        apply ENNReal.ofReal_le_ofReal
        change k i < dens i c.1 c.2 (s i + (u-s i)) at hx
        simpa using hx.le
  let S := {x : ((Fin d → ℝ) × A) × (Fin d → ℝ) | F x.1 x.2 ∈ B}
  have hS : MeasurableSet S := (measurable_snd.comp hm) hB
  have hmass : C * volume B ≤ (M.prev.prod (Measure.pi M.noise)) S := by
    rw [Measure.prod_apply hS]
    calc
      _ = ∫⁻ _ in U, K * volume B ∂M.prev := by simp [C, mul_assoc, mul_comm, mul_left_comm]
      _ ≤ ∫⁻ c in U, Measure.pi M.noise (F c ⁻¹' B) ∂M.prev :=
        setLIntegral_mono' hU.measurableSet hlow
      _ ≤ _ := setLIntegral_le_lintegral U _
  have hbound : C * volume B ≤ volume (r '' B) := by
    apply hmass.trans
    calc
      _ ≤ reprLaw M g h (r '' B) := by
        have hmz : Measurable (fun w : ((Fin d → ℝ) × A) × (Fin d → ℝ) => h (g w.2)) := hr.continuous.measurable.comp measurable_snd
        rw [reprLaw, Measure.map_apply hmz hI,
          LatentSCM.jointLaw]
        change _ ≤ ((M.prev.prod (Measure.pi M.noise)).map (fun x => (x.1, F x.1 x.2))) _
        rw [Measure.map_apply hm (hmz hI)]
        exact measure_mono fun x hx => ⟨F x.1 x.2,hx,rfl⟩
      _ ≤ _ := by rw [hunif]; exact Measure.restrict_le_self _
  have hup := addHaar_image_le_lintegral_abs_det_fderiv volume hB
    (fun y (_ : y ∈ B) => (hdr y).hasFDerivAt.hasFDerivWithinAt)
  have hsmall : volume (r '' B) ≤ ENNReal.ofReal b * volume B := by
    apply hup.trans
    calc
      _ ≤ ∫⁻ _ in B, ENNReal.ofReal b ∂volume := by
        apply setLIntegral_mono' hB
        intro y hy
        exact ENNReal.ofReal_le_ofReal (show |D y| < b from hεD ((Metric.mem_closedBall.mp hy).trans_lt htε)).le
      _ = _ := by simp
  exact (not_lt_of_ge (hbound.trans hsmall)) (ENNReal.mul_lt_mul_left
    (Metric.measure_closedBall_pos volume s ht).ne' (isCompact_closedBall s t).measure_ne_top hbc)

end IActThereforeIAm
