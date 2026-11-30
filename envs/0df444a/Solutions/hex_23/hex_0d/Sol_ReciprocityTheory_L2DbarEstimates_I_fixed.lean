-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.I.fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:17:31.847631+00:00
-- url     : https://prove2.me/submissions/1bbc6edc-991f-47e3-b925-0eb836b4aaa2

import Definitions.hex_8d.hex_00.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedB
import Definitions.hex_fa.hex_0c.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedC
import Definitions.hex_0d.hex_30.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FxExpNegWgtLeShell
import Theorems.hex_1d.hex_c5.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_ev_nonneg
import Theorems.hex_66.hex_77.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_exp_neg_wgt
import Theorems.hex_ce.hex_3b.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_exp_neg_wgt_le_shell
import Theorems.hex_b2.hex_9f.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_denom_bounds
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_dd.hex_f1.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_continuous_ev
import Theorems.hex_15.hex_49.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_continuous_jac
import Theorems.hex_b2.hex_9f.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_cutExt_eq_of_mem
import Theorems.hex_6b.hex_cc.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_differentiableOn_jac_chart
import Theorems.hex_68.hex_49.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_ev_eq_zero
import Theorems.hex_10.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_exists_ball_bounds
import Theorems.hex_d5.hex_22.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_exists_holo_limit
import Theorems.hex_26.hex_db.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_gt_eq_zero
import Theorems.hex_bb.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_lintegral_enorm_sq_eq
import Theorems.hex_5a.hex_56.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_lintegral_lt_top_of_le_indicator
import Theorems.hex_87.hex_4c.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_measurable_cutExt
import Theorems.hex_63.hex_84.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_norm_cutExt_le
import Theorems.hex_fd.hex_fa.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_norm_gt_le
import Theorems.hex_4d.hex_be.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_otNorm_eq_wint
import Theorems.hex_62.hex_de.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_tendsto_zero_of_weighted
import Theorems.hex_4f.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_wint_eq_withDensity
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_ce.hex_eb.Thm_ReciprocityTheory_L2DbarEstimates_smoothR_const
import Theorems.hex_5d.hex_35.Thm_ReciprocityTheory_L2DbarEstimates_vol_isFiniteMeasureOnCompacts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ContDiff
noncomputable section
namespace ReciprocityTheory.L2DbarEstimates.I
theorem _root_.solution (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    (hA : ApplyStatement n M) (hB : BasicStatement n M) (hV : VanishStatement n)
    (hC : HoloClosedNeed n M) (hE : EvalNeed n M) (hCVX : CVXNeed.{u}) : FixedStatement n M := by
  intro X g ph ph2 r j c W m χ ε hn hg hph hlph hph2 hlph2 hr hj hbound hS hJ hL hχ hε hε50 hm
  have hz := X.isLocalHomeomorph
  have hre : ∀ f : M → ℝ, SmoothR n X.z f → Continuous f := fun f hf =>
    (Complex.continuous_re.comp (Smooth.continuous n X.z hz _ hf)).congr fun x => by simp
  have hphc := hre ph hph
  have hph2c := hre ph2 hph2
  have hevc := fx_continuous_ev n X.z hz g hg ph hph r
  have hJc := fx_continuous_jac n X.z hz g hg
  have hψ₀s : SmoothR n X.z (fun x => ph2 x + ((n : ℝ) + j) * ph x) :=
    SmoothR.add n X.z _ _ hph2 (SmoothR.mul n X.z _ _ (smoothR_const n X.z _) hph)
  have hψ₀c : Continuous (fun x => ph2 x + ((n : ℝ) + j) * ph x) :=
    hph2c.add (continuous_const.mul hphc)
  have hF0m : Measurable (cutExt n X.z g ph r c W χ ε) :=
    fx_measurable_cutExt n X.z hz g hg ph hph r c W m χ hχ ε hS hL
  have hshm : MeasurableSet (shell n g ph r ε) :=
    ((isClosed_le continuous_const hevc).inter (isClosed_le hevc continuous_const)).measurableSet
  have := vol_isFiniteMeasureOnCompacts n X.z hz
  have hKc : IsCompact (⋃ q ∈ zeroSet n g, closure (W q)) :=
    hS.isCompact_biUnion fun q hq => (hL.2 q hq).2.2.1
  set s0 : ℝ := ∑ q ∈ hS.toFinset, ‖c q‖ with hs0
  have hgt_le : ∀ x, ‖gt n X.z g c W x‖ ≤ s0 * ‖jac n X.z g x‖ := fun x => by
    rw [hs0, Finset.sum_mul]; exact fx_norm_gt_le n X.z g c W hS x
  set G := ∫⁻ x in shell n g ph r ε, ENNReal.ofReal (‖gt n X.z g c W x‖ ^ 2 *
      Real.exp (-ph2 x - ((n : ℝ) + j) * ph x) * ev n g ph r x ^ (-(n : ℝ))) ∂vol n X.z with hG
  have hGfin : G < ⊤ := by
    rw [hG, ← lintegral_indicator hshm]
    refine fx_lintegral_lt_top_of_le_indicator _ _ hKc
      (fun x => (s0 * ‖jac n X.z g x‖) ^ 2 * Real.exp (-ph2 x - ((n : ℝ) + j) * ph x) *
        (ε ^ 2 / 2) ^ (-(n : ℝ))) (by fun_prop) _ fun x => ?_
    by_cases hxs : x ∈ shell n g ph r ε
    · rw [indicator_of_mem hxs]
      by_cases hxK : x ∈ ⋃ q ∈ zeroSet n g, closure (W q)
      · rw [indicator_of_mem hxK]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ‖gt n X.z g c W x‖ ^ 2 ≤ (s0 * ‖jac n X.z g x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hgt_le x) 2
        have h2 : ev n g ph r x ^ (-(n : ℝ)) ≤ (ε ^ 2 / 2) ^ (-(n : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hxs.1 (neg_nonpos.mpr (Nat.cast_nonneg n))
        exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) h2
          (Real.rpow_nonneg (fx_ev_nonneg n g ph r x) _) (by positivity)
      · rw [fx_gt_eq_zero n X.z g c W hS x hxK]; simp
    · rw [indicator_of_notMem hxs]; exact bot_le
  have hF0fin : otNorm n X.z ph ph2 j (cutExt n X.z g ph r c W χ ε) < ⊤ := by
    unfold otNorm
    refine fx_lintegral_lt_top_of_le_indicator _ _ hKc
      (fun x => (s0 * ‖jac n X.z g x‖) ^ 2 * Real.exp (-ph2 x - ((n : ℝ) + j) * ph x))
      (by fun_prop) _ fun x => ?_
    by_cases hxK : x ∈ ⋃ q ∈ zeroSet n g, closure (W q)
    · rw [indicator_of_mem hxK]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((fx_norm_cutExt_le n X.z g ph r c W χ hχ ε x).trans (hgt_le x)) 2
    · have : cutExt n X.z g ph r c W χ ε x = 0 := by
        unfold cutExt; rw [fx_gt_eq_zero n X.z g c W hS x hxK, mul_zero]
      rw [this]; simp
  set κ' : ℝ := 2 * Real.exp 1 * (1 + ε ^ 2) ^ n with hκ'
  have hκ'pos : 0 < κ' := by positivity
  set δ : ℕ → ℝ := fun k => ε / ((k : ℝ) + 2) with hδ
  have hδpos : ∀ k, 0 < δ k := fun k => by simp only [hδ]; positivity
  have hδle : ∀ k, δ k ≤ ε := fun k => by
    simp only [hδ]
    exact div_le_self hε.le (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
  have hδlim : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hApp := fun k => hA X g ph ph2 r j c W m χ ε (δ k) hg hph hlph hph2 hlph2 hr hj hbound hS
    hJ hL hχ hε hε50 hm (hδpos k) (hδle k)
  choose Fk hFk hFkb using hApp
  have hFkm : ∀ k, Measurable (Fk k) := fun k =>
    (Smooth.continuous n X.z hz _ (Holo.smooth n X.z _ (hFk k))).measurable
  have hshell : ∀ k, ∫⁻ x in shell n g ph r ε, ENNReal.ofReal (‖gt n X.z g c W x‖ ^ 2 *
      Real.exp (-wgt n g ph ph2 r j (δ k) x)) ∂vol n X.z ≤ G := by
    intro k
    refine setLIntegral_mono' hshm fun x hx => ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (fx_exp_neg_wgt_le_shell n g ph ph2 r j ε (δ k) hε x hx.1)
      (sq_nonneg _)
  have hdiff : ∀ k, otNorm n X.z ph ph2 j (fun x => cutExt n X.z g ph r c W χ ε x - Fk k x) ≤
      ENNReal.ofReal (κ' * 72) * G := by
    intro k
    have h4 := (hB g ph ph2 r j ε (δ k) hr hε hbound).2.2.2 hn (hδpos k) (hδle k)
    calc otNorm n X.z ph ph2 j (fun x => cutExt n X.z g ph r c W χ ε x - Fk k x)
        ≤ ∫⁻ x, ENNReal.ofReal κ' * ENNReal.ofReal (‖cutExt n X.z g ph r c W χ ε x - Fk k x‖ ^ 2 *
            (Real.exp (-wgt n g ph ph2 r j (δ k) x) /
              ((xx n g ph r ε x + 1) ^ 2 + eta n g ph r ε x))) ∂vol n X.z := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_mul hκ'pos.le]
          refine ENNReal.ofReal_le_ofReal ?_
          calc _ ≤ ‖cutExt n X.z g ph r c W χ ε x - Fk k x‖ ^ 2 *
                (κ' * (Real.exp (-wgt n g ph ph2 r j (δ k) x) /
                  ((xx n g ph r ε x + 1) ^ 2 + eta n g ph r ε x))) :=
                mul_le_mul_of_nonneg_left (h4 x) (sq_nonneg _)
            _ = _ := by ring
      _ = ENNReal.ofReal κ' * ∫⁻ x, ENNReal.ofReal (‖cutExt n X.z g ph r c W χ ε x - Fk k x‖ ^ 2 *
            (Real.exp (-wgt n g ph ph2 r j (δ k) x) /
              ((xx n g ph r ε x + 1) ^ 2 + eta n g ph r ε x))) ∂vol n X.z :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal κ' * (72 * G) := by
          gcongr
          exact (hFkb k).trans (by gcongr; exact hshell k)
      _ = ENNReal.ofReal (κ' * 72) * G := by
          rw [ENNReal.ofReal_mul hκ'pos.le, ENNReal.ofReal_ofNat, mul_assoc]
  set B := ((ENNReal.ofReal (κ' * 72) * G) ^ (1 / 2 : ℝ) +
    otNorm n X.z ph ph2 j (cutExt n X.z g ph r c W χ ε) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) with hBdef
  have hBfin : B ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGfin.ne)
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hF0fin.ne
  set μ : Measure M := (vol n X.z).withDensity
    (fun x => ENNReal.ofReal (Real.exp (-(ph2 x + ((n : ℝ) + j) * ph x)))) with hμ
  have hot : ∀ f : M → ℂ, otNorm n X.z ph ph2 j f = eLpNorm f 2 μ ^ (2 : ℝ) := fun f => by
    rw [fx_otNorm_eq_wint, fx_wint_eq_withDensity n X.z _ hψ₀c.measurable f, fx_lintegral_enorm_sq_eq]
  have hsq : ∀ f : M → ℂ, eLpNorm f 2 μ = otNorm n X.z ph ph2 j f ^ (1 / 2 : ℝ) := fun f => by
    rw [hot, ← ENNReal.rpow_mul]; norm_num
  have hFkB : ∀ k, otNorm n X.z ph ph2 j (Fk k) ≤ B := by
    intro k
    have htri : eLpNorm (Fk k) 2 μ ≤ eLpNorm (cutExt n X.z g ph r c W χ ε) 2 μ +
        eLpNorm (cutExt n X.z g ph r c W χ ε - Fk k) 2 μ := by
      have := eLpNorm_sub_le (p := 2) (μ := μ) hF0m.aestronglyMeasurable
        (hF0m.sub (hFkm k)).aestronglyMeasurable one_le_two
      convert this using 2
      funext x; simp
    rw [hot, hBdef]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    rw [hsq (cutExt n X.z g ph r c W χ ε), hsq (cutExt n X.z g ph r c W χ ε - Fk k)] at htri
    refine htri.trans ?_
    rw [add_comm]
    gcongr
    exact hdiff k
  have hevm : Measurable (ev n g ph r) := hevc.measurable
  have hlwm : ∀ t, Measurable (lw n g ph r t) := fun t => by
    unfold lw; exact (hevm.add_const _).log
  have hxxm : Measurable (xx n g ph r ε) := by
    unfold xx; exact measurable_const.sub (hlwm ε)
  have hetam : Measurable (eta n g ph r ε) := by
    unfold eta; exact hxxm.add hxxm.log
  have hwm : ∀ k, Measurable fun x => Real.exp (-wgt n g ph ph2 r j (δ k) x) /
      ((xx n g ph r ε x + 1) ^ 2 + eta n g ph r ε x) := fun k => by
    have : Measurable (wgt n g ph ph2 r j (δ k)) := by
      unfold wgt
      exact (hph2c.measurable.add (measurable_const.mul hphc.measurable)).add
        (measurable_const.mul (hlwm (δ k)))
    exact (Real.measurable_exp.comp this.neg).div (((hxxm.add_const 1).pow_const 2).add hetam)
  obtain ⟨Dm, hDm, hD⟩ := fx_denom_bounds n hB g ph ph2 r j ε hr hε hbound
  have hlim : ∀ p ∈ zeroSet n g, Tendsto (fun k => Fk k p) atTop (𝓝 (c p * jac n X.z g p)) := by
    intro p hp
    obtain ⟨e, he, hpe, ρ, hρ, C1, hC1, A, hball, hbb⟩ := fx_exists_ball_bounds n X.z hz g hg ph ph2
      hph hph2 r hr j ε hε p hp (W p) (hL.2 p hp).1 (hL.2 p hp).2.1
    have hF0p : cutExt n X.z g ph r c W χ ε p = c p * jac n X.z g p :=
      fx_cutExt_eq_of_mem n X.z g ph r c W m χ hχ ε hε hS hL p hp p (hL.2 p hp).2.1
        (by rw [fx_ev_eq_zero n g ph r p hp]; positivity)
    have hδ2 : Tendsto (fun k => δ k ^ 2) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
      · simpa using hδlim.pow 2
      · exact pow_pos (hδpos k) 2
    have key := fx_tendsto_zero_of_weighted n hn hV X.z hz e he p hpe ρ hρ hball
      (Real.exp (-A) / Dm) C1 (72 * G.toReal) (by positivity) hC1 (fun k => δ k ^ 2) hδ2
      (fun k x => cutExt n X.z g ph r c W χ ε x - Fk k x)
      (fun k x => Real.exp (-wgt n g ph ph2 r j (δ k) x) /
        ((xx n g ph r ε x + 1) ^ 2 + eta n g ph r ε x))
      (fun k => hF0m.sub (hFkm k)) hwm ?_ ?_ ?_
    · have := key.const_sub (c p * jac n X.z g p)
      simpa [hF0p] using this
    · intro k
      have h1 : DifferentiableOn ℂ (fun y => c p * jac n X.z g (e.symm y) - Fk k (e.symm y))
          (ball (X.z p) ρ) :=
        (((fx_differentiableOn_jac_chart n X.z g hg e he).mono hball).const_mul (c p)).sub
          ((hFk k e he).mono hball)
      refine h1.congr fun y hy => ?_
      obtain ⟨hU, hev, -, -⟩ := hbb y hy
      show cutExt n X.z g ph r c W χ ε (e.symm y) - Fk k (e.symm y) = _
      rw [fx_cutExt_eq_of_mem n X.z g ph r c W m χ hχ ε hε hS hL p hp _ hU hev]
    · intro k y hy
      obtain ⟨-, -, hevC, hψA⟩ := hbb y hy
      have hDx := hD (e.symm y)
      have hpos : 0 < ev n g ph r (e.symm y) + δ k ^ 2 := by
        have := fx_ev_nonneg n g ph r (e.symm y); have := hδpos k; positivity
      rw [fx_exp_neg_wgt n g ph ph2 r j (δ k) _ hpos]
      have h1 : (C1 * ‖y - X.z p‖ ^ 2 + δ k ^ 2) ^ (-(n : ℝ)) ≤
          (ev n g ph r (e.symm y) + δ k ^ 2) ^ (-(n : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hpos (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg n))
      have h2 : Real.exp (-A) ≤ Real.exp (-ph2 (e.symm y) - ((n : ℝ) + j) * ph (e.symm y)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hR : 0 ≤ (C1 * ‖y - X.z p‖ ^ 2 + δ k ^ 2) ^ (-(n : ℝ)) :=
        Real.rpow_nonneg (by positivity) _
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hDm hDx.1]
      exact mul_le_mul (mul_le_mul h2 h1 hR (Real.exp_pos _).le) hDx.2 hDx.1.le
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hpos.le _))
    · intro k
      refine (hFkb k).trans ?_
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hGfin.ne, ENNReal.ofReal_ofNat]
      gcongr
      exact hshell k
  obtain ⟨Fl, hFl, hFlp, hFlB⟩ := fx_exists_holo_limit n X _ hψ₀s hC hE hCVX (zeroSet n g) hS
    (fun p => c p * jac n X.z g p) B.toReal ENNReal.toReal_nonneg Fk hFk
    (fun k => by rw [← fx_otNorm_eq_wint, ENNReal.ofReal_toReal hBfin]; exact hFkB k) hlim
  refine ⟨Fl, hFl, hFlp, ?_⟩
  rw [fx_otNorm_eq_wint]
  exact hFlB.trans (ENNReal.ofReal_toReal hBfin).le
end ReciprocityTheory.L2DbarEstimates.I
