-- Prove2me | solution 1 for BenchmarkTracking.Verification.psi_bounded
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:02:07.638842+00:00
-- url     : https://prove2.me/submissions/690581ef-d382-461b-8366-a9ca0c144724
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation
import Theorems.hex_da.hex_1a.Thm_BenchmarkTracking_Verification_lemma_3_4
import Theorems.hex_66.hex_08.Thm_BenchmarkTracking_Verification_phi_rh_bounded

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace BenchmarkTracking.Verification.PsiB

theorem zext_mono {u : ℝ → ℝ} (hm : Monotone u) (h0 : ∀ t, 0 ≤ u t) :
    Monotone (fun t => if 0 ≤ t then u t else 0) := by
  intro a b hab
  dsimp only
  split_ifs with ha hb hb
  · exact hm hab
  · exact absurd (ha.trans hab) hb
  · exact h0 b
  · exact le_rfl

theorem zext_rc {u : ℝ → ℝ} (hu : Continuous u) (x : ℝ) :
    ContinuousWithinAt (fun t => if 0 ≤ t then u t else 0) (Ici x) x := by
  rcases le_or_gt 0 x with hx | hx
  · apply (hu.continuousWithinAt (s := Ici x) (x := x)).congr
    · intro y hy; rw [if_pos (hx.trans hy)]
    · rw [if_pos hx]
  · apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [if_neg (not_le.mpr hy)]

/-- running maximum of `g` on `[0, t ∨ 0]` -/
noncomputable def runMax (g : ℝ → ℝ) (t : ℝ) : ℝ := sSup (g '' Icc 0 (max t 0))

theorem runMax_eq' (g : ℝ → ℝ) (t : ℝ) :
    runMax g t = sSup ((fun u => g (u * max t 0)) '' Icc 0 1) := by
  unfold runMax
  rw [← image_image g (fun u => u * max t 0), image_mul_right_Icc zero_le_one (le_max_right t 0),
    zero_mul, one_mul]

theorem runMax_continuous {g : ℝ → ℝ} (hg : Continuous g) : Continuous (runMax g) := by
  have : runMax g = fun t => sSup ((fun u => g (u * max t 0)) '' Icc 0 1) := by
    funext t; exact runMax_eq' g t
  rw [this]
  apply isCompact_Icc.continuous_sSup
  show Continuous (fun p : ℝ × ℝ => g (p.2 * max p.1 0))
  exact hg.comp (continuous_snd.mul (continuous_fst.max continuous_const))

theorem runMax_mono {g : ℝ → ℝ} (hg : Continuous g) : Monotone (runMax g) := by
  intro a b hab
  unfold runMax
  apply csSup_le_csSup (isCompact_Icc.image hg).bddAbove
  · exact (nonempty_Icc.mpr (le_max_right a 0)).image g
  · exact image_mono (Icc_subset_Icc le_rfl (max_le_max hab le_rfl))

theorem reg_eq {g : ℝ → ℝ} (hg : Continuous g) (h t : ℝ) (ht : 0 ≤ t) :
    RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t = max (runMax g t - h) 0 := by
  unfold RankBasedSDI.LoadBalancing.skorokhodReg runMax
  rw [max_eq_left ht]
  have hfun : (fun s => max (-(h - g s)) 0) = (fun x => max (x - h) 0) ∘ g := by
    funext s; simp only [Function.comp, neg_sub]
  rw [hfun, image_comp]
  symm
  exact Monotone.map_csSup_of_continuousAt (f := fun x => max (x - h) 0) (A := g '' Icc 0 t)
    ((continuous_id.sub continuous_const).max continuous_const).continuousAt
    (fun a b hab => max_le_max (by linarith) le_rfl)
    ((nonempty_Icc.mpr ht).image g) (isCompact_Icc.image hg).bddAbove

theorem clamp_mono {h : ℝ} (hh : 0 ≤ h) :
    Monotone (fun x : ℝ => max x 0 - max (x - h) 0) := by
  intro a b hab
  dsimp only
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
    rcases le_total (a - h) 0 with hah | hah <;> rcases le_total (b - h) 0 with hbh | hbh <;>
    simp only [max_eq_left, max_eq_right, ha, hb, hah, hbh] <;> linarith

theorem clamp_nonneg {h : ℝ} (hh : 0 ≤ h) (x : ℝ) : 0 ≤ max x 0 - max (x - h) 0 := by
  have : max (x - h) 0 ≤ max x 0 := max_le_max (by linarith) le_rfl
  linarith

/-- Stieltjes integral comparison: for a continuous path `g`, the regulator with initial value
`h ≥ 0` has a smaller Lebesgue–Stieltjes measure than the regulator with initial value `0`. -/
theorem stieltjes_le {g : ℝ → ℝ} (hg : Continuous g) {h : ℝ} (hh : 0 ≤ h)
    {f₁ f₂ : ℝ → ℝ≥0∞} (hf : ∀ s, 0 ≤ s → f₁ s ≤ f₂ s) :
    stieltjesLIntegral (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t) f₁ ≤
      stieltjesLIntegral (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => 0 - g s) t)
        f₂ := by
  set Mg := runMax g with hMg
  have hMc : Continuous Mg := runMax_continuous hg
  have hMm : Monotone Mg := runMax_mono hg
  set uh : ℝ → ℝ := fun t => max (Mg t - h) 0 with huh
  set u0 : ℝ → ℝ := fun t => max (Mg t - 0) 0 with hu0
  set uD : ℝ → ℝ := fun t => max (Mg t) 0 - max (Mg t - h) 0 with huD
  have ehz : zeroExt (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t) =
      fun t => if 0 ≤ t then uh t else 0 := by
    funext t; unfold zeroExt; split_ifs with ht
    · exact reg_eq hg h t ht
    · rfl
  have e0z : zeroExt (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => 0 - g s) t) =
      fun t => if 0 ≤ t then u0 t else 0 := by
    funext t; unfold zeroExt; split_ifs with ht
    · exact reg_eq hg 0 t ht
    · rfl
  have uhm : Monotone uh := fun a b hab => max_le_max (by linarith [hMm hab]) le_rfl
  have u0m : Monotone u0 := fun a b hab => max_le_max (by linarith [hMm hab]) le_rfl
  have uDm : Monotone uD := fun a b hab => clamp_mono hh (hMm hab)
  have uhc : Continuous uh := (hMc.sub continuous_const).max continuous_const
  have u0c : Continuous u0 := (hMc.sub continuous_const).max continuous_const
  have uDc : Continuous uD :=
    (hMc.max continuous_const).sub ((hMc.sub continuous_const).max continuous_const)
  have Ph : Monotone (zeroExt (fun t =>
      RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t)) ∧
      ∀ x, ContinuousWithinAt (zeroExt (fun t =>
        RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t)) (Ici x) x := by
    rw [ehz]; exact ⟨zext_mono uhm (fun t => le_max_right _ _), zext_rc uhc⟩
  have P0 : Monotone (zeroExt (fun t =>
      RankBasedSDI.LoadBalancing.skorokhodReg (fun s => 0 - g s) t)) ∧
      ∀ x, ContinuousWithinAt (zeroExt (fun t =>
        RankBasedSDI.LoadBalancing.skorokhodReg (fun s => 0 - g s) t)) (Ici x) x := by
    rw [e0z]; exact ⟨zext_mono u0m (fun t => le_max_right _ _), zext_rc u0c⟩
  let SD : StieltjesFunction ℝ :=
    StieltjesFunction.mk (fun t => if 0 ≤ t then uD t else 0)
      (zext_mono uDm (fun t => clamp_nonneg hh _)) (zext_rc uDc)
  have hsum : StieltjesFunction.mk _ P0.1 P0.2 = StieltjesFunction.mk _ Ph.1 Ph.2 + SD := by
    ext t
    show zeroExt _ t = zeroExt _ t + (if 0 ≤ t then uD t else 0)
    rw [ehz, e0z]
    dsimp only
    split_ifs
    · simp only [huD, huh, hu0, sub_zero]; ring
    · simp
  unfold stieltjesLIntegral
  rw [dif_pos Ph, dif_pos P0, hsum, StieltjesFunction.measure_add]
  calc ∫⁻ t in Ici 0, f₁ t ∂(StieltjesFunction.mk _ Ph.1 Ph.2).measure
      ≤ ∫⁻ t in Ici 0, f₂ t ∂(StieltjesFunction.mk _ Ph.1 Ph.2).measure :=
        setLIntegral_mono' measurableSet_Ici (fun s hs => hf s hs)
    _ ≤ ∫⁻ t in Ici 0, f₂ t ∂((StieltjesFunction.mk _ Ph.1 Ph.2).measure + SD.measure) :=
        lintegral_mono' (Measure.restrict_mono subset_rfl
          (Measure.le_add_right le_rfl)) (fun _ => le_rfl)

theorem bm_cont {Ω : Type*} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ ω, Continuous (fun t => B t ω)) (i : Fin 3) (ω : Ω) :
    Continuous (fun s : ℝ => bm B i s ω) := by
  have h1 : Continuous (fun u : ℝ≥0 => B u ω i) := (PiLp.continuous_apply 2 _ i).comp (hc ω)
  exact h1.comp continuous_real_toNNReal

theorem procR_mono {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ ω, Continuous (fun t => B t ω)) (ω : Ω) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    procR M ρ B 0 s ω ≤ procR M ρ B r s ω := by
  set X : ℝ → ℝ := fun u => -((M.alpha ^ 2 / 2 - ρ) * u + M.alpha * bm B 1 u ω) with hX
  have hXc : Continuous X :=
    ((continuous_const.mul continuous_id).add (continuous_const.mul (bm_cont hc 1 ω))).neg
  have hreg : ∀ a : ℝ, regR M ρ B a s ω = max (runMax X s - a) 0 := by
    intro a
    unfold regR
    rw [← reg_eq hXc a s hs]
    congr 1
    funext u; simp only [hX]; ring
  unfold procR
  rw [hreg, hreg]
  have : max (runMax X s - 0) 0 ≤ r + max (runMax X s - r) 0 := by
    rw [sub_zero]
    apply max_le
    · linarith [le_max_left (runMax X s - r) 0]
    · linarith [le_max_right (runMax X s - r) 0]
  linarith

theorem expectG_le {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (Pr : Measure Ω) {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ ω, Continuous (fun t => B t ω)) {r h : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h) :
    expectG M ρ Pr B r h ≤ expectG M ρ Pr B 0 0 := by
  unfold expectG
  apply lintegral_mono
  intro ω
  set gG : ℝ → ℝ := fun u => M.muB * u + M.sigmaB * bm B 0 u ω with hgG
  have hgc : Continuous gG :=
    (continuous_const.mul continuous_id).add (continuous_const.mul (bm_cont hc 0 ω))
  have hpath : ∀ a : ℝ, (fun t => regG M B a t ω) =
      fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => a - gG s) t := by
    intro a; funext t; unfold regG; congr 1; funext u; simp only [hgG]; ring
  dsimp only
  rw [hpath h, hpath 0]
  apply stieltjes_le hgc hh
  intro s hs
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  linarith [procR_mono M ρ hc ω hr hs]

theorem reflected_nonneg {g : ℝ → ℝ} (hg : Continuous g) (a s : ℝ) (hs : 0 ≤ s) :
    0 ≤ a - g s + RankBasedSDI.LoadBalancing.skorokhodReg (fun u => a - g u) s := by
  rw [reg_eq hg a s hs]
  have : g s ≤ runMax g s := by
    unfold runMax
    rw [max_eq_left hs]
    exact le_csSup (isCompact_Icc.image hg).bddAbove (mem_image_of_mem g ⟨hs, le_rfl⟩)
  linarith [le_max_left (runMax g s - a) 0]

theorem xi_bound {d : ℕ} (M : Params d) (ρ : ℝ) (hρ0 : 0 < ρ) {Ω : Type*} [MeasurableSpace Ω]
    (Pr : Measure Ω) [IsProbabilityMeasure Pr] (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3))
    {r h C : ℝ} (hC : ∀ ω s, 0 ≤ s → |phiRH M ρ Pr B (procR M ρ B r s ω) (procH M B h s ω)| ≤ C) :
    |xiRep M ρ Pr B r h| ≤ |M.kappa1| * (C / ρ) := by
  have hint : IntegrableOn (fun s : ℝ => C * Real.exp (-ρ * s)) (Ici 0) := by
    apply Integrable.const_mul
    exact (integrableOn_Ici_iff_integrableOn_Ioi (f := fun s : ℝ => Real.exp (-ρ * s))).mpr (integrableOn_exp_mul_Ioi (by linarith) 0)
  have hval : ∫ s in Ici (0:ℝ), C * Real.exp (-ρ * s) = C / ρ := by
    rw [integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_mul_Ioi (by linarith)]
    field_simp
    simp
  have hin : ∀ ω, |∫ s in Ici (0 : ℝ),
      Real.exp (-ρ * s) * phiRH M ρ Pr B (procR M ρ B r s ω) (procH M B h s ω)| ≤ C / ρ := by
    intro ω
    rw [← hval, ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le hint
    rw [ae_restrict_iff' measurableSet_Ici]
    refine Filter.Eventually.of_forall (fun s hs => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC ω s hs) (Real.exp_pos _).le
  unfold xiRep
  rw [abs_mul, abs_neg]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  have := norm_integral_le_of_norm_le_const (μ := Pr) (C := C / ρ)
    (f := fun ω => ∫ s in Ici (0 : ℝ),
      Real.exp (-ρ * s) * phiRH M ρ Pr B (procR M ρ B r s ω) (procH M B h s ω))
    (Filter.Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs]; exact hin ω))
  simpa using this

end BenchmarkTracking.Verification.PsiB

open BenchmarkTracking.Verification BenchmarkTracking.Verification.PsiB

theorem solution {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hσB : M.sigmaB ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B) :
    ∃ C : ℝ, ∀ r h : ℝ, 0 ≤ r → 0 ≤ h → |psiRep M ρ Pr B r h| ≤ C := by
  have hfin := (lemma_3_4 M hM ρ hρ0 hσB Pr B hB).1 0 0 le_rfl le_rfl
  have hφ := phi_rh_bounded M hM ρ hρ0 hσB Pr B hB
  have hβ : 0 < M.beta := hM.2.2.2.2.2.2.2.1
  refine ⟨M.beta * (expectG M ρ Pr B 0 0).toReal + |M.kappa1| * (M.beta / ρ), ?_⟩
  intro r h hr hh
  unfold psiRep
  have h1 : |phiRep M ρ Pr B r h| ≤ M.beta * (expectG M ρ Pr B 0 0).toReal := by
    unfold phiRep
    rw [abs_mul, abs_neg, abs_of_pos hβ, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono hfin.ne (expectG_le M ρ Pr hB.2.1 hr hh)) hβ.le
  have h2 : |xiRep M ρ Pr B r h| ≤ |M.kappa1| * (M.beta / ρ) := by
    apply xi_bound M ρ hρ0 Pr B
    intro ω s hs
    apply hφ
    · have hXc : Continuous (fun u => -((M.alpha ^ 2 / 2 - ρ) * u + M.alpha * bm B 1 u ω)) :=
        ((continuous_const.mul continuous_id).add (continuous_const.mul (bm_cont hB.2.1 1 ω))).neg
      have := reflected_nonneg hXc r s hs
      unfold procR regR
      convert this using 2
      · ring
      · congr 1; funext u; ring
    · have hgc : Continuous (fun u => M.muB * u + M.sigmaB * bm3 M B u ω) :=
        (continuous_const.mul continuous_id).add (continuous_const.mul
          ((continuous_const.mul (bm_cont hB.2.1 1 ω)).add
            (continuous_const.mul (bm_cont hB.2.1 0 ω))))
      have := reflected_nonneg hgc h s hs
      unfold procH regK
      convert this using 2
      · ring
      · congr 1; funext u; ring
  exact (abs_add_le _ _).trans (add_le_add h1 h2)
