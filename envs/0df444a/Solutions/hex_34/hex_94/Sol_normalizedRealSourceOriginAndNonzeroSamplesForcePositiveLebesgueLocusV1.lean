-- Prove2me | solution 1 for normalizedRealSourceOriginAndNonzeroSamplesForcePositiveLebesgueLocusV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:54:21.588837+00:00
-- url     : https://prove2.me/submissions/b553d05f-77ca-4738-881e-8622ebeecde4

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_d8.hex_48.Thm_unitResolventExactDiscountAndEntranceTestsForAnyShrinkingRadiiV1
import Theorems.hex_76.hex_1e.Thm_realSourceOriginAndNonzeroSamplesYieldArbitrarilySmallHighDiscountedHitsV1
import Theorems.hex_d0.hex_77.Thm_levyDiscountsWithPositiveOriginAvoidIntermediateSmallValuesV1
import Theorems.hex_35.hex_2f.Thm_levyFirstHitDiscountSupermultiplicativeAtNonzeroInputsV1
import Theorems.hex_8e.hex_d4.Thm_nearOriginHighDiscountPackingForcesPositiveLebesgueLocusV1
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

open Kyprianou.Ch06
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (hLev : IsLevyProcess X P) (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (hRC : F.IsRightContinuous)
    (u : ℕ → NNReal) (hu : ∀ n, 0 < u n) (huL : Tendsto u atTop (𝓝 0))
    (hu0 : ∀ n, ∀ᵐ w ∂P, X (u n) w ≠ 0)
    (M : Measure ℝ) [IsProbabilityMeasure M]
    (hM : ∀ B : Set ℝ, MeasurableSet B → M B =
      ∫⁻ t : ℝ, P {w | X t.toNNReal w ∈ B} ∂expMeasure 1)
    (hRet : 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = 0}) :
    0 < volume {x | 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x}} := by
  have extendedFirstPointHittingDiscountEqualsSupremumOfPositiveContactDiscountsV1
      {Ω : Type} (X : NNReal → Ω → ℝ) (w : Ω) (z : ℝ) :
      let t := Kyprianou.Ch03.firstHittingTime X {z} w
      (if t = ⊤ then (0:ℝ≥0∞) else ENNReal.ofReal (Real.exp (-((t.untopD 0:NNReal):ℝ)))) =
        ⨆ u : Ioi (0:NNReal), if X u w = z then
          ENNReal.ofReal (Real.exp (-((u:NNReal):ℝ))) else 0 := by
    classical
    let S := {t : NNReal | 0 < t ∧ X t w = z}
    let g (t : NNReal) := ENNReal.ofReal (Real.exp (-(t:ℝ)))
    let V := ⨆ u : Ioi (0:NNReal), if X u w = z then g u else 0
    let A := Kyprianou.Ch03.firstHittingTime X {z} w
    have hA : A = sInf ((fun t : NNReal => (t : WithTop NNReal)) '' S) := rfl
    change (if A = ⊤ then 0 else g (A.untopD 0)) = V
    by_cases hS : S.Nonempty
    · have hb : BddBelow S := ⟨0,fun _ _ => zero_le⟩
      rw [hA,← WithTop.coe_sInf' hS hb,if_neg WithTop.coe_ne_top,WithTop.untopD_coe]
      apply le_antisymm
      · have hG : Continuous g :=
          ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp NNReal.continuous_coe.neg)
        change g (sInf S) ∈ Iic V
        rw [← (isClosed_Iic : IsClosed (Iic V)).closure_eq]
        apply (hG.continuousWithinAt (s := S)).mem_closure (csInf_mem_closure hS hb)
        intro u hu
        change g u ≤ V
        have h' : (if X u w = z then g u else 0) ≤ V :=
          iSup_le_iff.mp (show V ≤ V from le_rfl) ⟨u,hu.1⟩
        simpa only [if_pos hu.2] using h'
      · apply iSup_le
        intro u
        by_cases hu : X u w = z
        · rw [if_pos hu]
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          apply neg_le_neg
          exact_mod_cast (csInf_le hb (show (u:NNReal) ∈ S from ⟨u.property,hu⟩))
        · rw [if_neg hu]
          exact bot_le
    · have hE : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
      rw [hA,hE,image_empty,sInf_empty,if_pos rfl]
      apply le_antisymm bot_le
      apply iSup_le
      intro u
      by_cases hu : X u w = z
      · exact (hS ⟨u,⟨u.property,hu⟩⟩).elim
      · rw [if_neg hu]
        exact le_rfl

  have arbitrarilySmallHighValuesGiveDecreasingPositiveRadiusSequenceV1
      (A : ℝ → Prop)
      (hA : ∀ ε : ℝ, 0 < ε → ∃ x : ℝ, x ≠ 0 ∧ |x| < ε ∧ A x) :
      ∃ s : ℕ → ℝ, (∀ n, s n ≠ 0) ∧ (∀ n, |s n| ≤ 6) ∧ (∀ n, A (s n)) ∧
        Antitone (fun n => |s n|/6) ∧ Tendsto (fun n => |s n|/6) atTop (𝓝 0) := by
    classical
    let select (ε : ℝ) (hε : 0 < ε) : {x : ℝ // x ≠ 0 ∧ |x| < ε ∧ A x} :=
      ⟨Classical.choose (hA ε hε),Classical.choose_spec (hA ε hε)⟩
    let S : ℕ → {x : ℝ // x ≠ 0 ∧ A x} :=
      Nat.rec (let y := select 1 zero_lt_one; ⟨y.1,y.2.1,y.2.2.2⟩)
        (fun _ y => let z := select (|y.1|/2) (by exact div_pos (abs_pos.mpr y.2.1) (by norm_num));
          ⟨z.1,z.2.1,z.2.2.2⟩)
    let s := fun n => (S n).1
    have hs0 : |s 0| < 1 := (select 1 zero_lt_one).2.2.1
    have hsD (n : ℕ) : |s (n+1)| < |s n|/2 :=
      (select (|s n|/2) (div_pos (abs_pos.mpr (S n).2.1) (by norm_num))).2.2.1
    have hsL (n : ℕ) : |s n| ≤ (1/2:ℝ)^n := by
      induction n with
      | zero => simpa only [pow_zero] using hs0.le
      | succ n ih =>
        rw [pow_succ]
        linarith [hsD n]
    have ha : Antitone (fun n => |s n|) := antitone_nat_of_succ_le
      (fun n => by linarith [hsD n,abs_nonneg (s n)])
    refine ⟨s,fun n => (S n).2.1,fun n => (ha (Nat.zero_le n)).trans (hs0.le.trans (by norm_num)),
      fun n => (S n).2.2,fun i j hij => div_le_div_of_nonneg_right (ha hij) (by norm_num),?_⟩
    have hl : Tendsto (fun n => |s n|) atTop (𝓝 0) :=
      squeeze_zero (fun n => abs_nonneg _) hsL (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    simpa only [zero_div] using hl.div_const (6:ℝ)
  classical
  let r₀ (n : ℕ) : ℝ := (1/2:ℝ)^n
  have hr₀ (n : ℕ) : 0 < r₀ n := by dsimp [r₀]; positivity
  have hra₀ : Antitone r₀ := by
    apply antitone_nat_of_succ_le
    intro n
    change (1/2:ℝ)^(n+1) ≤ (1/2:ℝ)^n
    rw [pow_succ]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (by norm_num : (1/2:ℝ) ≤ 1) (hr₀ n).le
  have hrL₀ : Tendsto r₀ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun v => X v w) (Ici t) t :=
    hX.2.2.2.2.mono (fun _ hw t => (hw t).1)
  obtain ⟨H,G₀,hHm,hH,hH1,hE,_,_,_,hLower,_⟩ :=
    unitResolventExactDiscountAndEntranceTestsForAnyShrinkingRadiiV1 P F X hLev hX.1 hF hRC hX.2.1 hr
      r₀ hr₀ hra₀ hrL₀ M hM
  have hRet' : 0 < H 0 := (hE 0).mpr hRet
  have hRetReal : 0 < (H 0).toReal :=
    ENNReal.toReal_pos hRet'.ne' ((hH1 0).trans_lt ENNReal.one_lt_top).ne
  let k (t : WithTop NNReal) := if t = ⊤ then (0:ℝ≥0∞) else
    ENNReal.ofReal (Real.exp (-((t.untopD 0:NNReal):ℝ)))
  have hHk (x : ℝ) : H x = ∫⁻ w, k (Kyprianou.Ch03.firstHittingTime X {x} w) ∂P := by
    rw [hH]
    exact lintegral_congr (fun w => (extendedFirstPointHittingDiscountEqualsSupremumOfPositiveContactDiscountsV1 X w x).symm)
  have hAddEN (x y : ℝ) : H x * H y ≤ H (x+y) := by
    by_cases hx : x = 0
    · subst x
      rw [zero_add]
      calc
        H 0 * H y ≤ 1 * H y := by gcongr; exact hH1 0
        _ = _ := one_mul _
    by_cases hy : y = 0
    · subst y
      rw [add_zero]
      calc
        H x * H 0 ≤ H x * 1 := by gcongr; exact hH1 0
        _ = _ := mul_one _
    rw [hHk,hHk,hHk]
    exact levyFirstHitDiscountSupermultiplicativeAtNonzeroInputsV1 P F X hLev hX.1 hF hRC hX.2.1 hr x y hx hy
  have hAdd (x y : ℝ) : (H x).toReal * (H y).toReal ≤ (H (x+y)).toReal := by
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono ((hH1 _).trans_lt ENNReal.one_lt_top).ne (hAddEN x y)
  obtain ⟨ε,hε,hGap⟩ := levyDiscountsWithPositiveOriginAvoidIntermediateSmallValuesV1 P F X hLev hF H hH hH1 hRetReal
  have hHigh := realSourceOriginAndNonzeroSamplesYieldArbitrarilySmallHighDiscountedHitsV1 P X hX u hu huL hu0 H hH hRetReal
  obtain ⟨s,hs,hs1,hsHigh,hra,hrL⟩ := arbitrarilySmallHighValuesGiveDecreasingPositiveRadiusSequenceV1
    (fun x => 3*(H 0).toReal/4 ≤ (H x).toReal) hHigh
  obtain ⟨H',G,_,hHE,_,_,hGm,hG1,hGL,_,hUpper⟩ :=
    unitResolventExactDiscountAndEntranceTestsForAnyShrinkingRadiiV1 P F X hLev hX.1 hF hRC hX.2.1 hr
      (fun n => |s n|/6) (fun n => div_pos (abs_pos.mpr (hs n)) (by norm_num)) hra hrL M hM
  have heH : H' = H := funext (fun x => (hHE x).trans (hH x).symm)
  subst H'
  have hPos := nearOriginHighDiscountPackingForcesPositiveLebesgueLocusV1
    M H hHm hH1 hRetReal hAdd ε hε hGap s hs hs1 hsHigh hLower G hGm hG1 hGL hUpper
  have hEvents : {x | 0 < H x} = {x | 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x}} := Set.ext hE
  exact hEvents ▸ hPos
