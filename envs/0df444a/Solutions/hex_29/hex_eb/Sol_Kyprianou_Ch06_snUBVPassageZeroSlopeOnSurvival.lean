-- Prove2me | solution 1 for Kyprianou.Ch06.snUBVPassageZeroSlopeOnSurvival
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:56:02.923464+00:00
-- url     : https://prove2.me/submissions/cfd0887c-1f43-4290-9ca9-6d063a30d771

import Theorems.hex_87.hex_b9.Thm_Kyprianou_Ch06_dyadicLaplaceMomentAlmostSureLimit
import Theorems.hex_7e.hex_d4.Thm_Kyprianou_Ch06_WorkerC_nnrealKilledExponentSlope
import Theorems.hex_62.hex_b2.Thm_Kyprianou_Ch06_strictUpperEntranceAEMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set Topology
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (psi : NNReal → Real) (Phi : NNReal → NNReal)
    (kill drift : NNReal) (ladderJump : Measure NNReal)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hNoPositiveJumps : nu (Set.Ioi 0) = 0)
    (hUnboundedVariation : ¬ (sigma2 = 0 ∧
      (∫⁻ y in {y : Real | |y| < 1},
        ENNReal.ofReal |y| ∂nu) < ⊤))
    (hLaplace : ∀ (t lambda : NNReal),
      (∫ omega,
        Real.exp ((lambda : Real) * X t omega) ∂P) =
          Real.exp ((t : Real) * psi lambda))
    (hRightInverse : ∀ a : NNReal,
      psi (Phi a) = (a : Real))
    (hLadderMeasure : ladderJump {0} = 0 ∧
      (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real))
        ∂ladderJump) < ⊤)
    (hLadderExponent : ∀ a : NNReal,
      (Phi a : Real) = (kill : Real) +
        (drift : Real) * (a : Real) +
        (∫⁻ y : NNReal,
          ENNReal.ofReal
            (1 - Real.exp (-(a : Real) * (y : Real)))
          ∂ladderJump).toReal)
    (hPassageTransform : ∀ (a x : NNReal),
      (∫ omega,
        if firstEntranceTime X 0 (Set.Ioi (x : Real)) omega = ⊤
        then (0 : Real)
        else Real.exp (-(a : Real) *
          (↑((firstEntranceTime X 0
             (Set.Ioi (x : Real)) omega).untopD 0) : Real)) ∂P) =
        Real.exp (-(x : Real) * (Phi a : Real)))
    (hDriftZero : drift = 0)
    (hSurvival :     (∀ᵐ omega ∂P, ∃ delta : NNReal, 0 < delta ∧
      ∀ x : NNReal, 0 < x → x < delta →
        firstEntranceTime X 0 (Set.Ioi (x : Real)) omega ≠ ⊤)) :
    (∀ᵐ omega ∂P,
      Tendsto (fun x : NNReal =>
        (firstEntranceTime X 0 (Set.Ioi (x : Real))
          omega).untopD 0 / x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  classical
  let r : ℕ → NNReal := fun n => 2^n
  let d : ℕ → NNReal := fun n => (r n)⁻¹
  let a : ℕ → ℝ := fun n => (d n : ℝ) * (Phi (r n) : ℝ)
  let T : NNReal → Omega → WithTop NNReal := fun x => firstEntranceTime X 0 (Ioi (x : ℝ))
  let Z : ℕ → Omega → ℝ := fun n w =>
    if T (d n) w = ⊤ then 0 else Real.exp (-(r n : ℝ) * NNReal.toReal ((T (d n) w).untopD 0))
  have hrpos (n : ℕ) : 0 < r n := pow_pos (by norm_num) _
  have hdpos (n : ℕ) : 0 < d n := inv_pos.mpr (hrpos n)
  have hrnext (n : ℕ) : r (n+1) = 2 * r n := by
    simp [r,pow_succ,mul_comm]
  have hdnext (n : ℕ) : d n = 2 * d (n+1) := by
    dsimp [d]
    rw [hrnext]
    field_simp [(hrpos n).ne']
  have hdanti : Antitone d := by
    apply antitone_nat_of_succ_le
    intro n
    rw [hdnext n]
    linarith [show 0 ≤ d (n+1) from bot_le]
  have hrt : Tendsto (fun n => (r n : ℝ)) atTop atTop := by
    simpa [r,NNReal.coe_pow] using
      (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))
  have hdt : Tendsto d atTop (nhds 0) := by
    apply NNReal.tendsto_coe.mp
    simpa [d,NNReal.coe_inv,Function.comp_def] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hrt
  have halim : Tendsto a atTop (nhds 0) := by
    have h := Kyprianou.Ch06.WorkerC.nnrealKilledExponentSlope kill drift ladderJump
      hLadderMeasure.2
    rw [hDriftZero] at h
    have hh := h.comp hrt
    convert hh using 1
    · funext n
      dsimp [Function.comp_def,a,d]
      rw [hLadderExponent (r n), hDriftZero]
      norm_num
      ring
    · norm_num
  have hZm (n : ℕ) : AEMeasurable (Z n) P := by
    have hm : AEMeasurable (T (d n)) P := strictUpperEntranceAEMeasurable P X hX _
    let U := hm.mk (T (d n))
    have hU : Measurable U := hm.measurable_mk
    let g : Omega → ℝ := fun w => if U w = ⊤ then 0
      else Real.exp (-(r n : ℝ) * NNReal.toReal ((U w).untopD 0))
    have hg : Measurable g := by
      apply Measurable.ite (measurableSet_eq_fun hU measurable_const) measurable_const
      exact (measurable_const.mul
        (NNReal.continuous_coe.measurable.comp (hU.untopD 0))).exp
    apply hg.aemeasurable.congr
    filter_upwards [hm.ae_eq_mk] with w hw
    simp only [g,Z,U,hw]
  have hZb (n : ℕ) : ∀ᵐ w ∂P, 0 ≤ Z n w ∧ Z n w ≤ 1 := by
    filter_upwards [] with w
    dsimp [Z]
    split_ifs
    · norm_num
    · exact ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (r n).property)
          ((T (d n) w).untopD 0).property)⟩
  have hZ1 (n : ℕ) : (∫ w, Z n w ∂P) = Real.exp (-(a n)) := by
    simpa [Z,a,T,neg_mul] using hPassageTransform (r n) (d n)
  have hZ2 (n : ℕ) : (∫ w, (Z n w)^2 ∂P) = Real.exp (-2 * a (n+1)) := by
    have hEq : (fun w => (Z n w)^2) = fun w => if T (d n) w = ⊤ then 0
        else Real.exp (-(r (n+1) : ℝ) * NNReal.toReal ((T (d n) w).untopD 0)) := by
      funext w
      dsimp [Z]
      split_ifs
      · simp
      · rw [pow_two,← Real.exp_add,hrnext,NNReal.coe_mul,NNReal.coe_two]
        congr 1
        ring
    rw [hEq]
    change (∫ w, if firstEntranceTime X 0 (Ioi (d n : ℝ)) w = ⊤ then 0
      else Real.exp (-(r (n+1) : ℝ) * NNReal.toReal ((T (d n) w).untopD 0)) ∂P) = _
    rw [hPassageTransform (r (n+1)) (d n)]
    congr 1
    rw [hdnext n,NNReal.coe_mul,NNReal.coe_two]
    dsimp [a]
    ring
  have hZ := dyadicLaplaceMomentAlmostSureLimit P Z a hZm hZb
    (fun n => by dsimp [a]; positivity) halim hZ1 hZ2
  have hTmon (w : Omega) : Monotone (fun x => T x w) := by
    intro x y hxy
    change sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | 0 < t ∧ (0 : ℝ) + X t w ∈ Ioi (x : ℝ)}) ≤
      sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | 0 < t ∧ (0 : ℝ) + X t w ∈ Ioi (y : ℝ)})
    apply sInf_le_sInf
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨t,⟨ht.1,(NNReal.coe_le_coe.mpr hxy).trans_lt ht.2⟩,rfl⟩
  have hcover (N : ℕ) (x : NNReal) (hx : 0 < x) (hxN : x < d N) :
      ∃ n : ℕ, N ≤ n ∧ d (n+1) ≤ x ∧ x ≤ d n := by
    have he := (tendsto_order.1 hdt).2 x hx
    obtain ⟨m,hm⟩ := eventually_atTop.1 he
    have hEx : ∃ m : ℕ, d m ≤ x := ⟨m,(hm m le_rfl).le⟩
    let k := Nat.find hEx
    have hk : d k ≤ x := Nat.find_spec hEx
    have hkN : N < k := by
      by_contra h
      exact (not_lt_of_ge ((hdanti (not_lt.mp h)).trans hk)) hxN
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    refine ⟨n,by omega,?_,?_⟩
    · rw [hn] at hk
      exact hk
    · apply le_of_not_ge
      intro h
      exact Nat.find_min hEx (by omega : n < Nat.find hEx) h
  filter_upwards [hSurvival,hZ] with w hw hz
  obtain ⟨D,hD,hfin⟩ := hw
  have hfinD : ∀ᶠ n in atTop, T (d n) w ≠ ⊤ :=
    ((tendsto_order.1 hdt).2 D hD).mono (fun n hn => hfin (d n) (hdpos n) hn)
  have hlog : Tendsto (fun n => Real.log (Z n w)) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      ((Real.continuousAt_log (show (1 : ℝ) ≠ 0 by norm_num)).tendsto.comp hz)
  have hreal : Tendsto (fun n => NNReal.toReal ((T (d n) w).untopD 0) / (d n : ℝ))
      atTop (nhds 0) := by
    have h := hlog.neg
    simp only [neg_zero] at h
    apply h.congr'
    filter_upwards [hfinD] with n hn
    simp [Z,hn,Real.log_exp,d,NNReal.coe_inv]
    ring
  have hslope : Tendsto (fun n => (T (d n) w).untopD 0 / d n) atTop (nhds 0) :=
    NNReal.tendsto_coe.mp (by simpa [NNReal.coe_div] using hreal)
  apply tendsto_order.mpr
  constructor
  · intro x hx
    exact (not_lt_of_ge (show 0 ≤ x from bot_le) hx).elim
  · intro e he
    have he2 : 0 < e/2 := by positivity
    have hs := (tendsto_order.1 hslope).2 (e/2) he2
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (hs.and ((tendsto_order.1 hdt).2 D hD))
    have hDN := (hN N le_rfl).2
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [Iio_mem_nhds (hdpos N)] with x hx hxpos
    have hx' : 0 < x := hxpos
    obtain ⟨n,hn,hlo,hhi⟩ := hcover N x hx' hx
    have hnd := (hN n hn).2
    have hTfin : T (d n) w ≠ ⊤ := hfin _ (hdpos n) hnd
    have hTle := WithTop.untopD_mono (a := (0 : NNReal)) hTfin (hTmon w hhi)
    have hsmall := (div_lt_iff₀ (hdpos n)).mp (hN n hn).1
    have hdx : d n ≤ 2*x := by rw [hdnext]; exact mul_le_mul_of_nonneg_left hlo (by positivity)
    have hscale : e / 2 * d n ≤ e*x := by
      calc
        _ ≤ e/2*(2*x) := mul_le_mul_of_nonneg_left hdx (by positivity)
        _ = _ := by ring
    exact (div_lt_iff₀ hx').mpr (hTle.trans_lt (hsmall.trans_le hscale))
