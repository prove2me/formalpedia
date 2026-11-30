-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.actualInverseClockComplexJointMeshMixedMomentV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:23:08.298583+00:00
-- url     : https://prove2.me/submissions/13968af0-38cd-4e2f-badf-bb7e39ee096c

import Theorems.hex_ae.hex_5d.Thm_Kyprianou_Ch06_actualInverseClockKilledTimeRectangleLaw
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_4d.hex_9b.Thm_Kyprianou_Ch06_Bridges_randomLevelInverseClockAEMeasurableV2
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Rectangle factorisation of restricted laws gives factorisation of product rewards. -/
private theorem complexRect {Omega A B : Type} [MeasurableSpace Omega]
    [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure Omega) [IsFiniteMeasure P]
    (Y : Omega → A) (Z I : Omega → B)
    (hY : Measurable Y) (hZ : Measurable Z) (hI : Measurable I)
    (S U V : Set Omega)
    (hrect : ∀ (C : Set A) (D : Set B), MeasurableSet C → MeasurableSet D →
      P (S ∩ (Y ⁻¹' C ∩ Z ⁻¹' D)) = P (U ∩ Y ⁻¹' C) * P (V ∩ I ⁻¹' D))
    (f : A → Complex) (g : B → Complex) (hf : Measurable f) (hg : Measurable g) :
    (∫ w in S, f (Y w) * g (Z w) ∂P) =
      (∫ w in U, f (Y w) ∂P) * ∫ w in V, g (I w) ∂P := by
  let m := Measure.map Y (P.restrict U)
  let n := Measure.map I (P.restrict V)
  let K : Omega → A × B := fun w => (Y w,Z w)
  have hK : Measurable K := hY.prodMk hZ
  have hm : IsFiniteMeasure m := Measure.isFiniteMeasure_map (P.restrict U) Y
  have hn : IsFiniteMeasure n := Measure.isFiniteMeasure_map (P.restrict V) I
  have hJ : Measure.map K (P.restrict S) = m.prod n := by
    symm
    apply Measure.prod_eq
    intro C D hC hD
    dsimp only [m,n]
    rw [Measure.map_apply hK (hC.prod hD),Measure.map_apply hY hC,Measure.map_apply hI hD,
      Measure.restrict_apply (hK (hC.prod hD)),Measure.restrict_apply (hY hC),
      Measure.restrict_apply (hI hD)]
    have he : K ⁻¹' (C ×ˢ D) = Y ⁻¹' C ∩ Z ⁻¹' D := by
      ext w
      rfl
    rw [he,inter_comm (Y ⁻¹' C ∩ Z ⁻¹' D) S,inter_comm (Y ⁻¹' C) U,inter_comm (I ⁻¹' D) V]
    exact hrect C D hC hD
  have hG : Measurable (fun z : A × B => f z.1 * g z.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  calc
    (∫ w in S, f (Y w) * g (Z w) ∂P) =
        ∫ z : A × B, f z.1 * g z.2 ∂Measure.map K (P.restrict S) :=
      (integral_map hK.aemeasurable hG.aestronglyMeasurable).symm
    _ = ∫ z : A × B, f z.1 * g z.2 ∂m.prod n := by rw [hJ]
    _ = (∫ a, f a ∂m) * ∫ b, g b ∂n := integral_prod_mul f g
    _ = _ := by
      dsimp only [m,n]
      rw [integral_map hY.aemeasurable hf.aestronglyMeasurable,
        integral_map hI.aemeasurable hg.aestronglyMeasurable]

/-- Killed ladder rectangle laws imply the discounted mesh mixed moment. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (L : NNReal → Omega → NNReal) (F : NNReal → MeasurableSpace Omega)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (p : Real) (alpha beta k0 kb : Complex)
    (hK0 : ∀ s : NNReal,
      (∫ w, let tau := inverseLocalTime L s w
        if tau = ⊤ then (0:Complex) else Complex.exp (-(p:Complex)*↑((tau.untopD 0:NNReal):ℝ)) ∂P) =
        Complex.exp (-↑(s:ℝ)*k0))
    (hKB : ∀ s : NNReal,
      (∫ w, let tau := inverseLocalTime L s w
        if tau = ⊤ then (0:Complex) else Complex.exp (-( (p:Complex)+alpha)*↑((tau.untopD 0:NNReal):ℝ) -
          beta*↑(runningMaximum X (tau.untopD 0) w)) ∂P) =
        Complex.exp (-↑(s:ℝ)*kb)) :
    ∀ h : ℝ, 0 < h → ∀ n : ℕ,
      (∫ w, let tau := inverseLocalTime L (h.toNNReal*(n:NNReal)) w
        let tauNext := inverseLocalTime L (h.toNNReal*((n+1:ℕ):NNReal)) w
        if tauNext = ⊤ then (0:Complex) else
          Complex.exp (-(p:Complex)*↑((tauNext.untopD 0:NNReal):ℝ) - alpha*↑((tau.untopD 0:NNReal):ℝ) -
            beta*↑(runningMaximum X (tau.untopD 0) w)) ∂P) =
        Complex.exp (-(h:Complex)*k0)*Complex.exp (-(h:Complex)*kb)^n := by
  classical
  have hRect := actualInverseClockKilledTimeRectangleLaw P X hX L F hL
  let T (s : NNReal) (w : Omega) := inverseLocalTime L s w
  let H (s : NNReal) (w : Omega) := runningMaximum X ((T s w).untopD 0) w
  have hm : ∀ᵐ w ∂P, Monotone (fun t => L t w) :=
    hL.2.2.2.1.mono (fun _ hw => hw.2.1)
  have hLm (t : NNReal) : Measurable (L t) :=
    (hL.2.2.1 t).mono (hL.1.2 t) le_rfl
  have hTm (s : NNReal) : AEMeasurable (T s) P :=
    Bridges.randomLevelInverseClockAEMeasurableV2 P L (fun _ => s) hLm aemeasurable_const hm
  have hHm (s : NNReal) : AEMeasurable (H s) P := by
    have ht : AEMeasurable (fun w => (T s w).untopD 0) P := by
      apply (((hTm s).measurable_mk.untopD 0).aemeasurable).congr
      filter_upwards [(hTm s).ae_eq_mk] with w hw
      rw [hw]
    exact Bridges.randomMaximumAEMeasurableAllTimesV2 P X hX _ ht
  let U (s : NNReal) := (hTm s).mk (T s)
  let V (s : NNReal) := (hHm s).mk (H s)
  let D (s : NNReal) (w : Omega) := (U s w).untopD (0:NNReal)
  let S (s : NNReal) : Set Omega := {w | U s w ≠ ⊤}
  let Y (s : NNReal) (w : Omega) := (D s w, V s w)
  have hU (s : NNReal) : Measurable (U s) := (hTm s).measurable_mk
  have hV (s : NNReal) : Measurable (V s) := (hHm s).measurable_mk
  have hD (s : NNReal) : Measurable (D s) := (hU s).untopD 0
  have hS (s : NNReal) : MeasurableSet (S s) :=
    (measurableSet_eq_fun (hU s) measurable_const).compl
  have hY (s : NNReal) : Measurable (Y s) := (hD s).prodMk (hV s)
  have hUeq (s : NNReal) : T s =ᵐ[P] U s := (hTm s).ae_eq_mk
  have hVeq (s : NNReal) : H s =ᵐ[P] V s := (hHm s).ae_eq_mk
  have hTmono (w : Omega) : Monotone (fun s => T s w) := by
    intro a b hab
    unfold T inverseLocalTime
    exact sInf_le_sInf (image_mono fun t ht => hab.trans_lt ht)
  intro h hh n
  let s : NNReal := h.toNNReal * (n:NNReal)
  let t : NNReal := h.toNNReal
  have hst : s+t = h.toNNReal * ((n+1:ℕ):NNReal) := by
    push_cast
    dsimp [s,t]
    ring
  let Z (w : Omega) := D (s+t) w - D s w
  have hZ : Measurable Z := (hD (s+t)).sub (hD s)
  have hr (A : Set (NNReal × ℝ)) (B : Set NNReal)
      (hA : MeasurableSet A) (hB : MeasurableSet B) :
      P (S (s+t) ∩ (Y s ⁻¹' A ∩ Z ⁻¹' B)) =
      P (S s ∩ Y s ⁻¹' A) * P (S t ∩ D t ⁻¹' B) := by
    have h1 : P (S (s+t) ∩ (Y s ⁻¹' A ∩ Z ⁻¹' B)) =
        P {w | T (s+t) w ≠ ⊤ ∧
          (((T s w).untopD 0,H s w) ∈ A ∧
          (T (s+t) w).untopD 0 - (T s w).untopD 0 ∈ B)} := by
      apply measure_congr
      filter_upwards [hUeq s,hUeq (s+t),hVeq s] with w hu hv hw
      change (U (s+t) w ≠ ⊤ ∧ ((D s w,V s w) ∈ A ∧ Z w ∈ B)) =
        (T (s+t) w ≠ ⊤ ∧ (((T s w).untopD 0,H s w) ∈ A ∧
          (T (s+t) w).untopD 0 - (T s w).untopD 0 ∈ B))
      simp only [D,Z,hu,hv,hw]
    have h2 : P (S s ∩ Y s ⁻¹' A) =
        P {w | T s w ≠ ⊤ ∧ ((T s w).untopD 0,H s w) ∈ A} := by
      apply measure_congr
      filter_upwards [hUeq s,hVeq s] with w hu hv
      change (U s w ≠ ⊤ ∧ (D s w,V s w) ∈ A) =
        (T s w ≠ ⊤ ∧ ((T s w).untopD 0,H s w) ∈ A)
      simp only [D,hu,hv]
    have h3 : P (S t ∩ D t ⁻¹' B) =
        P {w | T t w ≠ ⊤ ∧ (T t w).untopD 0 ∈ B} := by
      apply measure_congr
      filter_upwards [hUeq t] with w hu
      change (U t w ≠ ⊤ ∧ D t w ∈ B) =
        (T t w ≠ ⊤ ∧ (T t w).untopD 0 ∈ B)
      simp only [D,hu]
    rw [h1,h2,h3]
    exact hRect s t A B hA hB
  let f (a : NNReal × ℝ) := Complex.exp (-((p:Complex)+alpha)*↑(a.1:ℝ)-beta*↑a.2)
  let g (a : NNReal) := Complex.exp (-(p:Complex)*↑(a:ℝ))
  have hf : Measurable f := by fun_prop
  have hg : Measurable g := by fun_prop
  have hfac := complexRect P (Y s) Z (D t)
    (hY s) hZ (hD t) (S (s+t)) (S s) (S t) hr f g hf hg
  have hleft : (∫ w in S (s+t), f (Y s w) * g (Z w) ∂P) =
      ∫ w, if T (s+t) w = ⊤ then 0 else
        Complex.exp (-(p:Complex)*↑(((T (s+t) w).untopD (0:NNReal):NNReal):ℝ)-alpha*↑(((T s w).untopD (0:NNReal):NNReal):ℝ)-beta*↑(H s w)) ∂P := by
    rw [← integral_indicator (hS (s+t))]
    apply integral_congr_ae
    filter_upwards [hUeq s,hUeq (s+t),hVeq s] with w hu hv hw
    by_cases ht : T (s+t) w = ⊤
    · simp [S,← hv,ht]
    · have hs : T s w ≠ ⊤ := by
        intro he
        have hle : T s w ≤ T (s+t) w := hTmono w (show s ≤ s+t by exact le_add_of_nonneg_right (zero_le : 0 ≤ t))
        rw [he] at hle
        exact ht (top_le_iff.mp hle)
      obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp hs
      obtain ⟨b,hb'⟩ := WithTop.ne_top_iff_exists.mp ht
      have hab : a ≤ b := by
        have hle : T s w ≤ T (s+t) w := hTmono w (show s ≤ s+t by exact le_add_of_nonneg_right (zero_le : 0 ≤ t))
        rw [← ha,← hb'] at hle
        exact WithTop.coe_le_coe.mp hle
      have hwS : w ∈ S (s+t) := by simpa [S,← hv] using ht
      rw [indicator_of_mem hwS,if_neg ht]
      dsimp [f,g,Y,Z,D]
      rw [← hu,← hv,← hw,← ha,← hb']
      simp only [WithTop.untopD_coe,NNReal.coe_sub hab]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
  have hfirst : (∫ w in S s, f (Y s w) ∂P) = Complex.exp (-↑(s:ℝ)*kb) := by
    rw [← integral_indicator (hS s)]
    refine Eq.trans (integral_congr_ae ?_) (hKB s)
    filter_upwards [hUeq s,hVeq s] with w hu hv
    by_cases ht : T s w = ⊤
    · simp [S,← hu,ht,T]
    · have hs : w ∈ S s := by simpa [S,← hu] using ht
      rw [indicator_of_mem hs]
      simp [f,Y,D,← hu,← hv,H,T,ht]
  have hsecond : (∫ w in S t, g (D t w) ∂P) = Complex.exp (-↑(t:ℝ)*k0) := by
    rw [← integral_indicator (hS t)]
    refine Eq.trans (integral_congr_ae ?_) (hK0 t)
    filter_upwards [hUeq t] with w hu
    by_cases ht : T t w = ⊤
    · simp [S,← hu,ht,T]
    · have hs : w ∈ S t := by simpa [S,← hu] using ht
      rw [indicator_of_mem hs]
      simp [g,D,← hu,T,ht]
  rw [hleft,hfirst,hsecond] at hfac
  rw [hst] at hfac
  have ht : (t:ℝ) = h := Real.coe_toNNReal _ hh.le
  have hs : (s:ℝ) = h*(n:ℝ) := by simp [s,Real.coe_toNNReal _ hh.le]
  rw [hs,ht] at hfac
  rw [show -(↑(h*(n:ℝ)):Complex)*kb = (n:Complex)*(-(h:Complex)*kb) by push_cast; ring,Complex.exp_nat_mul] at hfac
  exact hfac.trans (mul_comm _ _)
