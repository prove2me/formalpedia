-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.reflected_future_kernel_mean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:40:29.311886+00:00
-- url     : https://prove2.me/submissions/314cec85-d9a6-4cc4-9619-5180c74b13e0

import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_56.hex_0f.Thm_Kyprianou_Ch10_Bridges_reflected_upward_level_passage_laplace
import Theorems.hex_2b.hex_88.Thm_Kyprianou_Ch10_Bridges_rational_path_passage_measurable
import Theorems.hex_65.hex_8b.Thm_Kyprianou_Ch10_Bridges_deterministic_future_path_product_law
import Theorems.hex_ec.hex_6e.Thm_Kyprianou_Ch10_Bridges_lintegral_under_product_joint_law
import Theorems.hex_8a.hex_e6.Thm_Kyprianou_Ch10_Bridges_clock_kernel_add
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.Bridges

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (L : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (T : Mechanism.Parameters) (hk : T.killing = 0) (hg : MechanismGrows T)
    (hψ : ∀ θ : Time, L.ψ (θ : ℝ) = Mechanism.psi T θ)
    (q t : Time) (hq : 0 < q) (Z : Ω → Time) (C : Set Ω)
    (hZ : Measurable[F t] Z) (hC : MeasurableSet[F t] C) :
    let V := fun w u => L.X (t+u) w - L.X t w
    let R := fun (z : Time) (v : Time → ℝ) =>
      sInf ((fun a : ℚ => (Real.toNNReal (a : ℝ) : Mass)) ''
        {a : ℚ | (z : ℝ) < v (Real.toNNReal (a : ℝ))})
    (∫⁻ w in C, 1 - expNegMass q (R (Z w) (V w)) ∂P) =
      ∫⁻ w in C, 1 - expNegMass (Progeny.rightInverse (Mechanism.psi T) q).toNNReal (Z w : Mass) ∂P := by
  let V := fun w u => L.X (t+u) w - L.X t w
  let W := fun w u => L.X u w
  let R := fun (z : Time) (v : Time → ℝ) =>
      sInf ((fun a : ℚ => (Real.toNNReal (a : ℝ) : Mass)) ''
        {a : ℚ | (z : ℝ) < v (Real.toNNReal (a : ℝ))})
  let φ := (Progeny.rightInverse (Mechanism.psi T) q).toNNReal
  have hCm := F.le t C hC
  let J := C.indicator (fun _ : Ω => (1 : Mass))
  let H := fun w => (Z w,J w)
  have hH : Measurable[F t] H :=
    hZ.prodMk (measurable_const.indicator hC)
  have hHm : Measurable H := hH.mono (F.le t) le_rfl
  have hX (u : Time) : Measurable (L.X u) := (L.adapted u).mono (F.le u) le_rfl
  have hV : Measurable V := measurable_pi_lambda _ (fun u => (hX _).sub (hX _))
  have hW : Measurable W := measurable_pi_lambda _ hX
  obtain ⟨hRm,hRe⟩ := rational_path_passage_measurable
  have hRm' : Measurable (fun p : Time × (Time → ℝ) => R p.1 p.2) :=
    hRm.comp ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd)
  have hK : Measurable (expNegMass q) := by
    unfold expNegMass
    exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)
  let G := fun p : (Time × Mass) × (Time → ℝ) => p.1.2 * (1 - expNegMass q (R p.1.1 p.2))
  have hG : Measurable G :=
    (measurable_snd.comp measurable_fst).mul
      (measurable_const.sub (hK.comp (hRm'.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
  have hBridge (z : Time) :
      (∫⁻ w, 1 - expNegMass q (R z (W w)) ∂P) = 1 - expNegMass φ (z : Mass) := by
    have hM : Measurable (fun w => expNegMass q (R z (W w))) :=
      hK.comp (hRm'.comp (measurable_const.prodMk hW))
    have hB (w : Ω) : expNegMass q (R z (W w)) ≤ 1 := (clock_kernel_add q).2.2 _
    have hfin : (∫⁻ w, expNegMass q (R z (W w)) ∂P) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (by simpa using
        (lintegral_mono (μ := P) (g := fun _ => (1 : Mass)) hB))
    rw [lintegral_sub hM hfin (Eventually.of_forall hB)]
    have hEq (w : Ω) : R z (W w) =
        (show Mass from Kyprianou.Ch03.firstHittingTime L.X (Ioi (z : ℝ)) w) := by
      exact hRe (z : ℝ) (fun u => L.X u w)
        (by rw [L.X_zero]; exact z.coe_nonneg) (L.rightCont w)
    simp only [hEq,lintegral_const,measure_univ,mul_one]
    rw [reflected_upward_level_passage_laplace P F L T hk hg hψ q z hq]
  change (∫⁻ w in C, 1 - expNegMass q (R (Z w) (V w)) ∂P) =
      ∫⁻ w in C, 1 - expNegMass φ (Z w : Mass) ∂P
  rw [← lintegral_indicator hCm,← lintegral_indicator hCm]
  have hJ (w : Ω) (a : Mass) : J w * a = C.indicator (fun _ => a) w := by
    by_cases hw : w ∈ C <;> simp [J,hw]
  have hGV (w : Ω) : G (H w,V w) =
      C.indicator (fun v => 1 - expNegMass q (R (Z v) (V v))) w := by
    by_cases hw : w ∈ C <;> simp [G,H,J,hw]
  simp_rw [← hGV]
  rw [lintegral_under_product_joint_law P H V W hHm hV hW
    (deterministic_future_path_product_law P F L t H hH) G hG]
  apply lintegral_congr
  intro w
  have hη : Measurable (fun y => 1 - expNegMass q (R (Z w) (W y))) :=
    measurable_const.sub (hK.comp (hRm'.comp (measurable_const.prodMk hW)))
  change (∫⁻ y, J w * (1 - expNegMass q (R (Z w) (W y))) ∂P) =
    C.indicator (fun v => 1 - expNegMass φ (Z v : Mass)) w
  rw [lintegral_const_mul _ hη,hBridge]
  by_cases hw : w ∈ C <;> simp [J,hw]
