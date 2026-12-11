-- Prove2me | solution 1 for Mata2024.Bridges.rawFirstMarkUpperValue
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:49:19.442318+00:00
-- url     : https://prove2.me/submissions/4f9eacd8-ebfc-4b69-ae85-0a2800aea0ab

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_01.hex_27.Thm_Mata2024_Bridges_rawUpperStoppedHorizonKernel
import Theorems.hex_f5.hex_95.Thm_Noba2021_Bridges_rawFirstPositiveJumpClockStopping
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024 Classical
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false


private theorem agreeIte {B : Type} {p q : Prop} {d : Decidable p} {e : Decidable q}
    (h : p ↔ q) (x y : B) : @ite B p d x y = @ite B q e x y := by
  by_cases hp : p
  · rw [if_pos hp,if_pos (h.mp hp)]
  · rw [if_neg hp,if_neg (h.not.mp hp)]

theorem solution (b x q e : ℝ) (hb : 0 ≤ b) (hq : 0 < q)
    (f H : ℝ→ℝ) (hf : Measurable f) (hH : Measurable H) :
    ∃ (C : (ℝ≥0→ℝ)→WithTop ℝ≥0) (A : (ℝ≥0→ℝ)→ℝ),
      Measurable C ∧ Measurable A ∧
      (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ) [F.IsRightContinuous]
        (X : ℝ≥0→Ω→ℝ), Adapted F X → IsStoppingTime F (fun ω => C (fun t => X t ω))) ∧
      (∀ p : ℝ≥0→ℝ, IsCadlag (fun t => e*p t) → p 0=0 →
        let Y (x : ℝ) := if x<0 then 0 else e*p x.toNNReal
        (C p:ℝ≥0∞)=sInf ((fun s : ℝ => (s.toNNReal:ℝ≥0∞)) ''
          {s : ℝ | 0 < s ∧ Function.leftLim Y s < Y s})) ∧
      ∀ p : ℝ≥0→ℝ, IsCadlag p → p 0=0 →
        let Y (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup p t)-p t)
        let T : ℝ≥0∞ := strictBelow Y 0 ()
        let s : WithTop ℝ≥0 := C p
        A p=(∫ t in Ici (0:ℝ), if (t.toNNReal:ℝ≥0∞) < min T (s:ℝ≥0∞)
              then Real.exp (-q*t)*f (Y t.toNNReal ()) else 0)+
            (if (s:ℝ≥0∞) ≤ T then disc q s else 0)*H (Y (s.untopD 0) ()) := by
  obtain ⟨B,hmB,hBs,hBC⟩ := Noba2021.Bridges.rawFirstPositiveJumpClockStopping
  obtain ⟨Z,T,G,hmZ,hmT,hmG,h⟩ := Mata2024.Bridges.rawUpperStoppedHorizonKernel b q hb f hf
  let C (p : ℝ≥0→ℝ) := B (fun t => e*p t)
  let A (p : ℝ≥0→ℝ) := G ((x,p),(C p:ℝ≥0∞))+
    (if (C p:ℝ≥0∞) ≤ T (x,p) then disc q (C p) else 0)*H (Z ((x,p),(C p).untopD 0))
  have hmC : Measurable C := hmB.comp (measurable_pi_lambda _ fun t => by
    have H : Measurable (fun p : ℝ≥0→ℝ => p t) := measurable_pi_apply t
    exact H.const_mul e)
  have hc : Measurable (fun p => (C p:ℝ≥0∞)) := hmC
  have hm : Measurable (fun p : ℝ≥0→ℝ => (x,p)) := measurable_const.prodMk measurable_id
  have hU : Measurable (fun p => (C p).untopD 0) := (WithTop.measurable_untopD _).comp hmC
  have hmD := (Noba2021.Bridges.discountContinuous q hq).measurable
  have hA : Measurable A := (hmG.comp (hm.prodMk hc)).add ((Measurable.ite
    (measurableSet_le hc (hmT.comp hm)) (hmD.comp hmC) measurable_const).mul
      (hH.comp (hmZ.comp (hm.prodMk hU))))
  refine ⟨C,A,hmC,hA,?_,?_,?_⟩
  · intro Ω mΩ F hF X hXa
    exact hBs F (fun t ω => e*X t ω) (fun t => measurable_const.mul (hXa t))
  · intro p hp h0
    dsimp only [C]
    have he : (fun t => e*p t) 0=0 := by simp [h0]
    exact hBC (fun t => e*p t) hp he
  · intro p hp h0
    obtain ⟨he,hT,hG⟩ := h x p hp h0
    dsimp only [A]
    rw [hG,hT,he]
    congr 1
    all_goals first
    | rfl
    | exact agreeIte Iff.rfl _ _
    | (apply setIntegral_congr_fun measurableSet_Ici; intro t ht; exact agreeIte Iff.rfl _ _)
    | (congr 1; exact agreeIte Iff.rfl _ _)
