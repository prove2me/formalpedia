-- Prove2me | solution 1 for HarrisonReimanRBM.Orthant.drifted_bm_shift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:35:06.854759+00:00
-- url     : https://prove2.me/submissions/9fc1a04e-aee4-4230-ba5d-e5dca5b7c684

import Mathlib
import Definitions.hex_17.hex_fa.Def_Reiman84_QueueLength_Paths
import Definitions.hex_4d.hex_23.Def_HarrisonReimanRBM_Orthant_Basic
import Definitions.hex_57.hex_0a.Def_HarrisonReimanRBM_Orthant_Process

open MeasureTheory ProbabilityTheory Reiman84.QueueLength

theorem solution {K : ℕ} (b : Fin K → ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ξ : Ω → ℝ → Fin K → ℝ)
    (hξ : IsDriftedBM b A P ξ) (s : ℝ) (hs : 0 ≤ s) :
    IsDriftedBM b A P (fun ω u => ξ ω (s + u) - ξ ω s) := by
  obtain ⟨hP, hm, h0, hc, hind, hchar⟩ := hξ
  refine ⟨hP, fun t => (hm _).sub (hm s), fun ω => by simp, fun ω => ?_, ?_, ?_⟩
  · have h1 : ContinuousOn (fun u : ℝ => ξ ω (s + u)) (Set.Ici 0) :=
      (hc ω).comp (continuousOn_const.add continuousOn_id) (fun u hu => by
        simp only [Set.mem_Ici] at hu ⊢; linarith)
    exact h1.sub continuousOn_const
  · intro m τ hτ0 hτ
    have := hind m (fun i => s + τ i) (by show 0 ≤ s + τ 0; linarith)
      (fun i j h => by show s + τ i ≤ s + τ j; linarith [hτ h])
    have e : (fun (i : Fin m) (ω : Ω) =>
        (ξ ω (s + τ i.succ) - ξ ω s) - (ξ ω (s + τ i.castSucc) - ξ ω s)) =
        fun (i : Fin m) (ω : Ω) => ξ ω (s + τ i.succ) - ξ ω (s + τ i.castSucc) := by
      funext i ω; abel
    show iIndepFun (fun (i : Fin m) (ω : Ω) =>
        (ξ ω (s + τ i.succ) - ξ ω s) - (ξ ω (s + τ i.castSucc) - ξ ω s)) P
    rw [e]; exact this
  · intro u v hu huv θ
    have := hchar (s + u) (s + v) (by linarith) (by linarith) θ
    rw [show (s + v) - (s + u) = v - u by ring] at this
    simp only [sub_sub_sub_cancel_right]
    exact this
