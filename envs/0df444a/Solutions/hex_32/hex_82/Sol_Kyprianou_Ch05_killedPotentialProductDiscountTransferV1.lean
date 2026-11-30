-- Prove2me | solution 1 for Kyprianou.Ch05.killedPotentialProductDiscountTransferV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:40:13.576955+00:00
-- url     : https://prove2.me/submissions/2959cfb3-0e12-451d-a09d-632e42ea075c

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (Y : NNReal → Omega → ℝ)
    (death : Omega → WithTop NNReal) (hKilled : IsKilledSubordinator P Y death 0)
    (Q : Measure (WithTop NNReal)) [IsProbabilityMeasure Q]
    (alpha : ℝ) (ha : 0 ≤ alpha)
    (hQ : ∀ t : NNReal, Q (Ioi (t : WithTop NNReal)) =
      ENNReal.ofReal (Real.exp (-alpha*(t : ℝ))))
    (U : ℝ → Measure ℝ) (hU : IsKilledPotentialFamily P Y death U)
    (V : ℝ → Measure ℝ)
    (hV : IsKilledPotentialFamily (P.prod Q)
      (fun t (p : Omega × WithTop NNReal) => Y t p.1) Prod.snd V) :
    V 0 = U alpha  := by
  apply Measure.ext
  intro B hB
  rw [(hV 0 le_rfl).2 B hB,(hU alpha ha).2 B hB]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with t ht
  have hd := hKilled.2.2.2.1 rfl
  have he : {w | (t.toNNReal : WithTop NNReal) < death w ∧ Y t.toNNReal w ∈ B} =
      {w | Y t.toNNReal w ∈ B} := by
    ext w
    change ((t.toNNReal : WithTop NNReal) < death w ∧ Y t.toNNReal w ∈ B) ↔ _
    rw [hd w]
    exact and_iff_right (WithTop.coe_lt_top _)
  have hprod : {p : Omega × WithTop NNReal | (t.toNNReal : WithTop NNReal) < p.2 ∧
      Y t.toNNReal p.1 ∈ B} =
      {w | Y t.toNNReal w ∈ B} ×ˢ Ioi (t.toNNReal : WithTop NNReal) := by
    ext p
    change (_ ∧ _) ↔ (_ ∧ _)
    exact and_comm
  rw [he,hprod,Measure.prod_prod,hQ t.toNNReal,Real.coe_toNNReal _ ht]
  simp [mul_comm]
