-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalBarrierMinimalSlope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:37:03.268017+00:00
-- url     : https://prove2.me/submissions/65f081bf-eac1-42c7-9e3d-4492f36444fc

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_54.hex_14.Thm_AvramDividend_Classical_cstar_attained_of_pos_cstar_and_deriv_continuous
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open MeasureTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (W : ℝ → ℝ)
    (hcfin : cstar W < ⊤) (hD : ContinuousOn (deriv W) (Ioi 0))
    (hD2 : ∀ t > 0, HasDerivAt (deriv W) (iteratedDeriv 2 W t) t)
    (hCurv : ∀ t > classicalBarrier W, 0 < iteratedDeriv 2 W t)
    (hDpos : ∀ t > 0, 0 < deriv W t)
    (hZeroPos : 0 < derivZeroPlus W) :
    (∃ d : ℝ, 0 < d ∧ scaleDeriv W (classicalBarrier W) = (d : EReal) ∧
      ∀ t > classicalBarrier W, d ≤ deriv W t) ∧
      MonotoneOn (deriv W) (Ioi (classicalBarrier W)) := by
  let c := classicalBarrier W
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hStrict : StrictMonoOn (deriv W) (Ioi c) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi c)
      (hD.mono (show Ioi c ⊆ Ioi 0 from fun _ ht => hc.trans_lt ht))
    intro t ht
    rw [interior_Ioi] at ht
    rw [(hD2 t (hc.trans_lt ht)).deriv]
    exact hCurv t ht
  refine ⟨?_,hStrict.monotoneOn⟩
  rcases hc.eq_or_lt with hz|hp
  · have hc0 : c = 0 := hz.symm
    have hEmpty : ¬ (cstarSet W).Nonempty := by
      rintro ⟨a,ha,hm⟩
      have hb : 0 < a/2 := half_pos ha
      have hab : a/2 < a := half_lt_self ha
      have hma : deriv W (a/2) < deriv W a :=
        hStrict (show c < a/2 by rwa [hc0]) (show c < a by rwa [hc0]) hab
      exact hma.not_ge (hm _ hb)
    have hMin : ∀ t : ℝ, 0 < t → derivZeroPlus W ≤ (↑(deriv W t) : EReal) := by
      by_contra hn
      have hTop : cstar W = ⊤ := by rw [cstar,if_neg hEmpty,if_neg hn]
      exact hcfin.ne hTop
    have ht : derivZeroPlus W ≠ ⊤ :=
      ((hMin 1 zero_lt_one).trans_lt (EReal.coe_lt_top _)).ne
    have hb : derivZeroPlus W ≠ ⊥ := by
      intro h
      rw [h] at hZeroPos
      simp at hZeroPos
    have he := EReal.coe_toReal ht hb
    refine ⟨(derivZeroPlus W).toReal,EReal.toReal_pos hZeroPos ht,?_,?_⟩
    · change scaleDeriv W c = _
      rw [hc0,scaleDeriv,if_pos rfl,he]
    · intro t htc
      change c < t at htc
      have h0 : 0 < t := by simpa [hc0] using htc
      exact EReal.coe_le_coe_iff.mp (by rw [he]; exact hMin t h0)
  · have hNonempty : (cstarSet W).Nonempty := by
      by_contra hn
      have h0 : (cstar W).toReal = 0 := by
        rw [cstar,if_neg hn]
        split <;> simp
      exact hp.ne' h0
    obtain ⟨a,ha⟩ := hNonempty
    have hm := cstar_attained_of_pos_cstar_and_deriv_continuous W a ha hp hD
    refine ⟨deriv W c,hDpos c hp,?_,fun t ht => hm.2 t (hc.trans_lt ht)⟩
    change scaleDeriv W c = _
    rw [scaleDeriv,if_neg hp.ne']
