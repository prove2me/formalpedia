-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.markedContactRestartEvaluation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:14:17.102237+00:00
-- url     : https://prove2.me/submissions/a8294f00-c09f-45e5-955f-af3ee06f79c9

import Theorems.hex_d8.hex_81.Thm_Kyprianou_Ch06_WorkerC_measurableMarkedContactEvaluation
import Theorems.hex_64.hex_0e.Thm_Kyprianou_Ch06_WorkerC_indexedContactRestart
import Theorems.hex_ac.hex_d3.Thm_Kyprianou_Ch06_WorkerC_anchoredMarkedClockRestart
open MeasureTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- A single measurable functional extracts the next indexed contact and
height increment from every restarted anchored marked-clock path. -/
theorem solution (k : Nat) (hk : 0 < k) :
    ∃ G : (NNReal → Real × Real × NNReal) → WithTop NNReal × Real,
      Measurable G ∧
      ∀ (x : NNReal → Real) (L : NNReal → NNReal) (C : Set NNReal)
        (M : Nat → NNReal),
        (∀ t : NNReal, (C ∩ Ioc 0 t).Finite) →
        (∀ i, 0 < M i) →
        (∀ t, L t = ∑ i ∈ Finset.range ((C ∩ Ioc 0 t).ncard+1), M i) →
        (∀ t, ContinuousWithinAt x (Ici t) t) →
        ∀ (n : Nat) (u : NNReal),
          sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
            {t | n ≤ (C ∩ Ioc 0 t).ncard}) = (u : WithTop NNReal) →
          (C ∩ Ioc 0 u).ncard = n →
          ∀ z : NNReal → Real × Real × NNReal,
            (∀ r, (z r).1 = x (u+r) - x u) →
            (∀ r, (z r).2.2 = L (u+r) - L u) →
            let T := sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
              {t | n+k ≤ (C ∩ Ioc 0 t).ncard})
            T = (u : WithTop NNReal) + (G z).1 ∧
            (∀ v : NNReal, T = (v : WithTop NNReal) →
              (G z).2 = x v - x u) := by
  classical
  let Path := NNReal → Real × Real × NNReal
  let A (t : NNReal) (z : Path) := (z t).1
  let B (t : NNReal) (z : Path) := 1 + (z t).2.2
  obtain ⟨G,hG,hval⟩ := Kyprianou.Ch06.WorkerC.measurableMarkedContactEvaluation A B
    (fun t => (measurable_pi_apply t).fst)
    (fun t => measurable_const.add (measurable_pi_apply t).snd.snd) k
  refine ⟨G,hG,?_⟩
  intro x L C M hfin hpos hL hx n u hu hn z hA hB
  dsimp only
  let D := {r : NNReal | 0 < r ∧ u+r ∈ C}
  let V : Nat → NNReal := fun j => if j = 0 then 1 else M (n+j)
  obtain ⟨hD,hT⟩ := Kyprianou.Ch06.WorkerC.indexedContactRestart C hfin n u hu hn k hk
  obtain ⟨hV,hclock⟩ :=
    Kyprianou.Ch06.WorkerC.anchoredMarkedClockRestart C hfin M hpos L hL u 1 zero_lt_one
  rw [hn] at hV hclock
  have hB' (r : NNReal) :
      B r z = ∑ j ∈ Finset.range ((D ∩ Ioc 0 r).ncard+1), V j := by
    change 1 + (z r).2.2 = _
    rw [hB]
    exact hclock r
  have hr (r : NNReal) : ContinuousWithinAt (fun q => A q z) (Ici r) r := by
    rw [show (fun q => A q z) = (fun q => x (u+q) - x u) from funext hA]
    apply ContinuousWithinAt.sub _ continuousWithinAt_const
    apply (hx (u+r)).comp (continuous_const.add continuous_id).continuousWithinAt
    exact fun q hq => add_le_add_right hq u
  obtain ⟨h1,h2⟩ := hval z D V hD hV hB' hr
  refine ⟨hT.trans (congrArg (fun a : WithTop NNReal => (u : WithTop NNReal)+a) h1.symm),?_⟩
  intro v hv
  have hEq : (v : WithTop NNReal) = (u : WithTop NNReal) + (G z).1 :=
    hv.symm.trans (hT.trans (congrArg (fun a : WithTop NNReal => (u : WithTop NNReal)+a) h1.symm))
  have hne : (G z).1 ≠ ⊤ := by
    intro h
    rw [h,WithTop.add_top] at hEq
    exact WithTop.coe_ne_top hEq
  obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hne
  have hvr : v = u+r := by
    rw [← hr,← WithTop.coe_add] at hEq
    exact WithTop.coe_injective hEq
  rw [h2 r (h1.symm.trans hr.symm)]
  change (z r).1 = x v - x u
  rw [hA,hvr]
