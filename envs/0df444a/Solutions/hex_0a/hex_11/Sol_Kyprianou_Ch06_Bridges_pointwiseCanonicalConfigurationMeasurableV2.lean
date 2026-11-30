-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.pointwiseCanonicalConfigurationMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:52:50.156624+00:00
-- url     : https://prove2.me/submissions/98825af0-046e-4606-9af5-44cb7da46fa8

import Mathlib
import Theorems.hex_cf.hex_94.Thm_Kyprianou_Ch06_Bridges_pointwiseCanonicalMarkMeasurableV2
import Theorems.hex_61.hex_2a.Thm_Kyprianou_Ch06_Bridges_preterminalExcursionDenseEnumerationV2
import Theorems.hex_b4.hex_c7.Thm_Kyprianou_Ch06_Bridges_optionalMarkedDiracMeasurableV2
import Theorems.hex_0c.hex_05.Thm_Kyprianou_Ch06_Bridges_countableMeasureSumMeasurableV2
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The complete excursion observation is measurable on the trace space of valid paths. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : ∀ t, Measurable (X t)) (hL : ∀ t, Measurable (L t))
    (hm : ∀ w, Monotone (fun t => L t w))
    (h0 : ∀ w, X 0 w = 0)
    (hrc : ∀ w t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hB : ∀ w t, BddAbove ((fun r => X r w) '' Icc 0 t))
    (hv : ∀ w s z, indexedExcursionDataV2 X L s w = some z →
      ValidExcursionMarkV2 z) :
    Measurable (totalLocalTimeV2 L) ∧ Measurable (terminalExcursionV2 X L) ∧
      Measurable (preterminalExcursionConfigurationV2 X L) := by
  classical
  have he : totalLocalTimeV2 L = fun w => ⨆ n : Nat, (L n w : WithTop NNReal) := by
    funext w
    unfold totalLocalTimeV2
    apply le_antisymm
    · apply iSup_le
      intro t
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact (WithTop.coe_le_coe.mpr (hm w hn)).trans
        (le_iSup (fun n : Nat => (L n w : WithTop NNReal)) n)
    · exact iSup_le fun n => le_iSup (fun t : NNReal => (L t w : WithTop NNReal)) n
  have hk : Measurable (totalLocalTimeV2 L) := by
    rw [he]
    exact Measurable.iSup fun n => WithTop.measurable_coe.comp (hL n)
  have hs : Measurable (fun w => (totalLocalTimeV2 L w).untopD 0) :=
    (WithTop.measurable_untopD 0).comp hk
  have hmark := Bridges.pointwiseCanonicalMarkMeasurableV2 X L _ hX hL hs
    hm h0 hrc hB hv
  have ht : Measurable (terminalExcursionV2 X L) :=
    Measurable.ite (measurableSet_eq_fun hk measurable_const) measurable_const hmark
  refine ⟨hk,ht,?_⟩
  let q := TopologicalSpace.denseSeq NNReal
  let s (n : Nat) := L (q n)
  let E (n : Nat) := {w | 0 < s n w ∧
    (s n w : WithTop NNReal) < totalLocalTimeV2 L w ∧
    (∀ j : Nat, j < n → s j w ≠ s n w)}
  have hE (n : Nat) : MeasurableSet (E n) := by
    have hfirst : MeasurableSet {w | ∀ j : Nat, j < n → s j w ≠ s n w} := by
      have he : {w | ∀ j : Nat, j < n → s j w ≠ s n w} =
          ⋂ j : Nat, if j < n then {w | s j w ≠ s n w} else univ := by
        ext w
        simp only [mem_ofPred_eq,mem_iInter]
        constructor
        · intro h j
          by_cases hj : j < n
          · exact (if_pos hj).symm ▸ h j hj
          · rw [if_neg hj]; exact mem_univ _
        · intro h j hj
          have hh := h j
          rwa [if_pos hj] at hh
      rw [he]
      apply MeasurableSet.iInter
      intro j
      split
      · exact (measurableSet_eq_fun (hL (q j)) (hL (q n))).compl
      · exact MeasurableSet.univ
    exact (measurableSet_lt (α := NNReal) measurable_const (hL (q n))).inter
      ((measurableSet_lt (WithTop.measurable_coe.comp (hL (q n)))
        hk).inter hfirst)
  let mark (n : Nat) (w : Omega) := indexedExcursionV2 X L (s n w) w
  have hm' (n : Nat) : Measurable (mark n) :=
    Bridges.pointwiseCanonicalMarkMeasurableV2 X L (s n) hX hL (hL (q n))
      hm h0 hrc hB hv
  let Q (n : Nat) (w : Omega) : Measure (NNReal × ExcursionMarkV2) :=
    if w ∈ E n then
      match mark n w with
      | some m => Measure.dirac (s n w,m)
      | none => 0
    else 0
  have hQ (n : Nat) : Measurable (Q n) :=
    Bridges.optionalMarkedDiracMeasurableV2 (s n) (hL (q n)) (mark n)
      (hm' n) (E n) (hE n)
  have he : (fun w => Measure.sum (fun n => Q n w)) =
      preterminalExcursionConfigurationV2 X L := by
    funext w
    exact (Bridges.preterminalExcursionDenseEnumerationV2 X L w q
      (TopologicalSpace.denseRange_denseSeq NNReal) (hm w)).symm
  rw [← he]
  exact Bridges.countableMeasureSumMeasurableV2 Q hQ
