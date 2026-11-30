-- Prove2me | solution 1 for Kyprianou.Ch06.continuousStieltjesSupportCongruence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:28:07.225466+00:00
-- url     : https://prove2.me/submissions/dde718e4-47e5-464c-a3a6-f412491452be

import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Continuous increasing functions with the same constant intervals have the same Stieltjes support. -/
theorem solution (f g : StieltjesFunction NNReal)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a b : NNReal, a ≤ b → (f a = f b ↔ g a = g b)) :
    f.measure.support = g.measure.support := by
  have hz (j : StieltjesFunction NNReal) (hj : Continuous j) (a b : NNReal) (hab : a ≤ b) :
      j.measure (Icc a b) = 0 ↔ j a = j b := by
    rw [j.measure_Icc, ContinuousWithinAt.leftLim_eq hj.continuousAt.continuousWithinAt,
      ENNReal.ofReal_eq_zero]
    have hle := j.mono hab
    exact ⟨fun hh => le_antisymm hle (sub_nonpos.mp hh),
      fun hh => by rw [hh,sub_self]⟩
  have hforward (j k : StieltjesFunction NNReal) (hj : Continuous j) (hk : Continuous k)
      (he : ∀ a b : NNReal, a ≤ b → j a = j b → k a = k b)
      (x : NNReal) (hx : x ∉ j.measure.support) : x ∉ k.measure.support := by
    obtain ⟨U,hU,hU0⟩ := Measure.notMem_support_iff_exists.mp hx
    obtain ⟨a,b,hx,hI,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hU
    have hab : a ≤ b := hx.1.trans hx.2
    have h0 : j.measure (Icc a b) = 0 := le_antisymm
      ((measure_mono hsub).trans_eq hU0) bot_le
    have h1 := (hz j hj a b hab).mp h0
    exact Measure.notMem_support_iff_exists.mpr ⟨Icc a b,hI,
      (hz k hk a b hab).mpr (he a b hab h1)⟩
  ext x
  constructor
  · intro hx
    by_contra hn
    exact (hforward g f hg hf (fun a b hab => (h a b hab).mpr) x hn) hx
  · intro hx
    by_contra hn
    exact (hforward f g hf hg (fun a b hab => (h a b hab).mp) x hn) hx
