-- Prove2me | solution 1 for two_components_other_chart
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:35:08.885146+00:00
-- url     : https://prove2.me/submissions/d17c1eaa-ae30-4594-92d3-22ec15dcd9b8

import Mathlib
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
import Definitions.hex_7b.hex_f0.Def_OneMfld_TransitionMono
import Definitions.hex_aa.hex_7f.Def_OneMfld_GlueCore
import Definitions.hex_b8.hex_c8.Def_OneMfld_TwoComponents
import Theorems.hex_e2.hex_c8.Thm_overlap_component_outer_Ioo


set_option autoImplicit true
open Set Filter Topology
variable {M : Type*} [TopologicalSpace M]
theorem _root_.solution [T2Space M] (a b : OpenPartialHomeomorph M NNReal)
    (hbt : b.target = Ioo 0 1)
    (haconn : IsConnected a.source)
    (hab : (a.source \ b.source).Nonempty)
    {W₀ W₁ : Set M}
    (hW₀ : ∀ z ∈ W₀, connectedComponentIn (a.source ∩ b.source) z = W₀)
    (hW₁ : ∀ z ∈ W₁, connectedComponentIn (a.source ∩ b.source) z = W₁)
    (hne₀ : W₀.Nonempty) (hne₁ : W₁.Nonempty) (hd : Disjoint W₀ W₁) :
    ∃ s q : NNReal, 0 < s ∧ s ≤ q ∧ q < 1 ∧
      ((b '' W₀ = Ioo q 1 ∧ b '' W₁ = Ioo 0 s) ∨
       (b '' W₀ = Ioo 0 s ∧ b '' W₁ = Ioo q 1)) := by
  set S := a.source ∩ b.source with hSdef
  -- The components are inside the overlap.
  have hW₀S : W₀ ⊆ S := by
    intro z hz
    by_contra hzS
    have h1 : W₀ = (∅ : Set M) :=
      (hW₀ z hz).symm.trans (connectedComponentIn_eq_empty hzS)
    rw [h1] at hz
    simp at hz
  have hW₁S : W₁ ⊆ S := by
    intro z hz
    by_contra hzS
    have h1 : W₁ = (∅ : Set M) :=
      (hW₁ z hz).symm.trans (connectedComponentIn_eq_empty hzS)
    rw [h1] at hz
    simp at hz
  have hcomm : b.source ∩ a.source = S := by rw [hSdef]; exact inter_comm _ _
  -- The outer-overlap lemma seen from chart `b`.
  have outer : ∀ z ∈ S,
      (∃ q, 0 ≤ q ∧ q < 1 ∧ b '' connectedComponentIn S z = Ioo q 1) ∨
      (∃ s, 0 < s ∧ s ≤ 1 ∧ b '' connectedComponentIn S z = Ioo 0 s) := by
    intro z hz
    have hz' : z ∈ b.source ∩ a.source := ⟨hz.2, hz.1⟩
    have h := overlap_component_outer_Ioo b a hbt haconn hab hz'
    rwa [hcomm] at h
  obtain ⟨z₀, hz₀⟩ := hne₀
  obtain ⟨z₁, hz₁⟩ := hne₁
  have h₀ := outer z₀ (hW₀S hz₀)
  rw [hW₀ z₀ hz₀] at h₀
  have h₁ := outer z₁ (hW₁S hz₁)
  rw [hW₁ z₁ hz₁] at h₁
  -- A common point of the two `b`-images contradicts disjointness.
  have hcommon : ∀ t : NNReal, t ∈ b '' W₀ → t ∈ b '' W₁ → False := by
    intro t ht₀ ht₁
    obtain ⟨w1, hw1, hw1t⟩ := ht₀
    obtain ⟨w2, hw2, hw2t⟩ := ht₁
    have h12 : w1 = w2 :=
      b.injOn ((hW₀S.trans inter_subset_right) hw1)
        ((hW₁S.trans inter_subset_right) hw2) (hw1t.trans hw2t.symm)
    have hw2' : w1 ∈ W₁ := by rw [h12]; exact hw2
    exact Set.disjoint_left.mp hd hw1 hw2'
  rcases h₀ with ⟨q₀, _hq₀0, hq₀1, hbW₀⟩ | ⟨s₀, hs₀0, _hs₀1, hbW₀⟩ <;>
    rcases h₁ with ⟨q₁, _hq₁0, hq₁1, hbW₁⟩ | ⟨s₁, hs₁0, _hs₁1, hbW₁⟩
  · -- both upper: impossible
    exfalso
    obtain ⟨t, ht1, ht2⟩ := exists_between (max_lt hq₀1 hq₁1)
    exact hcommon t (hbW₀ ▸ mem_Ioo.mpr ⟨(le_max_left _ _).trans_lt ht1, ht2⟩)
      (hbW₁ ▸ mem_Ioo.mpr ⟨(le_max_right _ _).trans_lt ht1, ht2⟩)
  · -- `W₀` upper, `W₁` lower
    refine ⟨s₁, q₀, hs₁0, ?_, hq₀1, Or.inl ⟨hbW₀, hbW₁⟩⟩
    by_contra h
    rw [not_le] at h
    obtain ⟨t, ht1, ht2⟩ := exists_between (lt_min h hq₀1)
    exact hcommon t
      (hbW₀ ▸ mem_Ioo.mpr ⟨ht1, ht2.trans_le (min_le_right _ _)⟩)
      (hbW₁ ▸ mem_Ioo.mpr ⟨(zero_le : (0 : NNReal) ≤ q₀).trans_lt ht1,
        ht2.trans_le (min_le_left _ _)⟩)
  · -- `W₀` lower, `W₁` upper
    refine ⟨s₀, q₁, hs₀0, ?_, hq₁1, Or.inr ⟨hbW₀, hbW₁⟩⟩
    by_contra h
    rw [not_le] at h
    obtain ⟨t, ht1, ht2⟩ := exists_between (lt_min h hq₁1)
    exact hcommon t
      (hbW₀ ▸ mem_Ioo.mpr ⟨(zero_le : (0 : NNReal) ≤ q₁).trans_lt ht1,
        ht2.trans_le (min_le_left _ _)⟩)
      (hbW₁ ▸ mem_Ioo.mpr ⟨ht1, ht2.trans_le (min_le_right _ _)⟩)
  · -- both lower: impossible
    exfalso
    obtain ⟨t, ht1, ht2⟩ := exists_between (lt_min hs₀0 hs₁0)
    exact hcommon t (hbW₀ ▸ mem_Ioo.mpr ⟨ht1, ht2.trans_le (min_le_left _ _)⟩)
      (hbW₁ ▸ mem_Ioo.mpr ⟨ht1, ht2.trans_le (min_le_right _ _)⟩)
