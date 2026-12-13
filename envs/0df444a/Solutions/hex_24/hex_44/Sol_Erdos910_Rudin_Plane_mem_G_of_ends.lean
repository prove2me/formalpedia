-- Prove2me | solution 1 for Erdos910.Rudin.Plane.mem_G_of_ends
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:30:42.236999+00:00
-- url     : https://prove2.me/submissions/e3d9aecd-b07a-463a-86cb-14d49c83e676

import Mathlib
import Definitions.hex_37.hex_e4.Def_Rudin_Continuum_Chart

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution {S O₁ O₂ : Set E} (hSc : IsClosed S) (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (hd : Disjoint O₁ O₂) (hcov : Q.I \ S ⊆ O₁ ∪ O₂) {W : Section Q} (h₀ : W.end0 ⊆ O₁ \ S)
    (h₁ : W.end1 ⊆ O₂ \ S) : W ∈ Q.G S := by
  have hclos : ∀ {O : Set E}, IsOpen O → ∀ z ∈ closure W.carrier, z ∈ O \ S →
      z ∈ closure ((W.carrier \ S) ∩ O) := by
    intro O hO z hz hzO
    rw [_root_.mem_closure_iff] at hz ⊢
    intro o ho hzo
    obtain ⟨w, ⟨⟨hwo, hwO⟩, hwS⟩, hwW⟩ :=
      hz (o ∩ O ∩ Sᶜ) ((ho.inter hO).inter hSc.isOpen_compl) ⟨⟨hzo, hzO.1⟩, hzO.2⟩
    exact ⟨w, hwo, ⟨hwW, hwS⟩, hwO⟩
  refine ⟨?_, (W.carrier \ S) ∩ O₁, (W.carrier \ S) ∩ O₂, ?_,
    hd.mono inter_subset_right inter_subset_right,
    ⟨interior W.links ∩ Sᶜ ∩ O₁, (isOpen_interior.inter hSc.isOpen_compl).inter hO₁, ?_⟩,
    ⟨interior W.links ∩ Sᶜ ∩ O₂, (isOpen_interior.inter hSc.isOpen_compl).inter hO₂, ?_⟩,
    fun z hz => hclos hO₁ z hz.1.1 (h₀ hz),
    fun z hz => hclos hO₂ z hz.1.1 (h₁ hz)⟩
  · rw [Set.disjoint_left]
    rintro z hzS (hz | hz)
    · exact (h₀ hz).2 hzS
    · exact (h₁ hz).2 hzS
  · ext w
    constructor
    · intro hw
      rcases hcov ⟨hw.1.1, hw.2⟩ with h | h
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, h⟩
    · rintro (h | h)
      exacts [h.1, h.1]
  · ext w
    simp only [RudinSeq.Section.carrier, mem_inter_iff, mem_sdiff, mem_compl_iff]
    tauto
  · ext w
    simp only [RudinSeq.Section.carrier, mem_inter_iff, mem_sdiff, mem_compl_iff]
    tauto
