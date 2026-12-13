-- Prove2me | Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips
-- name    : Rudin_Continuum_Strips
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:17:43.162399+00:00
-- url     : https://prove2.me/theorems/fa7d8022-33d7-57e7-a038-54d967052797
-- title:
--   Horizontal arcs and piece sections
-- statement:
--   Defines the horizontal arc of a section $W$ at height $y$, $\varphi_k((i, j+1) \times \{y\})$ (`arc`), and the section given by a piece of the chart of a section $U$ (`pieceSection`), with supporting lemmas.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Strips.lean

import Mathlib
import Definitions.hex_37.hex_e4.Def_Rudin_Continuum_Chart

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

/-- The horizontal arc of `W` at height `y`. -/
def arc (W : Section Q) (y : ℝ) : Set E := (stage W.k).φ '' (Ioo (W.i : ℝ) (W.j + 1) ×ˢ {y})

theorem Section.mid_out (U : Section Q) : U.j < (stage U.k).m ∨ (stage U.k).m < U.i := by
  by_contra hc
  push Not at hc
  have := U.nobad _ hc.2 hc.1
  rcases mid_bad U.k with h | h | h
  · exact this.1 h
  · exact this.2.1 h
  · exact this.2.2 h

theorem Section.runI (U : Section Q) :
    RunI (stages (base planeHomeomorph) (U.k + 1)).L (stages (base planeHomeomorph) (U.k + 1)).m
      U.i (U.j + 1) := by
  have hL : U.j + 1 < (stage U.k).L := U.j_lt
  have hi := U.one_le_i
  have hij := U.i_le_j
  refine ⟨by omega, ?_⟩
  rcases Section.mid_out U with hm | hm
  · exact Or.inl ⟨hi, hm⟩
  · exact Or.inr ⟨hm, hL⟩

theorem Section.not_bad_links (U : Section Q) :
    Q.a ∉ U.links ∧ Q.b ∉ U.links ∧ Q.c ∉ U.links := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · obtain ⟨m, hm, hl⟩ := mem_iUnion₂.1 h
    have := U.nobad m hm.1 hm.2
    tauto

theorem stage_add (k d : ℕ) : stage (k + d) = stages (base planeHomeomorph) (k + 1 + d) := by
  show stages _ (k + d + 1) = _
  rw [Nat.add_right_comm]

theorem phi_add (k d : ℕ) :
    (stage (k + d)).φ = (stage k).φ ∘ comp (base planeHomeomorph) (k + 1) d := by
  rw [stage_add, phi_comp]

theorem cast_succ_prime (n : ℕ) : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; rfl

section piece

variable (U : Section Q) {d : ℕ} {pc : Piece}
  (h : IsPiece (base planeHomeomorph) (U.k + 1) d U.i (U.j + 1) pc)
include h

theorem hor_mem_Icc_prime {x : ℝ} (hx : x ∈ Icc (pc.c : ℝ) pc.e) :
    pc.hor x ∈ Icc (U.i : ℝ) (U.j + 1) := by
  have := h.hor_mem_Icc hx; rwa [cast_succ_prime] at this

theorem piece_link_subset {m : ℕ} (hm1 : pc.c ≤ m) (hm2 : m ≤ pc.e - 1) :
    (Q.Γ (U.k + d)).link m ⊆ U.links := by
  show (stage (U.k + d)).φ '' slink m ⊆ _
  rw [phi_add, image_comp, Section.links_eq]
  apply image_mono
  rintro _ ⟨p, hp, rfl⟩
  have hce := h.run.1
  have h1 : (pc.c : ℝ) ≤ m := by exact_mod_cast hm1
  have h2 : (m : ℝ) + 1 ≤ pc.e := by exact_mod_cast (show m + 1 ≤ pc.e by omega)
  have hpx : p.1 ∈ Icc (pc.c : ℝ) pc.e := ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hpr := h.box_subset_rect ⟨hpx, hp.2⟩
  have hmap := comp_mapsTo _ (U.k + 1) d hpr
  rw [h.formula _ hpx _ hp.2] at hmap ⊢
  exact ⟨hor_mem_Icc_prime U h hpx, hmap.2⟩

/-- The section given by a piece of the chart of `U`. -/
def pieceSection : Section Q where
  k := U.k + d
  i := pc.c
  j := pc.e - 1
  one_le_i := by
    obtain ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩⟩ := h.run <;> omega
  i_le_j := by have := h.run.1; omega
  j_lt := by
    have h1 := h.run.e_lt (stages (base planeHomeomorph) (U.k + 1 + d)).lt
    have := h.run.1
    show pc.e - 1 + 1 < (stages (base planeHomeomorph) (U.k + d + 1)).L
    rw [Nat.add_right_comm]
    omega
  nobad m hm1 hm2 := by
    have hs := piece_link_subset U h hm1 hm2
    have := Section.not_bad_links U
    exact ⟨fun ha => this.1 (hs ha), fun hb => this.2.1 (hs hb), fun hc => this.2.2 (hs hc)⟩

end piece

end Plane

end

end Erdos910.Rudin


