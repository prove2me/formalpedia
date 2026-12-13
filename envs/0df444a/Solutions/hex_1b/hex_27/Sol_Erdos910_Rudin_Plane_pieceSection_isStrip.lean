-- Prove2me | solution 1 for Erdos910.Rudin.Plane.pieceSection_isStrip
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:42:40.218002+00:00
-- url     : https://prove2.me/submissions/c9b13bd6-fda9-419d-86b8-11e7b1e06291

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips
import Theorems.hex_1b.hex_e3.Thm_Erdos910_Rudin_Plane_frontier_carrier
import Theorems.hex_98.hex_4c.Thm_Erdos910_Rudin_Plane_closure_diff_carrier
import Theorems.hex_cf.hex_d5.Thm_Erdos910_Rudin_Plane_pieceSection_point

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Chains

section Nat

variable {N u k L m L' m' : ℕ}

end Nat

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

namespace Piece

end Piece

open Piece

variable {S₀}

namespace Piece

end Piece

theorem IsPiece.hor_ends {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) :
    (pc.hor pc.c = a ∨ pc.hor pc.c = b) ∧ (pc.hor pc.e = a ∨ pc.hor pc.e = b) := by
  rcases h.ends with ⟨-, ha, hb⟩ | ⟨-, ha, hb⟩
  · exact ⟨Or.inl ha, Or.inr hb⟩
  · exact ⟨Or.inr ha, Or.inl hb⟩

end Chains

end

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

section piece

variable (U : Section Q) {d : ℕ} {pc : Piece}
  (h : IsPiece (base planeHomeomorph) (U.k + 1) d U.i (U.j + 1) pc)
include h

theorem pieceSection_i : ((pieceSection U h).i : ℝ) = pc.c := rfl

theorem pieceSection_j : ((pieceSection U h).j : ℝ) + 1 = pc.e := by
  have := h.run.1
  show (((pc.e - 1 : ℕ)) : ℝ) + 1 = pc.e
  rw [Nat.cast_sub (by omega)]; simp

theorem pieceSection_links_subset : (pieceSection U h).links ⊆ U.links :=
  iUnion₂_subset fun _ hm => piece_link_subset U h hm.1 hm.2

theorem pieceSection_carrier_subset : (pieceSection U h).carrier ⊆ U.carrier :=
  inter_subset_inter_right _ (interior_mono (pieceSection_links_subset U h))

end piece

end Plane

end

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable (U : Section Q) {d : ℕ} {pc : Piece}
  (h : IsPiece (base planeHomeomorph) (U.k + 1) d U.i (U.j + 1) pc)
include h
theorem solution : (pieceSection U h).IsStrip U := by
  refine ⟨pieceSection_carrier_subset U h, ?_⟩
  rw [← closure_diff_carrier, ← closure_diff_carrier]
  intro z hz
  rw [frontier_carrier] at hz ⊢
  obtain ⟨x, y, hx, hy, rfl⟩ := hz
  rw [pieceSection_i, pieceSection_j] at hx
  have hxI : x ∈ Icc (pc.c : ℝ) pc.e := by
    have := h.run.1
    have : (pc.c : ℝ) < pc.e := by exact_mod_cast this
    rcases hx with rfl | rfl
    · exact ⟨le_rfl, this.le⟩
    · exact ⟨this.le, le_rfl⟩
  obtain ⟨he, hH⟩ := pieceSection_point U h hxI hy
  refine ⟨pc.hor x, pc.hgt y, ?_, hH, he⟩
  have hends := h.hor_ends
  rw [cast_succ_prime] at hends
  rcases hx with rfl | rfl
  · exact hends.1
  · exact hends.2
