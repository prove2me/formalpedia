-- Prove2me | Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
-- name    : GleasonFinite_Gleason_General
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T11:45:06.628836+00:00
-- url     : https://prove2.me/theorems/fe37d38e-3569-4fc1-8b7a-973195f76c7e
-- title:
--   General
-- statement:
--   Definitions and structural lemmas for General, from Zayn Blore (zblore/gleason-finite-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Gleason's theorem in finite-dimensional complex Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Theorems.hex_a2.hex_63.Thm_Gleason_inner_cross_left
public import Theorems.hex_33.hex_02.Thm_Gleason_inner_cross_right

set_option autoImplicit false
@[expose] public section
@[expose] public section
open Matrix
open scoped Matrix InnerProductSpace
namespace Gleason
structure Frame (p q r : EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- `‖p‖ = 1`. -/
  hp : ‖p‖ = 1
  /-- `‖r‖ = 1`. -/
  hr : ‖r‖ = 1
  /-- `p ⟂ r`. -/
  hpr : ⟪p, r⟫_ℝ = 0
  /-- `q = r × p`. -/
  hq : q = cross r p
namespace Frame
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r)
include F
lemma hpq : ⟪p, q⟫_ℝ = 0 := by rw [F.hq]; exact inner_cross_right r p
lemma hqr : ⟪q, r⟫_ℝ = 0 := by rw [F.hq, real_inner_comm]; exact inner_cross_left r p
end Frame
noncomputable def rotInv (p n : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ⟪p, n⟫_ℝ • p - cross p n
namespace IsFrameFunction
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
end IsFrameFunction
noncomputable def quadFrame (M α m : ℝ) (p q r s : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  M * ⟪p, s⟫_ℝ ^ 2 + α * ⟪q, s⟫_ℝ ^ 2 + m * ⟪r, s⟫_ℝ ^ 2
section QuadFrame
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r) {M α m W : ℝ}
include F
end QuadFrame
noncomputable def reflect (a s : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  s - (2 * ⟪a, s⟫_ℝ) • a
section Zeros
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r) {h : EuclideanSpace ℝ (Fin 3) → ℝ}
  (heven : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (-s) = h s)
  (hrotp : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (rot p s) = -h s)
  (hrotr : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (rot r s) = -h s)
include F heven hrotp hrotr
end Zeros
end Gleason
end


