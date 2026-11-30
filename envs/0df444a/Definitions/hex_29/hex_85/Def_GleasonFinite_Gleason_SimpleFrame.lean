-- Prove2me | Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
-- name    : GleasonFinite_Gleason_SimpleFrame
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T09:08:58.8603+00:00
-- url     : https://prove2.me/theorems/29853479-e881-5445-8ae9-54cb65227411
-- title:
--   Simple Frame
-- statement:
--   Definitions and structural lemmas for Simple Frame, from Zayn Blore (zblore/gleason-finite-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Gleason's theorem in finite-dimensional complex Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
set_option autoImplicit false
@[expose] public section
@[expose] public section
open Matrix Real
open scoped Matrix InnerProductSpace
namespace Gleason
section Latitude
variable {p s : EuclideanSpace ℝ (Fin 3)}
end Latitude
namespace IsFrameFunction
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W m : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
end IsFrameFunction
def parallelValues (p : EuclideanSpace ℝ (Fin 3)) (f : EuclideanSpace ℝ (Fin 3) → ℝ) (l : ℝ) :
    Set ℝ :=
  f '' {s | s ∈ northern p ∧ latitude p s = l}
noncomputable def parallelSup (p : EuclideanSpace ℝ (Fin 3)) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (l : ℝ) : ℝ :=
  sSup (parallelValues p f l)
noncomputable def parallelInf (p : EuclideanSpace ℝ (Fin 3)) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (l : ℝ) : ℝ :=
  sInf (parallelValues p f l)
section Parallels
variable {p : EuclideanSpace ℝ (Fin 3)} {f : EuclideanSpace ℝ (Fin 3) → ℝ} {l : ℝ}
end Parallels
namespace IsFrameFunction
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W m : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
end IsFrameFunction
end Gleason
end


