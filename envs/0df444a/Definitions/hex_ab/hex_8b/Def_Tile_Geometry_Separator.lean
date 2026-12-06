-- Prove2me | Definitions.hex_ab.hex_8b.Def_Tile_Geometry_Separator
-- name    : Tile_Geometry_Separator
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:03:20.907661+00:00
-- url     : https://prove2.me/theorems/ab8b5b25-4a61-4798-a95e-e7c1d2e66872
-- title:
--   Tile.Geometry.Separator
-- statement:
--   Halfspace windows with finite geometric overrides.
--
--   Definition layer of module `Tile.Geometry.Separator` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Geometry/Separator.lean

import Definitions.hex_70.hex_d6.Def_Tile_Geometry_Window_part2
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Basic
import Mathlib.Data.Finset.Basic

namespace Tile

namespace Geometry

namespace Window

/-- A translation-covariant window obtained from an arbitrary predicate in
anchor-relative coordinates and finitely many relative cell flips.  This is
the common semantic core for straight halfspaces, corners, and the finite
detours drawn in window-movie arguments. -/
structure FiniteOverride (d : ℕ) where
  relativeBase : Position d → Bool
  anchor : Position d
  flips : Finset (Position d)
  complement : Bool := false

namespace FiniteOverride

/-- Build a finite override from a relative patch carrying its desired side
value.  Only cells where `desired` differs from the base are stored. -/
def ofRelativePatch {d : ℕ} (relativeBase : Position d → Bool)
    (anchor : Position d) (region : Finset (Position d))
    (desired : Position d → Bool) : FiniteOverride d where
  relativeBase := relativeBase
  anchor := anchor
  flips := region.filter fun p => desired p ≠ relativeBase p
  complement := false

/-- Evaluate the unmodified relative-coordinate predicate. -/
def base {d : ℕ} (descriptor : FiniteOverride d) (p : Position d) : Bool :=
  descriptor.relativeBase (p - descriptor.anchor)

/-- A cell belongs to the translated finite override region. -/
def IsOverride {d : ℕ} (descriptor : FiniteOverride d)
    (p : Position d) : Prop :=
  p - descriptor.anchor ∈ descriptor.flips

instance decidableIsOverride {d : ℕ} (descriptor : FiniteOverride d)
    (p : Position d) : Decidable (descriptor.IsOverride p) := by
  unfold IsOverride
  infer_instance

@[simp]
theorem ofRelativePatch_base {d : ℕ}
    (relativeBase : Position d → Bool) (anchor : Position d)
    (region : Finset (Position d)) (desired : Position d → Bool)
    (p : Position d) :
    (ofRelativePatch relativeBase anchor region desired).base p =
      relativeBase (p - anchor) := rfl

@[simp]
theorem ofRelativePatch_isOverride_iff {d : ℕ}
    (relativeBase : Position d → Bool) (anchor : Position d)
    (region : Finset (Position d)) (desired : Position d → Bool)
    (p : Position d) :
    (ofRelativePatch relativeBase anchor region desired).IsOverride p ↔
      p - anchor ∈ region ∧
        desired (p - anchor) ≠ relativeBase (p - anchor) := by
  simp [ofRelativePatch, IsOverride]

/-- Apply the finite flips before the optional global shore exchange. -/
def rawSide {d : ℕ} (descriptor : FiniteOverride d)
    (p : Position d) : Bool :=
  if descriptor.IsOverride p then !(descriptor.base p) else descriptor.base p

/-- The total Boolean window denoted by the descriptor. -/
def toWindow {d : ℕ} (descriptor : FiniteOverride d) : Window d :=
  fun p => if descriptor.complement then !(descriptor.rawSide p)
    else descriptor.rawSide p

/-- On the declared patch, the constructed window has exactly the desired
side value. -/
theorem ofRelativePatch_toWindow_of_mem {d : ℕ}
    (relativeBase : Position d → Bool) (anchor : Position d)
    (region : Finset (Position d)) (desired : Position d → Bool)
    {p : Position d} (hp : p - anchor ∈ region) :
    (ofRelativePatch relativeBase anchor region desired).toWindow p =
      desired (p - anchor) := by
  cases hdesired : desired (p - anchor) <;>
    cases hbase : relativeBase (p - anchor) <;>
    simp [toWindow, rawSide, IsOverride, base, ofRelativePatch,
      hp, hdesired, hbase]

/-- Outside the patch, the constructed window is exactly its base. -/
theorem ofRelativePatch_toWindow_of_not_mem {d : ℕ}
    (relativeBase : Position d → Bool) (anchor : Position d)
    (region : Finset (Position d)) (desired : Position d → Bool)
    {p : Position d} (hp : p - anchor ∉ region) :
    (ofRelativePatch relativeBase anchor region desired).toWindow p =
      relativeBase (p - anchor) := by
  simp [toWindow, rawSide, IsOverride, base, ofRelativePatch, hp]

/-- Translate a descriptor solely by translating its anchor. -/
def translate {d : ℕ} (v : Position d)
    (descriptor : FiniteOverride d) : FiniteOverride d where
  relativeBase := descriptor.relativeBase
  anchor := Position.translate v descriptor.anchor
  flips := descriptor.flips
  complement := descriptor.complement

@[simp]
theorem translate_relativeBase {d : ℕ} (v : Position d)
    (descriptor : FiniteOverride d) :
    (descriptor.translate v).relativeBase = descriptor.relativeBase := rfl

@[simp]
theorem translate_anchor {d : ℕ} (v : Position d)
    (descriptor : FiniteOverride d) :
    (descriptor.translate v).anchor =
      Position.translate v descriptor.anchor := rfl

@[simp]
theorem translate_flips {d : ℕ} (v : Position d)
    (descriptor : FiniteOverride d) :
    (descriptor.translate v).flips = descriptor.flips := rfl

@[simp]
theorem translate_complement {d : ℕ} (v : Position d)
    (descriptor : FiniteOverride d) :
    (descriptor.translate v).complement = descriptor.complement := rfl

@[simp]
theorem base_translate {d : ℕ} (v p : Position d)
    (descriptor : FiniteOverride d) :
    (descriptor.translate v).base (Position.translate v p) =
      descriptor.base p := by
  simp [base, translate]

@[simp]
theorem isOverride_translate {d : ℕ} (v p : Position d)
    (descriptor : FiniteOverride d) :
    (descriptor.translate v).IsOverride (Position.translate v p) ↔
      descriptor.IsOverride p := by
  simp [IsOverride, translate]

@[simp]
theorem rawSide_translate {d : ℕ} (v p : Position d)
    (descriptor : FiniteOverride d) :
    (descriptor.translate v).rawSide (Position.translate v p) =
      descriptor.rawSide p := by
  simp [rawSide]

@[simp]
theorem toWindow_translate_apply {d : ℕ} (v p : Position d)
    (descriptor : FiniteOverride d) :
    (descriptor.translate v).toWindow (Position.translate v p) =
      descriptor.toWindow p := by
  simp [toWindow]

@[simp]
theorem toWindow_outside {d : ℕ} (descriptor : FiniteOverride d)
    {p : Position d} (hp : ¬descriptor.IsOverride p) :
    descriptor.toWindow p =
      if descriptor.complement then !(descriptor.base p) else descriptor.base p := by
  simp [toWindow, rawSide, hp]

/-- For a non-complemented descriptor, disagreement with the base is an
exact certificate that the cell is one of the stored finite flips. -/
theorem isOverride_of_toWindow_ne_base {d : ℕ}
    (descriptor : FiniteOverride d) {p : Position d}
    (hcomplement : descriptor.complement = false)
    (hne : descriptor.toWindow p ≠ descriptor.base p) :
    descriptor.IsOverride p := by
  by_contra houtside
  apply hne
  rw [descriptor.toWindow_outside houtside, hcomplement]
  rfl

theorem complemented_ne_iff (complement first second : Bool) :
    (if complement then !first else first) ≠
        (if complement then !second else second) ↔ first ≠ second := by
  cases complement <;> cases first <;> cases second <;> decide

/-- Away from the two finite endpoint overrides, boundary membership is
exactly disagreement of the relative base predicate. -/
theorem mem_boundary_of_endpoints_outside {d : ℕ}
    (descriptor : FiniteOverride d) (face : Face d)
    (hcell : ¬descriptor.IsOverride face.cell)
    (hneighbor : ¬descriptor.IsOverride face.neighbor) :
    face ∈ descriptor.toWindow.boundary ↔
      descriptor.base face.cell ≠ descriptor.base face.neighbor := by
  rw [Window.mem_boundary]
  rw [descriptor.toWindow_outside hcell,
    descriptor.toWindow_outside hneighbor]
  exact complemented_ne_iff _ _ _

end FiniteOverride

/-- A coordinate halfspace whose side assignment is flipped at finitely many
relative lattice cells.  `complement` permits globally exchanging the two
shore names without changing the geometric boundary. -/
structure HalfspaceOverride (d : ℕ) where
  axis : Fin d
  cut : ℤ
  anchor : Position d
  flips : Finset (Position d)
  complement : Bool := false

namespace HalfspaceOverride

/-- A cell belongs to the finite translated override region. -/
def IsOverride {d : ℕ} (descriptor : HalfspaceOverride d)
    (p : Position d) : Prop :=
  p - descriptor.anchor ∈ descriptor.flips

instance decidableIsOverride {d : ℕ} (descriptor : HalfspaceOverride d)
    (p : Position d) : Decidable (descriptor.IsOverride p) := by
  unfold IsOverride
  infer_instance

end HalfspaceOverride

end Window

end Geometry

end Tile


