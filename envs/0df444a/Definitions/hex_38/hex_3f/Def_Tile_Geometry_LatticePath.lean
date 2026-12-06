-- Prove2me | Definitions.hex_38.hex_3f.Def_Tile_Geometry_LatticePath
-- name    : Tile_Geometry_LatticePath
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:15:21.902945+00:00
-- url     : https://prove2.me/theorems/383f1829-6a41-4a70-8e20-0cae6c4ae9cf
-- title:
--   Tile.Geometry.LatticePath
-- statement:
--   Position paths, rays and the simple connector.
--
--   Definition layer of module `Tile.Geometry.LatticePath` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Geometry/LatticePath.lean

import Definitions.hex_cd.hex_a9.Def_Tile_Geometry_Planar_CycleParity
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.Range

namespace Tile

namespace Geometry

theorem mem_zip_tail_iff {α : Type*} {l : List α} {s : α × α} :
    s ∈ l.zip l.tail ↔ ∃ i, ∃ h : i + 1 < l.length, s = (l[i], l[i + 1]) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_zip, List.length_tail] at hi
    exact ⟨i, by omega, by simp [List.getElem_zip]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simp; omega, by simp [List.getElem_zip]⟩

/-- **A position path** (plan §7.2/§7.3 "position path"): a nonempty list of lattice
positions, consecutive entries grid-adjacent, no position repeated.  It records geometry
only — no tile types, and no chronological growth order. -/
structure LatticePath (d : ℕ) where
  vertices : List (Position d)
  ne_nil : vertices ≠ []
  chain : vertices.IsChain Adjacent
  nodup : vertices.Nodup

namespace LatticePath

variable {d : ℕ} (P : LatticePath d)

/-- The bonds (consecutive pairs) in path order. -/
def bonds : List (Position d × Position d) := P.vertices.zip P.vertices.tail

theorem mem_bonds_iff {s : Position d × Position d} :
    s ∈ P.bonds ↔ ∃ i, ∃ h : i + 1 < P.vertices.length,
      s = (P.vertices[i], P.vertices[i + 1]) :=
  mem_zip_tail_iff

theorem adjacent_of_mem_bonds {s : Position d × Position d} (hs : s ∈ P.bonds) :
    Adjacent s.1 s.2 := by
  obtain ⟨i, hi, rfl⟩ := P.mem_bonds_iff.mp hs
  exact P.chain.getElem i hi

/-- Image of a path under an injective map preserving grid adjacency. -/
def map {d' : ℕ} (f : Position d → Position d') (hf : Function.Injective f)
    (hadj : ∀ p q, Adjacent p q → Adjacent (f p) (f q)) : LatticePath d' where
  vertices := P.vertices.map f
  ne_nil := by simpa using P.ne_nil
  chain := (List.isChain_map f).mpr (P.chain.imp fun _ _ h => hadj _ _ h)
  nodup := P.nodup.map hf

theorem map_vertices {d' : ℕ} (f : Position d → Position d') (hf : Function.Injective f)
    (hadj : ∀ p q, Adjacent p q → Adjacent (f p) (f q)) :
    (P.map f hf hadj).vertices = P.vertices.map f := rfl

end LatticePath

section Examples

/-- Planar position with literal coordinates (examples only). -/
abbrev pos2 (a b : ℤ) : Position 2 := ![a, b]

end Examples

end Geometry

end Tile


