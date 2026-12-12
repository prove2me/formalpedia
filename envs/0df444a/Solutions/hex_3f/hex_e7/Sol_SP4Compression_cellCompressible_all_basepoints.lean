-- Prove2me | solution 1 for SP4Compression.cellCompressible_all_basepoints
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-12T13:05:47.561794+00:00
-- url     : https://prove2.me/submissions/ab9d3414-954e-4092-80b3-eeb0d0d0b941
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Topology.Homotopy.HomotopyGroup
import Definitions.hex_1d.hex_86.Def_SP4Compression
import Theorems.hex_b9.hex_af.Thm_SP4Compression_homotopyGroup_pi_subsingleton_of_path

set_option autoImplicit false

universe v

/-- Cell-compressibility at a point is exactly the assertion that every cubical homotopy
group at that point is a singleton.  This is immediate from the definition of
`HomotopyGroup` as the quotient of generalized loops by rel-boundary homotopy. -/
private theorem cellCompressible_iff_subsingleton (Y : Type v) [TopologicalSpace Y] (y : Y) :
    SP4Compression.CellCompressible Y y ↔ ∀ n, Subsingleton (HomotopyGroup.Pi n Y y) := by
  constructor
  · intro h n
    constructor
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro f g
    exact Quotient.sound ((h n f).some.trans (h n g).some.symm)
  · intro h n f
    have hsub : Subsingleton (HomotopyGroup.Pi n Y y) := h n
    exact ⟨Quotient.exact (@Subsingleton.elim _ hsub (Quotient.mk _ f)
      (Quotient.mk _ (GenLoop.const : GenLoop (Fin n) Y y)))⟩

theorem solution (Y : Type v) [TopologicalSpace Y] (y : Y)
    (hcell : SP4Compression.CellCompressible Y y) (hpath : PathConnectedSpace Y) :
    ∀ y' : Y, SP4Compression.CellCompressible Y y' := by
  intro y'
  rw [cellCompressible_iff_subsingleton] at hcell ⊢
  intro n
  haveI : PathConnectedSpace Y := hpath
  exact SP4Compression.homotopyGroup_pi_subsingleton_of_path Y y y'
    (PathConnectedSpace.somePath y y') n (hcell n)
