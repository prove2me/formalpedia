-- Prove2me | Definitions.hex_7d.hex_28.Def_Tile_ATAM_Connectivity
-- name    : Tile_ATAM_Connectivity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:21:25.038202+00:00
-- url     : https://prove2.me/theorems/7d284cc5-7ca8-4eaf-9446-9e7faf84ea70
-- title:
--   Tile.ATAM.Connectivity
-- statement:
--   Temperature-one stability and binding connectivity.
--
--   Definition layer of module `Tile.ATAM.Connectivity` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/ATAM/Connectivity.lean

import Definitions.hex_b1.hex_ff.Def_Tile_ATAM_Stability
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace Tile

namespace ATAM

/-- The occupied support is connected using positive binding edges, rather
than merely unit-grid adjacency. -/
def BindingConnected {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState) :
    Prop :=
  Geometry.ConnectedWithin (Bonded law assembly) assembly.support

/-- One positive bond whose endpoints lie on opposite shores is a complete
weight-one cut certificate. -/
theorem cutHasWeightAtLeast_one_of_positiveBond_crossing
    {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {side : Geometry.Window d} {f : Geometry.Face d}
    (hpositive : PositiveBond law assembly f)
    (hcross : side f.cell ≠ side f.neighbor) :
    CutHasWeightAtLeast 1 law assembly side := by
  cases hcell : side f.cell <;> cases hneighbor : side f.neighbor
  · exact (hcross (hcell.trans hneighbor.symm)).elim
  · refine ⟨{f}, ?_, ?_⟩
    · intro g hg
      simp only [Finset.mem_singleton] at hg
      subst g
      exact ⟨hcell, hneighbor, hpositive⟩
    · simpa using Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hpositive)
  · refine ⟨{f.mate}, ?_, ?_⟩
    · intro g hg
      simp only [Finset.mem_singleton] at hg
      subst g
      exact ⟨by simpa using hneighbor, by simpa using hcell,
        (positiveBond_mate_iff law assembly f).mpr hpositive⟩
    · have hmate : PositiveBond law assembly f.mate :=
        (positiveBond_mate_iff law assembly f).mpr hpositive
      simpa using Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hmate)
  · exact (hcross (hcell.trans hneighbor.symm)).elim

/-- Positive-bond connectivity makes every nontrivial cut carry a positive
crossing, hence makes the assembly stable at temperature one. -/
theorem stable_one_of_bindingConnected {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    (hconnected : BindingConnected law assembly) :
    Stable 1 law assembly := by
  intro side hcut
  rcases hcut with ⟨⟨p, hp, hpfalse⟩, ⟨q, hq, hqtrue⟩⟩
  have hpath := hconnected hp hq
  have hside : side p ≠ side q := by
    rw [hpfalse, hqtrue]
    decide
  rcases Geometry.exists_crossing_of_reflTransGen hpath hside with
    ⟨x, y, hxy, hcross⟩
  rcases hxy with ⟨_, _, hbonded⟩
  rcases hbonded with ⟨f, rfl, rfl, hpositive⟩
  exact cutHasWeightAtLeast_one_of_positiveBond_crossing hpositive hcross

end ATAM

end Tile


