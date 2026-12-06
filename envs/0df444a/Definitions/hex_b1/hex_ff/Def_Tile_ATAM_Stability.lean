-- Prove2me | Definitions.hex_b1.hex_ff.Def_Tile_ATAM_Stability
-- name    : Tile_ATAM_Stability
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:19:33.473263+00:00
-- url     : https://prove2.me/theorems/b1ff97d9-208c-4b84-b7a7-460b7061ba45
-- title:
--   Tile.ATAM.Stability
-- statement:
--   Weighted-cut stability.
--
--   Definition layer of module `Tile.ATAM.Stability` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/ATAM/Stability.lean

import Definitions.hex_1f.hex_21.Def_Tile_ATAM_Binding
import Definitions.hex_53.hex_2f.Def_Tile_Assembly_Assembly
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

namespace Tile

namespace ATAM

/-- An occupied positive bond oriented from the false shore to the true shore.
This orientation counts each physical crossing at most once. -/
def CutFace {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (side : Geometry.Window d) (f : Geometry.Face d) : Prop :=
  side f.cell = false ∧ side f.neighbor = true ∧
    PositiveBond law assembly f

/-- Both shores contain an occupied cell. -/
def NontrivialCut {d : ℕ} {PortState : Type*}
    (assembly : RawAssembly d PortState) (side : Geometry.Window d) : Prop :=
  (∃ p, p ∈ assembly.support ∧ side p = false) ∧
    ∃ q, q ∈ assembly.support ∧ side q = true

/-- A finite subfamily certifies that a possibly infinite cut has at least the
specified natural weight. -/
def CutHasWeightAtLeast {d : ℕ} {PortState : Type*}
    (temperature : ℕ) (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly d PortState) (side : Geometry.Window d) : Prop :=
  ∃ edges : Finset (Geometry.Face d),
    (∀ f ∈ edges, CutFace law assembly side f) ∧
      temperature ≤ ∑ f ∈ edges, faceStrength law assembly f

/-- Every nontrivial binding-graph cut reaches the temperature threshold. -/
def Stable {d : ℕ} {PortState : Type*}
    (temperature : ℕ) (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly d PortState) : Prop :=
  ∀ side, NontrivialCut assembly side →
    CutHasWeightAtLeast temperature law assembly side

/-- A finite old cut certificate survives a fresh one-cell extension. -/
theorem CutHasWeightAtLeast.place {d : ℕ} {PortState : Type*}
    {temperature : ℕ} {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly d PortState} {side : Geometry.Window d}
    {p : Geometry.Position d} {tile : TileType d PortState}
    (hfree : Configuration.Vacant assembly p)
    (hcut : CutHasWeightAtLeast temperature law assembly side) :
    CutHasWeightAtLeast temperature law (assembly.place p tile) side := by
  rcases hcut with ⟨edges, hedges, hweight⟩
  refine ⟨edges, ?_, ?_⟩
  · intro f hf
    rcases hedges f hf with ⟨hfalse, htrue, hpositive⟩
    refine ⟨hfalse, htrue, ?_⟩
    unfold PositiveBond
    rw [faceStrength_place_of_positiveBond law assembly p tile f hpositive hfree]
    exact hpositive
  · calc
      temperature ≤ ∑ f ∈ edges, faceStrength law assembly f := hweight
      _ = ∑ f ∈ edges, faceStrength law (assembly.place p tile) f := by
        apply Finset.sum_congr rfl
        intro f hf
        exact (faceStrength_place_of_positiveBond law assembly p tile f
          (hedges f hf).2.2 hfree).symm

/-- A finite cut certificate survives every immutable configuration
extension.  This is the omega-limit transport lemma; it makes no finiteness
assumption on either support. -/
theorem CutHasWeightAtLeast.mono {d : ℕ} {PortState : Type*}
    {temperature : ℕ} {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState} {side : Geometry.Window d}
    (hsub : Configuration.IsSubconfiguration small large)
    (hcut : CutHasWeightAtLeast temperature law small side) :
    CutHasWeightAtLeast temperature law large side := by
  rcases hcut with ⟨edges, hedges, hweight⟩
  refine ⟨edges, ?_, ?_⟩
  · intro f hf
    rcases hedges f hf with ⟨hfalse, htrue, hpositive⟩
    exact ⟨hfalse, htrue, hpositive.mono hsub⟩
  · calc
      temperature ≤ ∑ f ∈ edges, faceStrength law small f := hweight
      _ = ∑ f ∈ edges, faceStrength law large f := by
        apply Finset.sum_congr rfl
        intro f hf
        exact (faceStrength_eq_of_subconfiguration_of_positiveBond hsub
          (hedges f hf).2.2).symm

end ATAM

end Tile


