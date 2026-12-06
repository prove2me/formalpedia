-- Prove2me | Definitions.hex_b9.hex_1b.Def_Tile_MRW20_Corollary12
-- name    : Tile_MRW20_Corollary12
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T20:06:30.188953+00:00
-- url     : https://prove2.me/theorems/b91b84b8-4bef-4f6d-9d0a-62565a00484a
-- title:
--   Tile.MRW20.Corollary12
-- statement:
--   MRW20 Corollary 1.2: conditional finite-prefix 2HAM forms.
--
--   Definition layer of module `Tile.MRW20.Corollary12` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/Corollary12.lean

import Definitions.hex_e8.hex_a0.Def_Tile_TwoHAM_Basic
import Definitions.hex_63.hex_5d.Def_Tile_MRW20_Main
import Definitions.hex_ac.hex_a9.Def_Tile_MRW20_Theorem46

namespace Tile

open Geometry ATAM ATAM.Paths ATAM.Paths.TypedWord

namespace TwoHAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

@[simp]
theorem singletonAssembly_val
    (H : TwoHAM.System d Label)
    (p : Position d)
    (t : TileType d (GluePort Label))
    (ht : t ∈ H.tileSet) :
    (H.singletonAssembly p t ht).1 =
      ATAM.System.SingletonRoot.raw p t := rfl

/-- Temperature-one aTAM, with the same inventory and singleton seed. -/
def singletonSeedATAM
    (H : TwoHAM.System d Label)
    (parent : Node d (GluePort Label))
    (hparent : parent.2 ∈ H.tileSet) :
    ATAM.System d Label where
  glue := H.glue
  tileSet := H.tileSet
  seed := ATAM.System.SingletonRoot.raw parent.1 parent.2
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by
    rw [ATAM.System.SingletonRoot.raw_support]
    exact Set.finite_singleton _
  seed_isAssembly :=
    (H.singletonAssembly parent.1 parent.2 hparent).2.2.1
  seed_usesOnly :=
    (H.singletonAssembly parent.1 parent.2 hparent).2.1
  seed_stable :=
    (H.singletonAssembly parent.1 parent.2 hparent).2.2.2

theorem singletonSeedATAM_temperatureOne
    (H : TwoHAM.System d Label)
    (parent : Node d (GluePort Label))
    (hparent : parent.2 ∈ H.tileSet) :
    (H.singletonSeedATAM parent hparent).TemperatureOne := rfl

/-- Forget the distinguished seed while preserving the raw assembly. -/
def asAssembly
    (H : TwoHAM.System d Label)
    (parent : Node d (GluePort Label))
    (hparent : parent.2 ∈ H.tileSet)
    (α : (H.singletonSeedATAM parent hparent).State) :
    H.Assembly :=
  ⟨α.1, α.2.1, α.2.2.1, α.2.2.2⟩

@[simp]
theorem asAssembly_val
    (H : TwoHAM.System d Label)
    (parent : Node d (GluePort Label))
    (hparent : parent.2 ∈ H.tileSet)
    (α : (H.singletonSeedATAM parent hparent).State) :
    (H.asAssembly parent hparent α).1 = α.1 := rfl

end System

end TwoHAM

namespace ATAM

namespace Paths

namespace TypedPath

variable {d : ℕ} {PortState : Type*}
  {law : Model.InteractionLaw PortState}

/-- Delete the first node, retaining a nonempty typed path. -/
def tailPath (P : TypedPath d law) (hlen : 2 ≤ P.nodes.length) :
    TypedPath d law where
  nodes := P.nodes.drop 1
  ne_nil := by
    intro hnil
    have hlenZero := congrArg List.length hnil
    simp only [List.length_drop, List.length_nil] at hlenZero
    omega
  simple := P.simple.drop 1

@[simp]
theorem tailPath_nodes (P : TypedPath d law)
    (hlen : 2 ≤ P.nodes.length) :
    (P.tailPath hlen).nodes = P.nodes.drop 1 := rfl

end TypedPath

end Paths

end ATAM

namespace MRW20

variable {Label : Type*} [DecidableEq Label]

/-- The printed Corollary 1.2 bound. -/
def corollary12Bound (t : ℕ) : ℕ :=
  (88 * t) ^ (4 * t + 1)

/-- Prepend a fresh parent along a positive bond. -/
def prependRay
    {law : Model.InteractionLaw (GluePort Label)}
    (parent : Node 2 (GluePort Label))
    (R : TypedRay 2 law)
    (havoid : ∀ n, (R.node n).1 ≠ parent.1)
    (hstep : PositiveRouteStep law parent (R.node 0)) :
    TypedRay 2 law where
  node
    | 0 => parent
    | n + 1 => R.node n
  injective := by
    intro x y hxy
    cases x with
    | zero =>
        cases y with
        | zero => rfl
        | succ y =>
            exact False.elim (havoid y hxy.symm)
    | succ x =>
        cases y with
        | zero =>
            exact False.elim (havoid x hxy)
        | succ y =>
            exact congrArg Nat.succ (R.injective hxy)
  step := by
    intro n
    cases n with
    | zero => exact hstep
    | succ n => exact R.step n

end MRW20

end Tile


