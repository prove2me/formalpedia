-- Prove2me | Definitions.hex_55.hex_90.Def_Tile_Witness_T18_Table
-- name    : Tile_Witness_T18_Table
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:08:34.235347+00:00
-- url     : https://prove2.me/theorems/5590cde7-203c-45ea-82ae-67ba6f402255
-- title:
--   Tile.Witness.T18.Table
-- statement:
--   The Figure-4 eighteen-tile witness.
--
--   Definition layer of module `Tile.Witness.T18.Table` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Witness/T18/Table.lean

import Definitions.hex_f6.hex_6f.Def_Tile_ATAM_System_part2
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic

namespace Tile

namespace Witness

namespace T18

open ATAM

/-- The sixteen printed, nonblank Figure-4 glue identities. -/
inductive Glue where
  | g1 | g2 | g3 | g4 | g5 | g6 | g7 | g8
  | g9 | g10 | g11 | g12 | g13 | g14 | g15 | g16
  deriving DecidableEq, Repr

instance : Fintype Glue where
  elems := {.g1, .g2, .g3, .g4, .g5, .g6, .g7, .g8,
    .g9, .g10, .g11, .g12, .g13, .g14, .g15, .g16}
  complete label := by cases label <;> simp

/-- The eighteen tile roles in the source figure. -/
inductive Role where
  | seed
  | topArm0 | topArm1 | topArmTurn | topArmRepeat
  | bottomArm0 | bottomArm1 | bottomArmTurn | bottomArmRepeat
  | topFingerTurn | topFingerMid | topFingerTip
  | bottomFingerTurn | bottomFingerMid | bottomFingerTip
  | keystone | flagpole | flag
  deriving DecidableEq, Repr

instance : Fintype Role where
  elems := {.seed, .topArm0, .topArm1, .topArmTurn, .topArmRepeat,
    .bottomArm0, .bottomArm1, .bottomArmTurn, .bottomArmRepeat,
    .topFingerTurn, .topFingerMid, .topFingerTip,
    .bottomFingerTurn, .bottomFingerMid, .bottomFingerTip,
    .keystone, .flagpole, .flag}
  complete role := by cases role <;> simp

/-- A four-face row before conversion to the dimension-generic tile type. -/
@[ext]
structure Ports where
  north : GluePort Glue
  east : GluePort Glue
  south : GluePort Glue
  west : GluePort Glue
  deriving DecidableEq

/-- Page north. -/
def north : Geometry.Direction 2 :=
  ⟨1, Geometry.AxisSign.positive⟩

/-- Page east. -/
def east : Geometry.Direction 2 :=
  ⟨0, Geometry.AxisSign.positive⟩

/-- Page south. -/
def south : Geometry.Direction 2 :=
  ⟨1, Geometry.AxisSign.negative⟩

/-- Page west. -/
def west : Geometry.Direction 2 :=
  ⟨0, Geometry.AxisSign.negative⟩

/-- Read a four-face record using the generic signed-axis direction type. -/
def Ports.at (ports : Ports) (direction : Geometry.Direction 2) :
    GluePort Glue :=
  if direction.axis = 0 then
    match direction.sign with
    | Geometry.AxisSign.negative => ports.west
    | Geometry.AxisSign.positive => ports.east
  else
    match direction.sign with
    | Geometry.AxisSign.negative => ports.south
    | Geometry.AxisSign.positive => ports.north

@[simp] theorem Ports.at_north (ports : Ports) :
    ports.at T18.north = ports.north := by
  rfl

@[simp] theorem Ports.at_east (ports : Ports) :
    ports.at T18.east = ports.east := by
  rfl

@[simp] theorem Ports.at_south (ports : Ports) :
    ports.at T18.south = ports.south := by
  rfl

@[simp] theorem Ports.at_west (ports : Ports) :
    ports.at T18.west = ports.west := by
  rfl

/-- Literal 18-by-4 table.  A missing value is the source figure's visually
blank, strength-zero face. -/
def ports : Role → Ports
  | .seed => ⟨some .g1, none, some .g5, none⟩
  | .topArm0 => ⟨some .g2, none, some .g1, none⟩
  | .topArm1 => ⟨some .g3, none, some .g2, none⟩
  | .topArmTurn => ⟨none, some .g4, some .g3, none⟩
  | .topArmRepeat => ⟨none, some .g4, none, some .g4⟩
  | .bottomArm0 => ⟨some .g5, none, some .g6, none⟩
  | .bottomArm1 => ⟨some .g6, none, some .g7, none⟩
  | .bottomArmTurn => ⟨some .g7, some .g8, none, none⟩
  | .bottomArmRepeat => ⟨none, some .g8, none, some .g8⟩
  | .topFingerTurn => ⟨none, none, some .g9, some .g4⟩
  | .topFingerMid => ⟨some .g9, none, some .g10, none⟩
  | .topFingerTip => ⟨some .g10, none, some .g11, none⟩
  | .bottomFingerTurn => ⟨some .g12, none, none, some .g8⟩
  | .bottomFingerMid => ⟨some .g13, none, some .g12, none⟩
  | .bottomFingerTip => ⟨some .g14, none, some .g13, none⟩
  | .keystone => ⟨some .g11, some .g15, some .g14, none⟩
  | .flagpole => ⟨none, some .g16, none, some .g15⟩
  | .flag => ⟨none, none, none, some .g16⟩

/-- The fixed-orientation generic tile represented by one source role. -/
def tile (role : Role) : TileType 2 (GluePort Glue) :=
  (ports role).at

@[simp] theorem tile_north (role : Role) : tile role north = (ports role).north :=
  rfl

@[simp] theorem tile_east (role : Role) : tile role east = (ports role).east :=
  rfl

@[simp] theorem tile_south (role : Role) : tile role south = (ports role).south :=
  rfl

@[simp] theorem tile_west (role : Role) : tile role west = (ports role).west :=
  rfl

/-- All eighteen face rows are distinct. -/
theorem ports_injective : Function.Injective ports := by
  intro first second heq
  cases first <;> cases second <;> simp_all [ports]

/-- No two role names collapse to the same fixed-orientation tile. -/
theorem tile_injective : Function.Injective tile := by
  intro first second heq
  apply ports_injective
  apply Ports.ext
  · exact congrFun heq north
  · exact congrFun heq east
  · exact congrFun heq south
  · exact congrFun heq west

/-- The exact finite tile inventory. -/
def tileSet : Finset (TileType 2 (GluePort Glue)) :=
  Finset.univ.map ⟨tile, tile_injective⟩

@[simp]
theorem tile_mem_tileSet (role : Role) : tile role ∈ tileSet := by
  simp [tileSet]

/-- The two weak labels have strength one; every other named label has
strength two.  Blank ports remain `none` and are handled by standard glue
physics. -/
def strength : Glue → ℕ
  | .g11 | .g14 => 1
  | _ => 2

def gluePhysics : GluePhysics Glue := ⟨strength⟩

/-- Singleton source seed at the fixed origin. -/
def rawSeed : RawAssembly 2 (GluePort Glue) :=
  Configuration.empty.place Geometry.Position.origin (tile .seed)

@[simp]
theorem rawSeed_origin :
    rawSeed Geometry.Position.origin = some (tile .seed) := by
  simp [rawSeed]

@[simp]
theorem rawSeed_of_ne {p : Geometry.Position 2}
    (hp : p ≠ Geometry.Position.origin) : rawSeed p = none := by
  simp [rawSeed, Configuration.place, hp]

theorem rawSeed_support :
    rawSeed.support = {Geometry.Position.origin} := by
  rw [rawSeed, Configuration.support_place]
  simp [Configuration.support, Configuration.empty]

theorem rawSeed_finite : rawSeed.support.Finite := by
  rw [rawSeed_support]
  exact Set.finite_singleton _

theorem rawSeed_isAssembly : IsAssembly rawSeed := by
  rw [IsAssembly, rawSeed_support]
  constructor
  · exact Set.singleton_nonempty _
  · intro p hp q hq
    simp only [Set.mem_singleton_iff] at hp hq
    subst p
    subst q
    exact Relation.ReflTransGen.refl

theorem rawSeed_usesOnly : UsesOnly tileSet rawSeed := by
  intro p candidate hcandidate
  by_cases hp : p = Geometry.Position.origin
  · subst p
    have htile : candidate = tile .seed :=
      (Option.some.inj (rawSeed_origin.trans hcandidate)).symm
    simp [htile]
  · rw [rawSeed_of_ne hp] at hcandidate
    contradiction

theorem rawSeed_stable :
    Stable 2 gluePhysics.interactionLaw rawSeed := by
  intro side hcut
  rcases hcut with ⟨⟨p, hp, hpfalse⟩, ⟨q, hq, hqtrue⟩⟩
  rw [rawSeed_support] at hp hq
  simp only [Set.mem_singleton_iff] at hp hq
  subst p
  subst q
  rw [hpfalse] at hqtrue
  contradiction

/-- The exact Figure-4 target TAS. -/
def system : System 2 Glue where
  glue := gluePhysics
  tileSet := tileSet
  seed := rawSeed
  temperature := 2
  temperature_pos := by decide
  seed_finite := rawSeed_finite
  seed_isAssembly := rawSeed_isAssembly
  seed_usesOnly := rawSeed_usesOnly
  seed_stable := rawSeed_stable

theorem system_temperature : system.temperature = 2 := rfl

end T18

end Witness

end Tile


