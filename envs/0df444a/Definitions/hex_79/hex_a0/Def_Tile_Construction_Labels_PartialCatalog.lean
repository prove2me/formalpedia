-- Prove2me | Definitions.hex_79.hex_a0.Def_Tile_Construction_Labels_PartialCatalog
-- name    : Tile_Construction_Labels_PartialCatalog
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T03:11:21.870222+00:00
-- url     : https://prove2.me/theorems/79a09f16-173a-4efc-baef-8d6ade89ec98
-- title:
--   Tile.Construction.Labels.PartialCatalog
-- statement:
--   A catalog of the currently installed v7g `Family String` values.  Missing.
--
--   Definition layer of module `Tile.Construction.Labels.PartialCatalog` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/PartialCatalog.lean

import Definitions.hex_45.hex_7c.Def_Tile_Construction_Return_Side
import Definitions.hex_ce.hex_d8.Def_Tile_Construction_Prefix_Lo3PrefixEven
import Definitions.hex_c2.hex_10.Def_Tile_Construction_Family_OriginE
import Definitions.hex_85.hex_fd.Def_Tile_Construction_Frames_FrozenFamilies
import Definitions.hex_92.hex_9d.Def_Tile_Construction_Passes_Fup_String

set_option autoImplicit false

namespace Tile.Construction.Labels.Inventory

/-- Every physical Z10B frame is the frozen-frame action on the source-role
family. Source census equality is external evidence for the catalog repoint. -/
def z10bFamily (j : Fin 4) : Tile.Construction.Family.Family String :=
  Tile.Construction.Frames.Frozen.family j Tile.Construction.FrameZero.Z10BStructural.base

/-- The installed family exposes its structural source in every frame. -/
@[simp] theorem z10bFamily_eq_structural (j : Fin 4) :
    z10bFamily j = Tile.Construction.Frames.Frozen.family j
        Tile.Construction.FrameZero.Z10BStructural.base := rfl

structure PartialCatalog where
  family? : Fam → Option (Tile.Construction.Family.Family String)

def PartialCatalog.Installed (C : PartialCatalog) : Type :=
  {f : Fam // (C.family? f).isSome}

instance (C : PartialCatalog) : DecidablePred (fun f : Fam => (C.family? f).isSome) :=
  fun f => by
    cases h : C.family? f with
    | none => exact isFalse (by simp [h])
    | some _ => exact isTrue (by simp [h])

instance (C : PartialCatalog) : Fintype C.Installed := by
  unfold PartialCatalog.Installed
  infer_instance

/-- This condition is required before the semantic ID type can index a full
inventory.  It is not established for `partialCatalog` below. -/
def PartialCatalog.Complete (C : PartialCatalog) : Prop :=
  ∀ f, (C.family? f).isSome

def PartialCatalog.family (C : PartialCatalog) (h : C.Complete)
    (f : Fam) : Tile.Construction.Family.Family String :=
  (C.family? f).get (h f)

def PartialCatalog.finalInventory (C : PartialCatalog) (h : C.Complete) :
    Tile.Construction.Family.Inventory String where
  Fam := Fam
  family := C.family h

/-- The currently installed source values in the v7g census. -/
def partialCatalog : PartialCatalog where
  family?
    | .bgate j => some (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.bgateFamily
                         else Tile.Construction.Frames.FrozenBgate.family j)
    | .bgateSide s j => some (Tile.Construction.Frames.FrozenBgateSides.family s j)
    | .cbp s => some (Tile.Construction.Family.Select.physicalFamily s)
    | .cdprime j => some (Tile.Construction.Labels.CDprimeString.family j)
    | .drp j => some (Tile.Construction.Labels.DRPString.frame j)
    | .f j => some (Tile.Construction.Family.F0.family j)
    | .fan s => some (Tile.Construction.Passes.Fan.String.family s)
    | .fup s => some (Tile.Construction.Passes.Fup.String.family s)
    | .leg j => some (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.legFamily
                       else Tile.Construction.Frames.FrozenFamilies.frame .leg j)
    | .originGate j => some (Tile.Construction.Family.OriginE.gate j)
    | .originProbeRace j => some (Tile.Construction.Family.OriginE.probeRace j)
    | .originRetCd j => some (Tile.Construction.Family.OriginE.retCd j)
    | .originSeal j => some (Tile.Construction.Family.OriginE.sealFamily j)
    | .q6d j => some (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.q6dFamily
                       else Tile.Construction.Frames.FrozenFamilies.frame .q6d j)
    | .q6e j => some (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j)
    | .q6eStitch j => some (if j.val = 0 then Tile.Construction.Prefix.Stitch.family
                             else Tile.Construction.Frames.FrozenFamilies.frame .q6estitch j)
    | .race55 j => some (if j.val = 0 then Tile.Construction.Race.Race55Source.stringFamily
                           else Tile.Construction.Frames.Frozen.family j
                                   Tile.Construction.Race.Race55Source.stringFamily)
    | .ret j => some (Tile.Construction.Return.Side.retFamily j)
    | .retSide s j => some (Tile.Construction.Return.Side.sideFamily
        (Tile.Construction.Return.Side.sideOfId s) j)
    | .seed => some Tile.Construction.Family.SeedFrozenRoots.seedFamily
    | .z10b j => some (z10bFamily j)

/-- Every semantic v7g family now has a concrete family value. -/
theorem partialCatalog_complete : partialCatalog.Complete := by
  intro f
  cases f <;> simp [partialCatalog]

/-- The complete 101-family v7g inventory. -/
def r5Inventory : Tile.Construction.Family.Inventory String :=
  partialCatalog.finalInventory partialCatalog_complete

end Tile.Construction.Labels.Inventory


