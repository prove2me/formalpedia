-- Prove2me | Definitions.hex_10.hex_4d.Def_Tile_Construction_Invariant_RootOwnership
-- name    : Tile_Construction_Invariant_RootOwnership
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:13:10.838017+00:00
-- url     : https://prove2.me/theorems/104d466d-8a9e-566b-8ea9-eabad363b5f9
-- title:
--   Tile.Construction.Invariant.RootOwnership
-- statement:
--   Stage 5 of I2: decoder-root ownership and finite cleanliness.
--
--   Definition layer of module `Tile.Construction.Invariant.RootOwnership` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Invariant/RootOwnership.lean

import Definitions.hex_f0.hex_ac.Def_Tile_Construction_Passes_Cbp_Adm0
import Definitions.hex_f2.hex_53.Def_Tile_Construction_Passes_Out_Word_grp
import Definitions.hex_6f.hex_e1.Def_Tile_Construction_Passes_Lift_LftCodebook

set_option autoImplicit false

namespace Tile.Construction.Invariant.RootOwnership

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Receiver depth at least 130 from each of the four horizontal faces of the
3D block `q`, in the block's centred frame (`Tile.Construction.Native.RetentionNotch.depthOf`). -/
def DeepIn (n : ℕ) (q p : Position 3) : Prop :=
  ∀ f : Fin 4, 130 ≤ Tile.Construction.Native.RetentionNotch.depthOf
      (Tile.Construction.Model.Repr.halfScale n) f (Tile.Construction.Model.ServiceModel.centred n q
      p)

/-- The prime decoder centre is the race centre `(0,0,-14)`. -/
theorem centerOff_eq (n : ℕ) :
    Tile.Construction.Model.Repr.centerOff n = Tile.Construction.Model.Repr.blockOff n
        (Tile.Construction.Race.Generated.pos 0 0 (-14)) := rfl

section Layout

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

theorem layout_center :
    (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).center =
        Tile.Construction.Model.Repr.centerOff code.tiles.length := by
  rw [Tile.Construction.Platform.Construction.layout_eq_positional]; rfl

end Layout

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- An outgoing (sender-owned OUT…TDN.12) registered source role. -/
def IsOutgoingSource : AuthSource code hcode hseed → Prop
  | .outgoing _ => True
  | _ => False

/-- The geometric class of a registered birth at `p` with owner `owner`:
inside the owner's 3D cube, or, for an outgoing role only, inside a
horizontal neighbour's cube at depth at most 122 from the crossed face. -/
def EnvelopeAt (n : ℕ) (owner : Position 2) (outgoing : Prop) (p : Position 3) : Prop :=
  Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n) p =
      Tile.Construction.Encoding.GridLayout.slice.embed owner ∨
    (outgoing ∧ ∃ f : Fin 4,
      Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n) p =
          Tile.Construction.Encoding.GridLayout.slice.embed owner +
              Tile.Construction.Chain.RetentionHome.vec
              (Tile.Construction.Chain.RetentionCommit.dirOf f) ∧
        Tile.Construction.Native.RetentionNotch.depthOf (Tile.Construction.Model.Repr.halfScale n) f
          (Tile.Construction.Model.ServiceModel.centred n (Blocks.blockIndex
              (Tile.Construction.Model.Repr.blockScale n) p) p) ≤ 122)

/-- OPEN (M1/M2 §§4.2–4.3, M3 §4.1 L-B): every authenticated registration of
every actual finite or omega history lies in its owner's envelope. Receiver,
SELECT and dispatch roles stay in the receiver cube; outgoing roles stay in the
sender cube or cross into a horizontal neighbour at depth ≤ 122. -/
def RegistrationEnvelope (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (source : (simulator code hcode hseed).State)
    (history : SourceHistory code hcode hseed source)
    (raw : RawSkeleton history) (ancestry : AuthenticatedAncestry raw),
    SourceMaterial.AuthenticatedMaterials ancestry →
    ∀ child : history.NonseedOccurrence,
      EnvelopeAt code.tiles.length (ancestry.registration child).source.owner
        (IsOutgoingSource (ancestry.registration child).source) (history.placement child).position

/-- OPEN (M1/M2 §1 consequence 3, CP31 no-new-X): no noninitial occurrence
puts a seed-classified tile on a block's decoder centre. -/
def NoFreshSeedCentre (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (source : (simulator code hcode hseed).State)
    (history : SourceHistory code hcode hseed source)
    (o : history.NonseedOccurrence) (block : Position 2),
    (history.placement o).position =
        Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
            (Tile.Construction.Encoding.GridLayout.slice.embed block)
          (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).center →
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).seedOf
          (history.placement o).tile = none

/-- OPEN (M1/M2 §4.3 sponsor table, §4.4): at a finitely produced state that
satisfies the regular clause, the first tile of a previously empty block has a
regular sponsor already represented before its birth. -/
def FirstOpeningSponsor (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ before : (simulator code hcode hseed).State,
    (simulator code hcode hseed).FiniteProduces (simulator code hcode hseed).seedState before →
    System.StatewiseHolds (simulator code hcode hseed)
      (Tile.Blocks.DynamicalObligations.BlockNearRepresented
        (representation code hcode hseed) Tile.Construction.Encoding.GridLayout.slice
            (simulator code hcode hseed)) before →
    ∀ (p : Position 3) (tile : TileType 3 (GluePort String)),
      (simulator code hcode hseed).CanAttach before p tile →
      (∀ q ∈ Blocks.cells (Tile.Construction.Model.Repr.blockScale code.tiles.length)
          (Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) p),
              before.1 q = none) →
      Blocks.NearRepresented Tile.Construction.Encoding.GridLayout.slice
        ((representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
            before.1)
        (Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) p)

/-- The three open residual theorems, under exactly the field's premises. -/
def CleanRootObligations : Prop :=
  ∀ (certificate : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
    Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
    Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
        Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
    Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
    Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
    Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
    Tile.Construction.Passes.Lift.LftCodebook.Codebook →
        Tile.Construction.Travel.RouteOK.TrvCodebook →
    ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
      (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
    BirthAuthentication code hcode hseed →
      RegistrationEnvelope code hcode hseed ∧ NoFreshSeedCentre code hcode hseed ∧
        FirstOpeningSponsor code hcode hseed

end

end Tile.Construction.Invariant.RootOwnership


