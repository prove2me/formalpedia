-- Prove2me | Definitions.hex_80.hex_36.Def_Tile_Construction_Progress_ContextUnique_grp
-- name    : Tile_Construction_Progress_ContextUnique_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:07:14.97891+00:00
-- url     : https://prove2.me/theorems/80360c57-4078-5351-a3e2-841a2b07c78f
-- title:
--   Progress.ContextUnique and 5 more modules
-- statement:
--   Definition layer of 6 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Progress.DecodedTake`, `Tile.Construction.Progress.FiniteEnvelope`, `Tile.Construction.Progress.DecodedOwnerExtraction`, `Tile.Construction.Progress.CaseNoHead`, `Tile.Construction.Progress.ColoredOneStep`, `Tile.Construction.Progress.ContextUnique`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Progress/DecodedTake.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Progress/FiniteEnvelope.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Progress/DecodedOwnerExtraction.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Progress/CaseNoHead.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Progress/ColoredOneStep.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Progress/ContextUnique.lean

import Definitions.hex_f2.hex_53.Def_Tile_Construction_Passes_Out_Word_grp
import Definitions.hex_e6.hex_91.Def_Tile_Simulation_RepresentationCommitSound
import Definitions.hex_6f.hex_e1.Def_Tile_Construction_Passes_Lift_LftCodebook
import Definitions.hex_4c.hex_9e.Def_Tile_Construction_Progress_ReceiverIdentity

-- source: Tile.Construction.Progress.DecodedTake
section

set_option autoImplicit false

namespace Tile.Construction.Progress.DecodedTake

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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The actual TAKE of a decoded nonseed block `x` with decoded value `u`, its
classification, its owner and the receiver context whose SELECT placed it. -/
structure DecodedTake {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
    (cert : LineageCertificate code hcode hseed G alpha) (x : Position 2)
    (u : TileType 2 (GluePort code.Label)) where
  /-- Decoder side of the Commit branch. -/
  side : Fin 4
  /-- TAKE index of the Commit branch. -/
  index : Nat
  bound : index < Tile.Construction.Select.Sites.siteCount code.tiles.length
  /-- The decoded value is the positional candidate at the TAKE index. -/
  entry_eq : Tile.Construction.Select.Sites.cand code code.tiles.length side index = some u
  /-- The actual TAKE occurrence. -/
  take : cert.history.NonseedOccurrence
  take_position : (cert.history.placement take).position =
    Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (Tile.Construction.Encoding.GridLayout.slice.embed x)
      (Tile.Construction.Select.Sites.station code.tiles.length side index)
  take_prime : Tile.Construction.Take.Prime.TakePrime
      (Tile.Construction.Seed.MacroSeedLane.sideIdx side) index
    (cert.history.placement take).tile
  role : SelectStationRole
  choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef
  take_reg : (cert.ancestry.registration take).source = .selectStation role choice
  is_take : role.IsTake
  even : role.odd = false
  role_side : role.side = Tile.Construction.Seed.MacroSeedLane.sideIdx side
  owner_eq : (cert.ancestry.registration take).source.owner = x
  /-- The receiver CD occurrence whose `receiverSelect` edge entered this SELECT. -/
  cdSource : cert.history.NonseedOccurrence
  context : ReceiverContext code
  cdIndex : Fin (context.cdMoves hcode hseed).length
  cd_lt : cert.history.rank cdSource < cert.history.rank take
  cd_reg : (cert.ancestry.registration cdSource).source = .receiver context (.cd cdIndex)
  word_eq : role.word = context.selectWord
  frame_eq : role.frame = context.selectFrame hcode hseed
  receiver_eq : context.receiver = x
  side_eq : side = 2 + context.side

end

end Tile.Construction.Progress.DecodedTake



end

-- source: Tile.Construction.Progress.FiniteEnvelope
section

set_option autoImplicit false

namespace Tile.Construction.Progress.FiniteEnvelope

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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section State

variable {source : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}

/-- Some actual occurrence is registered as SELECT station or return material
of a word whose sender (owner) is `y`: the actual native entry is present. -/
def SelectPresent (ancestry : AuthenticatedAncestry raw) (y : Position 2) : Prop :=
  ∃ child : history.NonseedOccurrence,
    (∃ role choice, (ancestry.registration child).source = .selectStation role choice ∧
      role.word.sender = y) ∨
    (∃ role choice, (ancestry.registration child).source = .selectReturn role choice ∧
      role.word.sender = y)

/-- Some actual occurrence is registered as the centre claim of a receiver
context anchored at `y`. -/
def ClaimPresent (ancestry : AuthenticatedAncestry raw) (y : Position 2) : Prop :=
  ∃ (child : history.NonseedOccurrence) (context : ReceiverContext code),
    (ancestry.registration child).source = .receiver context .claim ∧ context.receiver = y

/-- Some actual occurrence is registered as receiver material of a context
anchored at `y`. By `AuthSource.RootBound` such material has an actual HEAD
occurrence of that context, so this is the paper's "a HEAD exists". -/
def ReceiverPresent (ancestry : AuthenticatedAncestry raw) (y : Position 2) : Prop :=
  ∃ (child : history.NonseedOccurrence) (context : ReceiverContext code)
    (role : ReceiverRole hcode hseed context),
    (ancestry.registration child).source = .receiver context role ∧ context.receiver = y

end State

/-- The common hypotheses of every case: a finite actual history of a finitely
produced state, an authenticated ancestry with materials, and a raw target
demand at `y`. -/
def CaseHyp (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
    (P : ∀ {st : (simulator code hcode hseed).State}
      {placements : List (simulator code hcode hseed).Placement}
      {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
        placements st}
      {raw : RawSkeleton (SourceHistory.finite placements run)},
      AuthenticatedAncestry raw → Position 2 → Prop)
    (Q : Position 2 → Position 3 → Prop) : Prop :=
  ∀ (st : (simulator code hcode hseed).State)
    (placements : List (simulator code hcode hseed).Placement)
    (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st)
    (raw : RawSkeleton (SourceHistory.finite placements run))
    (ancestry : AuthenticatedAncestry raw),
    SourceMaterial.AuthenticatedMaterials ancestry →
    ∀ (y : Position 2) (t : TileType 2 (GluePort code.Label)),
      Tile.Construction.Model.Witness.RawDemand (representation code hcode hseed)
          Tile.Construction.Encoding.GridLayout.slice
        (code.system hcode) st.1 y t →
      P ancestry y →
      ∃ (p : Position 3) (tile : TileType 3 (GluePort String)),
        Q y p ∧ (simulator code hcode hseed).CanAttach st p tile

/-- The native cube `B(y)` of target site `y`. -/
def InCube (code : CanonicalTargetCode 2) (y : Position 2) (p : Position 3) : Prop :=
  Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) p =
      Tile.Construction.Encoding.GridLayout.slice.embed y

/-- The fixed envelope `E_y`. -/
def InEnvelope (code : CanonicalTargetCode 2) (y : Position 2) (p : Position 3) : Prop :=
  p ∈ Tile.Construction.Model.Witness.demandCells (Tile.Construction.Model.Repr.blockScale
      code.tiles.length) Tile.Construction.Encoding.GridLayout.slice y

/-- OPEN, paper §2.4 (CP4 entry-present, the source analysis): with actual owner-`y` SELECT
material present, there is a move in `B(y)`. -/
def CaseEntry (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1) :
    Prop :=
  CaseHyp code hcode hseed (fun ancestry y => SelectPresent ancestry y) (InCube code)

/-- OPEN, paper §2.3 (M4-CLAIMED-PREENTRY, the source analysis): an actual claim of `y` and
no owner-`y` SELECT material give a move in `B(y)` (START/RET/CD/BGATE/LU list). -/
def CaseClaimNoEntry (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  CaseHyp code hcode hseed
    (fun ancestry y => ClaimPresent ancestry y ∧ ¬SelectPresent ancestry y) (InCube code)

/-- OPEN, paper §2.2 (CP3 unclaimed §§3–7): actual owner-`y` receiver
material (hence a HEAD) and no claim give a move in `B(y)` (intake list I(q)). -/
def CaseHeadNoClaim (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  CaseHyp code hcode hseed
    (fun ancestry y => ReceiverPresent ancestry y ∧ ¬ClaimPresent ancestry y ∧
      ¬SelectPresent ancestry y) (InCube code)

/-- OPEN, paper §2.1 (CP3 unclaimed §§2,8 and M4-NOHEAD §2): no owner-`y`
receiver material gives a move in `E_y` (the immediate HEAD at a present gate,
in `B(y)`; otherwise the first missing delivery tile, in `B(x) ∪ B(y)`). -/
def CaseNoHead (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1) :
    Prop :=
  CaseHyp code hcode hseed
    (fun ancestry y => ¬ReceiverPresent ancestry y ∧ ¬ClaimPresent ancestry y ∧
      ¬SelectPresent ancestry y) (InEnvelope code)

/-- The four open case theorems, under exactly the field's premises. -/
def FiniteEnvelopeCases : Prop :=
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
    BirthAuthentication code hcode hseed → CleanAndRootOwnership code hcode hseed →
    RepresentationCommitSound.CommitAttachable (representation code hcode hseed)
      Tile.Construction.Encoding.GridLayout.slice (simulator code hcode hseed) (code.system hcode) →
    CaseEntry code hcode hseed ∧ CaseClaimNoEntry code hcode hseed ∧
      CaseHeadNoClaim code hcode hseed ∧ CaseNoHead code hcode hseed

end

end Tile.Construction.Progress.FiniteEnvelope



end

-- source: Tile.Construction.Progress.DecodedOwnerExtraction
section

set_option autoImplicit false

namespace Tile.Construction.Progress.DecodedOwnerExtraction

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The source certificate of an authenticated finite history; its decoder
roots come from `CleanAndRootOwnership`. -/
def finiteCertificate (clean : CleanAndRootOwnership code hcode hseed)
    {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw)
    (materials : SourceMaterial.AuthenticatedMaterials ancestry) :
    SourceCertificate code hcode hseed st where
  history := SourceHistory.finite placements run
  raw := raw
  ancestry := ancestry
  materials := materials
  roots := (clean st _ raw ancestry materials).1

end

end Tile.Construction.Progress.DecodedOwnerExtraction



end

-- source: Tile.Construction.Progress.CaseNoHead
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseNoHead

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope

open Tile.Construction.Progress.OwnerDescent

open Tile.Construction.Progress.ReceiverIdentity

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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The HEAD reader site of the incoming edge on side `side` of `y`
(`ReceiverContext.headPosition` without a context). -/
def headSite (n : ℕ) (y : Position 2) (side : Fin 4) : Position 3 :=
  Tile.Construction.Intake.Lane.laneCell n (Tile.Construction.Model.ServiceInstallLayout.incoming y
      side) (Tile.Checker.TreeStock.pos (-1) 1 1)

/-- The installed odd HEAD tile of side `side` (`AuthSource.receiverHeadTile`). -/
def headTile (side : Fin 4) : TileType 3 (GluePort String) :=
  Tile.Construction.Frames.Frozen.tile (side+2) (Tile.Construction.Prefix.Spelling.physicalSpell
    (Tile.Construction.Prefix.PrefixStructuralReader.readerTile true .head true .lu))

/-- The actual setting of §2.1: a finite actual history with authenticated
records, an undecoded `y` without owner-`y` receiver, claim or SELECT material,
and a decoded face neighbour `x = y + e`. -/
def NoHeadSetting (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
    (P : ∀ (st : (simulator code hcode hseed).State)
      (placements : List (simulator code hcode hseed).Placement)
      (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
        placements st)
      (raw : RawSkeleton (SourceHistory.finite placements run)),
      AuthenticatedAncestry raw → Position 2 → Position 2 → Prop) : Prop :=
  ∀ (st : (simulator code hcode hseed).State)
    (placements : List (simulator code hcode hseed).Placement)
    (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st)
    (raw : RawSkeleton (SourceHistory.finite placements run))
    (ancestry : AuthenticatedAncestry raw),
    SourceMaterial.AuthenticatedMaterials ancestry →
    ∀ y : Position 2,
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
          y = none →
      ¬ReceiverPresent ancestry y → ¬ClaimPresent ancestry y → ¬SelectPresent ancestry y →
      ∀ (e : Direction 2) (u : TileType 2 (GluePort code.Label)),
        (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
            st.1
          (Position.translate e.step y) = some u →
        P st placements run raw ancestry y (Position.translate e.step y)

/-- The extraction clauses of a substate `G` of `X` (M3 extraction, as consumed
by M4 §2.1 line 101): `alpha` is the represented image of `X`, `G ⊆ X`, the seed
retained, and every omitted occurrence of `X` has an undecoded owner.

Interface note (2026-10-17, the source analysis §7): an earlier version also asked every
decoded-owner occurrence to be retained with a LITERALLY equal registration
source. M4 never used that clause (`caseNoHead_of` and
`Tile.Construction.Intake.DeliveryScript.deliveryScriptLocal_of` discard it), and the kept-history
construction cannot give it: dropping undecoded-owner occurrences compresses
birth ranks, so a retained source is the strict reindex
`AuthSource.reindex (rk cX)` of the old one, not equal to it. The clause was
removed; the four clauses kept here are exactly the ones M4 consumes. -/
def Extracts {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw)
    (G : (simulator code hcode hseed).State) (alpha : (code.system hcode).State)
    (cert : LineageCertificate code hcode hseed G alpha) : Prop :=
  alpha.1 = (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice st.1 ∧
  Configuration.IsSubconfiguration G.1 st.1 ∧
  (∀ p τ, (simulator code hcode hseed).seed p = some τ → G.1 p = some τ) ∧
  (∀ o : (SourceHistory.finite placements run).NonseedOccurrence,
    G.1 ((SourceHistory.finite placements run).placement o).position ≠
        some ((SourceHistory.finite placements run).placement o).tile →
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
        (ancestry.registration o).source.owner = none)

/-- M3 extraction as consumed by M4 §2.1 line 101: the substate retaining the
seed and all decoded-owner occurrences is producible with `Adm₀(G,α)` over the
represented image and omits only undecoded-owner occurrences. Proved from the
field premises `CleanAndRootOwnership` and `CommitAttachable` in
`Tile.Construction.Progress.DecodedOwnerExtraction.decodedOwnerExtraction_of` (kept history). -/
def DecodedOwnerExtraction (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  NoHeadSetting code hcode hseed fun _ _ _ _ ancestry _ _ =>
    ∃ (G : (simulator code hcode hseed).State) (alpha : (code.system hcode).State)
      (cert : LineageCertificate code hcode hseed G alpha), Extracts ancestry G alpha cert

/-- OPEN, shared with `colored_one_step` (CP2 same-choice delivery script,
`AmbientReserveFromAdm₀`, selected-face crossing and repaired DELAY confinement;
M4 §2.1 lines 101–105): for a demanded tile `t` of `y` that the decoded
neighbour `x = y + e` binds on face `e` (`0 < bondStrength t u e`; CP2 builds a
delivery toward `y` only then, otherwise `x`'s row halts), on the retained
owner-`x` certificate and the bay toward `y`, a finite script of installed tiles, each with a
threshold parent earlier in the script or present in `G`, compatible with `G`, inside
`B(x) ∪ B(y)`, ending at the HEAD of `y`'s side facing `x`, whose site is vacant
in `G`. -/
def DeliveryScriptLocal (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (st : (simulator code hcode hseed).State)
    (placements : List (simulator code hcode hseed).Placement)
    (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st)
    (raw : RawSkeleton (SourceHistory.finite placements run))
    (ancestry : AuthenticatedAncestry raw),
    SourceMaterial.AuthenticatedMaterials ancestry →
    ∀ y : Position 2,
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
          y = none →
      ¬ReceiverPresent ancestry y → ¬ClaimPresent ancestry y → ¬SelectPresent ancestry y →
      ∀ (t : TileType 2 (GluePort code.Label)), t ∈ (code.system hcode).tileSet →
      ∀ (e : Direction 2) (u : TileType 2 (GluePort code.Label)),
        (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
            st.1
          (Position.translate e.step y) = some u →
        0 < bondStrength (code.system hcode).glue.interactionLaw t u e →
    ∀ (G : (simulator code hcode hseed).State) (alpha : (code.system hcode).State)
      (cert : LineageCertificate code hcode hseed G alpha), Extracts ancestry G alpha cert →
    ∃ (script : List (Position 3 × TileType 3 (GluePort String))) (side : Fin 4),
      (Tile.Construction.Model.ServiceInstallLayout.incoming y side).1 =
          Position.translate e.step y ∧
      (∃ pre, script = pre ++ [(headSite code.tiles.length y side,headTile side)]) ∧
      G.1 (headSite code.tiles.length y side) = none ∧
      (∀ a ∈ script, a.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) ∧
      (∀ i : Fin script.length, Tile.Construction.Progress.FirstMissing.ParentAt
          (simulator code hcode hseed) G.1 script i) ∧
      Tile.Construction.Progress.FirstMissing.Compatible G.1 script ∧
      (∀ a ∈ script, InCube code (Position.translate e.step y) a.1 ∨ InCube code y a.1)

/-- OPEN (M4 §1 line 76, NoPostSelectBeforeDecode; the first-TAKE decode of
M1/M2, shared with `CaseEntry`): an actual SELECT return of owner `b` has `b`
decoded. -/
def NoPostSelectBeforeDecode (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (st : (simulator code hcode hseed).State)
    (placements : List (simulator code hcode hseed).Placement)
    (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st)
    (raw : RawSkeleton (SourceHistory.finite placements run))
    (ancestry : AuthenticatedAncestry raw),
    SourceMaterial.AuthenticatedMaterials ancestry →
    ∀ (o : (SourceHistory.finite placements run).NonseedOccurrence) (role : SelectReturnRole)
      (choice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration o).source = .selectReturn role choice →
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
        role.word.sender ≠ none

end

end Tile.Construction.Progress.CaseNoHead



end

-- source: Tile.Construction.Progress.ColoredOneStep
section

set_option autoImplicit false

namespace Tile.Construction.Progress.ColoredOneStep

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Progress.FiniteEnvelope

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

section Generic

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Sites occupied in `X` and vacant in `base`. -/
def NewSites (base X : RawAssembly d (GluePort Label)) : Set (Position d) :=
  {p | X p ≠ none ∧ base p = none}

/-- Entries of one script at one site carry one tile. -/
def SiteConsistent (script : List (Position d × TileType d (GluePort Label))) : Prop :=
  ∀ a ∈ script, ∀ b ∈ script, a.1 = b.1 → a.2 = b.2

end Generic

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- `docs/r5-colored-one-step-proof.md` §1.2: from every Adm₀ certificate and every
legal target step, a finite simulator production representing exactly the new
target state. -/
def FiniteDecodeLift (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ {source : (simulator code hcode hseed).State} {alpha beta : (code.system hcode).State},
    (code.system hcode).Producible alpha → (code.system hcode).OneStep alpha beta →
    LineageCertificate code hcode hseed source alpha →
    ∃ finish : (simulator code hcode hseed).State,
      (simulator code hcode hseed).FiniteProduces source finish ∧
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
          finish.1 = beta.1

/-- OPEN (`docs/r5-colored-one-step-proof.md` §2.4; M3 §6 CP2 delivery followed by
the M3 receiver lift; shared with M4 CaseNoHead through `DeliveryScript`): for an
Adm₀ certificate, an undecoded `y` and a decoded face neighbour `x = y + e` whose
tile `u` binds the target tile `t`, a finite script of installed tiles with
parents, compatible with `G`, site-consistent, inside `B(x) ∪ B(y)`, whose
presence decodes `y` to `t`. -/
def ColoredScript (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (G : (simulator code hcode hseed).State) (alpha : (code.system hcode).State),
    LineageCertificate code hcode hseed G alpha →
    ∀ (y : Position 2) (e : Direction 2) (u t : TileType 2 (GluePort code.Label)),
      alpha.1 y = none → alpha.1 (Position.translate e.step y) = some u →
      t ∈ (code.system hcode).tileSet →
      0 < bondStrength (code.system hcode).glue.interactionLaw t u e →
      ∃ script : List (Position 3 × TileType 3 (GluePort String)),
        (∀ a ∈ script, a.2 ∈
            Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) ∧
        (∀ i : Fin script.length,
          Tile.Construction.Progress.FirstMissing.ParentAt (simulator code hcode hseed) G.1 script
              i) ∧
        Tile.Construction.Progress.FirstMissing.Compatible G.1 script ∧ SiteConsistent script ∧
        (∀ a ∈ script, InCube code (Position.translate e.step y) a.1 ∨ InCube code y a.1) ∧
        ∀ X : RawAssembly 3 (GluePort String), Configuration.IsSubconfiguration G.1 X →
          (∀ a ∈ script, X a.1 = some a.2) →
          (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
              X y = some t

end

end Tile.Construction.Progress.ColoredOneStep



end

-- source: Tile.Construction.Progress.ContextUnique
section

set_option autoImplicit false

namespace Tile.Construction.Progress.ContextUnique

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.ReceiverIdentity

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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **One site, one occurrence**, in every actual history. For an omega history both
occurrences lie in the finite prefix of length `a + b + 1`, a genuine placement run. -/
theorem occurrence_eq_of_position {source : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed source) {a b : history.NonseedOccurrence}
    (h : (history.placement a).position = (history.placement b).position) : a = b := by
  cases history with
  | finite placements run => exact finite_occurrence_eq_of_position h
  | omega src trace finish_eq =>
    change Nat at a b
    change (trace.placement a).position = (trace.placement b).position at h
    have hnodup := (trace.prefixRun (a + b + 1)).positions_nodup (simulator code hcode hseed)
    have hlen : ∀ i, i < a + b + 1 →
        i < ((trace.prefixPlacements (a + b + 1)).map System.Placement.position).length := by
      intro i hi
      rw [List.length_map, System.OmegaCausalProjection.OmegaPlacementTrace.length_prefixPlacements]
      exact hi
    have hget : ∀ i (hi : i < a + b + 1),
        ((trace.prefixPlacements (a + b + 1)).map System.Placement.position).get
          ⟨i, hlen i hi⟩ = (trace.placement i).position := by
      intro i hi
      rw [List.get_eq_getElem, List.getElem_map]
      unfold System.OmegaCausalProjection.OmegaPlacementTrace.prefixPlacements
      rw [List.getElem_ofFn]
    have heq := (List.Nodup.get_inj_iff hnodup).mp
      ((hget a (by omega)).trans (h.trans (hget b (by omega)).symm))
    exact congrArg Fin.val heq

end

end Tile.Construction.Progress.ContextUnique



end


