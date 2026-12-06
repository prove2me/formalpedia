-- Prove2me | Definitions.hex_d4.hex_0d.Def_Tile_Construction_Progress_CaseEntrySf_grp
-- name    : Tile_Construction_Progress_CaseEntrySf_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:41:03.845885+00:00
-- url     : https://prove2.me/theorems/d40d6fe2-dfbf-5476-9250-a25b0284862f
-- title:
--   Progress.CaseEntrySf and 2 more modules
-- statement:
--   Definition layer of 3 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Progress.CaseClaimNoEntry`, `Tile.Construction.Progress.CaseEntry`, `Tile.Construction.Progress.CaseEntrySf`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Progress/CaseClaimNoEntry.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Progress/CaseEntry.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Progress/CaseEntrySf.lean

import Definitions.hex_45.hex_5f.Def_Tile_Construction_Select_ReadCover_grp
import Definitions.hex_66.hex_ef.Def_Tile_Construction_Progress_CaseHeadNoClaim
import Definitions.hex_bb.hex_85.Def_Tile_Construction_Select_Payload

-- source: Tile.Construction.Progress.CaseClaimNoEntry
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseClaimNoEntry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope

open Tile.Construction.Progress.OwnerDescent

open Tile.Construction.Progress.ReceiverIdentity Tile.Construction.Invariant.RootOwnership

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Seed.Interior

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

/-- RET and CD roles. -/
def IsRetCd {c : ReceiverContext code} : ReceiverRole hcode hseed c → Prop
  | .ret _ => True
  | .cd _ => True
  | _ => False

/-- The SELECT entry LU of context `c`: the anchored station of column 0,
slot 0 (the target data of `AuthSourceEdge.receiverSelect`). -/
def IsEntryRole (hcode : code.Valid) (hseed : code.seed.length = 1) (c : ReceiverContext code)
    (role : SelectStationRole) : Prop :=
  role.word = c.selectWord ∧ role.side = c.selectSide ∧ role.odd = false ∧
    role.frame = c.selectFrame hcode hseed ∧ role.column.val = 0 ∧ role.slot.val = 0

/-- Claim, RET walk, CD route, in birth order. -/
def preEntryRoles (hcode : code.Valid) (hseed : code.seed.length = 1) (c : ReceiverContext code) :
    List (ReceiverRole hcode hseed c) :=
  .claim :: ((List.finRange (c.retMoves hcode hseed).length).map (fun i => .ret i) ++
    (List.finRange (c.cdMoves hcode hseed).length).map (fun i => .cd i))

/-- The full prescribed list ending in the LU tile. -/
def preEntryScript (hcode : code.Valid) (hseed : code.seed.length = 1) (c : ReceiverContext code)
    (lu : SelectStationRole) : List (Position 3 × TileType 3 (GluePort String)) :=
  (preEntryRoles hcode hseed c).map ReceiverRole.move ++ [(lu.position,lu.tile)]

/-- The actual setting of §2.3: a finite actual history with authenticated
records, an actual claim of context `c`, no owner SELECT material, and the
receiver block undecoded. -/
def Setting3 (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
    (P : ∀ (st : (simulator code hcode hseed).State)
      (placements : List (simulator code hcode hseed).Placement)
      (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
        placements st)
      (raw : RawSkeleton (SourceHistory.finite placements run)),
      AuthenticatedAncestry raw → ReceiverContext code → Prop) : Prop :=
  ∀ (st : (simulator code hcode hseed).State)
    (placements : List (simulator code hcode hseed).Placement)
    (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st)
    (raw : RawSkeleton (SourceHistory.finite placements run))
    (ancestry : AuthenticatedAncestry raw),
    SourceMaterial.AuthenticatedMaterials ancestry →
    ∀ (child : (SourceHistory.finite placements run).NonseedOccurrence) (c : ReceiverContext code),
      (ancestry.registration child).source = .receiver c .claim →
      ¬SelectPresent ancestry c.receiver →
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
          c.receiver = none →
      P st placements run raw ancestry c

/-- OPEN, static (§2.3 lines 127–133): an LU entry role exists, every list tile
is installed, and every non-claim entry has an earlier positive parent
(literal route certificates; C' once as RET's unplaced successor). -/
def PreEntryScript (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  Setting3 code hcode hseed fun _ _ _ _ _ c =>
    ∃ lu : SelectStationRole, IsEntryRole hcode hseed c lu ∧
      (∀ a ∈ preEntryScript hcode hseed c lu, a.2 ∈
          Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) ∧
      ∀ i : Fin (preEntryScript hcode hseed c lu).length, 0 < i.val →
        Tile.Construction.Progress.FirstMissing.ScriptParent (simulator code hcode hseed)
            (preEntryScript hcode hseed c lu) i

/-- OPEN, static: one tile per RET/CD site of `c`, and no RET/CD role of `c`
at an LU site. -/
def RetCdFunctional (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  Setting3 code hcode hseed fun _ _ _ _ _ c =>
    (∀ r r' : ReceiverRole hcode hseed c, IsRetCd r → IsRetCd r' →
      r.move.1 = r'.move.1 → r.move.2 = r'.move.2) ∧
    ∀ (lu : SelectStationRole), IsEntryRole hcode hseed c lu →
      ∀ r : ReceiverRole hcode hseed c, IsRetCd r → r.move.1 ≠ lu.position

/-- OPEN, static (§2.3 line 137, winning intake separation; claim window):
the own intake roles and the claim of `c` miss every RET/CD site and LU site. -/
def OwnIntakeClear (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  Setting3 code hcode hseed fun _ _ _ _ _ c =>
    ∀ r' : ReceiverRole hcode hseed c, ¬IsRetCd r' →
      (∀ r : ReceiverRole hcode hseed c, IsRetCd r → r.move.1 ≠ r'.move.1) ∧
      ∀ lu : SelectStationRole, IsEntryRole hcode hseed c lu → lu.position ≠ r'.move.1

/-- OPEN (§2.3 line 137: losing intakes miss the winner's native selected
cone): actual intake material of another side misses RET/CD/LU sites. -/
def LosingIntakeClear (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  Setting3 code hcode hseed fun _ placements run _ ancestry c =>
    ∀ (o' : (SourceHistory.finite placements run).NonseedOccurrence)
      (c' : ReceiverContext code) (r' : ReceiverRole hcode hseed c'),
      (ancestry.registration o').source = .receiver c' r' →
      c'.receiver = c.receiver → c'.side ≠ c.side → IsIntake r' → ¬IsClaim r' →
      (∀ r : ReceiverRole hcode hseed c, IsRetCd r → r.move.1 ≠ r'.move.1) ∧
      ∀ lu : SelectStationRole, IsEntryRole hcode hseed c lu → lu.position ≠ r'.move.1

/-- OPEN, static (§2.3 line 137: foreign outgoing material has depth at most
122 while this region is deeper): RET/CD and LU sites are deep. -/
def PreEntryDeep (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  Setting3 code hcode hseed fun _ _ _ _ _ c =>
    (∀ r : ReceiverRole hcode hseed c, IsRetCd r → Deep code.tiles.length r.move.1) ∧
    ∀ lu : SelectStationRole, IsEntryRole hcode hseed c lu → Deep code.tiles.length lu.position

/-- RET/CD/claim material of a context, and that context's claim. -/
def OwnRetCd (c : ReceiverContext code) (s : AuthSource code hcode hseed) : Prop :=
  ∃ r : ReceiverRole hcode hseed c, (IsRetCd r ∨ IsClaim r) ∧ s = .receiver c r

def OwnClaim (c : ReceiverContext code) (s : AuthSource code hcode hseed) : Prop :=
  s = .receiver c .claim

end

end Tile.Construction.Progress.CaseClaimNoEntry



end

-- source: Tile.Construction.Progress.CaseEntry
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseEntry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope

open Tile.Construction.Progress.OwnerDescent

open Tile.Construction.Progress.ReceiverIdentity Tile.Construction.Invariant.RootOwnership

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Seed.Interior

open Tile.Construction.Progress.CaseClaimNoEntry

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

/-- A SELECT station role of the native SELECT of context `c`: its word,
side, even parity and frame. -/
def ScriptRole (hcode : code.Valid) (hseed : code.seed.length = 1) (c : ReceiverContext code)
    (role : SelectStationRole) : Prop :=
  role.word = c.selectWord ∧ role.side = c.selectSide ∧ role.odd = false ∧
    role.frame = c.selectFrame hcode hseed

/-- The prescribed list of the role script. -/
def entryScript (roles : List SelectStationRole) :
    List (Position 3 × TileType 3 (GluePort String)) :=
  roles.map fun r => (r.position,r.tile)

/-- The actual setting of §2.4: a finite actual history with authenticated
records, an actual claim of context `c`, owner-`c.receiver` SELECT material,
and the receiver block undecoded. -/
def Setting4 (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
    (P : ∀ (st : (simulator code hcode hseed).State)
      (placements : List (simulator code hcode hseed).Placement)
      (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
        placements st)
      (raw : RawSkeleton (SourceHistory.finite placements run)),
      AuthenticatedAncestry raw → ReceiverContext code → Prop) : Prop :=
  ∀ (st : (simulator code hcode hseed).State)
    (placements : List (simulator code hcode hseed).Placement)
    (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st)
    (raw : RawSkeleton (SourceHistory.finite placements run))
    (ancestry : AuthenticatedAncestry raw),
    SourceMaterial.AuthenticatedMaterials ancestry →
    ∀ (child : (SourceHistory.finite placements run).NonseedOccurrence) (c : ReceiverContext code),
      (ancestry.registration child).source = .receiver c .claim →
      SelectPresent ancestry c.receiver →
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
          c.receiver = none →
      P st placements run raw ancestry c

/-- OPEN (M4 §2.4 "No actual semantic TAKE is present"; M1/M2 O1/O3 with the
centred claim and the earlier advertised PASS stores, `CommitLayout.decode_commit`
at SA's birth, then monotonicity): an actual SELECT station whose current row is
a semantic TAKE has its sender decoded. -/
def NoTakeBeforeDecode (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (st : (simulator code hcode hseed).State)
    (placements : List (simulator code hcode hseed).Placement)
    (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st)
    (raw : RawSkeleton (SourceHistory.finite placements run))
    (ancestry : AuthenticatedAncestry raw),
    SourceMaterial.AuthenticatedMaterials ancestry →
    ∀ (o : (SourceHistory.finite placements run).NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration o).source = .selectStation role choice → role.IsTake →
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
        role.word.sender ≠ none

/-- OPEN, static (§2.4 "Its installed full tiles, distinct positions and
positive parents come from the retained station certificates"): the `S_f` roles
are SELECT roles of `c`, their tiles are installed, every non-first entry has an
earlier positive parent, and every site is deeper than 122 from every face. -/
def EntryScript (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (S : ReceiverContext code → List SelectStationRole) : Prop :=
  Setting4 code hcode hseed fun _ _ _ _ _ c =>
    (∀ r ∈ S c, ScriptRole hcode hseed c r) ∧
    (∀ a ∈ entryScript (S c), a.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) ∧
    (∀ i : Fin (entryScript (S c)).length, 0 < i.val →
      Tile.Construction.Progress.FirstMissing.ScriptParent (simulator code hcode hseed)
          (entryScript (S c)) i) ∧
    ∀ r ∈ S c, Deep code.tiles.length r.position

/-- OPEN, static (§2.4 last paragraph: "If all were present, the forced-final SA
with Q and prior PASS witnesses would decode y"): any raw assembly holding the
claim of `c` and every `S_f` tile decodes `c.receiver`. -/
def ScriptForcesDecode (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (S : ReceiverContext code → List SelectStationRole) : Prop :=
  Setting4 code hcode hseed fun _ _ _ _ _ c =>
    ∀ X : RawAssembly 3 (GluePort String),
      X (ReceiverRole.claim : ReceiverRole hcode hseed c).move.1 =
        some (ReceiverRole.claim : ReceiverRole hcode hseed c).move.2 →
      (∀ a ∈ entryScript (S c), X a.1 = some a.2) →
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice X
          c.receiver ≠ none

/-- OPEN, actual (§2.4: the actual BGATE_SIDE root): the first `S_f` entry has
a threshold-sufficient parent present in the actual state. -/
def EntryRootPresent (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (S : ReceiverContext code → List SelectStationRole) : Prop :=
  Setting4 code hcode hseed fun st _ _ _ _ c =>
    ∀ i : Fin (entryScript (S c)).length, i.val = 0 →
      Tile.Construction.Progress.FirstMissing.ParentAt (simulator code hcode hseed) st.1
          (entryScript (S c)) i

/-- OPEN, static (§2.4 same-input geometry interface: winning Q6 only meets the
opposite read guard, excluded by `N(v)`; CHAIN slices miss SELECT; PROBE/reset/APEX
lie below it; the claim misses its strict horizontal window; RET is at height at
most −2; CD/SELECT residues and endpoints are disjoint): every receiver role of
`c` misses every `S_f` site. -/
def OwnReceiverClear (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (S : ReceiverContext code → List SelectStationRole) : Prop :=
  Setting4 code hcode hseed fun _ _ _ _ _ c =>
    ∀ (r' : ReceiverRole hcode hseed c), ∀ r ∈ S c, r.position ≠ r'.move.1

/-- OPEN, actual (§2.4: losing intakes miss the winner's native selected cone):
actual intake material of another side of the same receiver misses `S_f`. -/
def LosingIntakeSelectClear (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (S : ReceiverContext code → List SelectStationRole) : Prop :=
  Setting4 code hcode hseed fun _ placements run _ ancestry c =>
    ∀ (o' : (SourceHistory.finite placements run).NonseedOccurrence)
      (c' : ReceiverContext code) (r' : ReceiverRole hcode hseed c'),
      (ancestry.registration o').source = .receiver c' r' →
      c'.receiver = c.receiver → c'.side ≠ c.side → IsIntake r' → ¬IsClaim r' →
      ∀ r ∈ S c, r.position ≠ r'.move.1

/-- OPEN, actual (§2.4 "All actual SELECT material agrees with one physical prefix
", the five-component package of CP4 entry-present §3): an actual SELECT
station of `c` that is not a semantic TAKE and sits at an `S_f` site carries the
`S_f` tile of that site. -/
def PrefixAgreement (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (S : ReceiverContext code → List SelectStationRole) : Prop :=
  Setting4 code hcode hseed fun _ placements run _ ancestry c =>
    ∀ (o : (SourceHistory.finite placements run).NonseedOccurrence) (sr : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration o).source = .selectStation sr choice →
      ScriptRole hcode hseed c sr → ¬sr.IsTake →
      ∀ r ∈ S c, sr.position = r.position → sr.tile = r.tile

end

end Tile.Construction.Progress.CaseEntry



end

-- source: Tile.Construction.Progress.CaseEntrySf
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseEntrySf

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.CaseEntry

open Tile.Construction.Progress.CaseHeadNoClaim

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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

abbrev sfW : Nat := (Tile.Construction.Model.Scale.widths code.tiles.length).1

/-- A final binder together with its prospective installed SELECT TAKE. The TAKE trace
retains the complete option path of all preceding columns. -/
structure SfPlan (c : ReceiverContext code) where
  p : Nat
  s : Fin 4
  hEnc : Tile.Construction.Select.Payload.Encodes code hcode (sfW (code := code)) c.original.bits p
      s
  jf : Fin code.tiles.length
  isF : markAt code hcode (Tile.Construction.Select.CarriedWordSelection.recTile code p hEnc.1)
    (Tile.Construction.Select.CarriedWordSelection.segDir s) jf = Mark.f
  take : SelectStationRole
  take_role : ScriptRole hcode hseed c take
  take_isTake : take.IsTake
  take_column : take.column.val = Tile.Construction.Select.Sites.siteBit code.tiles.length
      (sfW (code := code))
    (Tile.Construction.Select.PrefixStations.bindingSite code.tiles.length p s jf.val)
  /-- At the final binder every installed current option emits TAKE. -/
  take_all_named : ∀ r ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side
      take.odd).rows,
    r.s = take.trace.state → r.b = false →
    Tile.Construction.Select.PrefixEffect.namedTakeB r.s r.b r.bp r.t = true

theorem prefixColumn_exists (role : SelectStationRole) (j : Nat) (hj : j < role.column.val) :
    ∃ tr : SelectColumn role.side role.odd role.word.bits
        ⟨j, lt_trans hj role.column.isLt⟩,
      tr.writtenPrefix = role.trace.writtenPrefix.take j ∧
      role.trace.writtenPrefix[j]? = some tr.row.bp ∧
      4 ≤ (Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd).keyOf
          tr.state := by
  have hjl : j < role.word.bits.length := lt_trans hj role.column.isLt
  have htake : role.word.bits.take role.column.val =
      role.word.bits.take j ++
        (role.word.bits[j] :: (role.word.bits.drop (j + 1)).take (role.column.val - j - 1)) := by
    have h1 : role.column.val = j + (role.column.val - j) := by omega
    have h2 : role.column.val - j = (role.column.val - j - 1) + 1 := by omega
    conv_lhs => rw [h1, List.take_add, List.drop_eq_getElem_cons hjl, h2, List.take_succ_cons]
  have hP := role.trace.path
  rw [htake] at hP
  obtain ⟨o₁, o₂, u, ho, P₁, P₂⟩ := Tile.Construction.Select.PrefixStations.outputPath_split _ _ hP
  cases P₂ with
  | cons _ _ _ out _ r hr hs hb hk _ =>
    refine ⟨⟨o₁, u, P₁, r, hr, hs, hb⟩, ?_, ?_, hk⟩
    · have hlen : o₁.length = j := by
        rw [P₁.length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hjl)]
      change o₁ = role.trace.writtenPrefix.take j
      rw [ho, ← hlen, List.take_left]
    · have hlen : o₁.length = j := by
        rw [P₁.length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hjl)]
      rw [ho, List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self]
      rfl

/-- The column trace of an earlier column `j`, from `role`'s own option path. -/
def prefixColumn (role : SelectStationRole) (j : Nat) (hj : j < role.column.val) :
    SelectColumn role.side role.odd role.word.bits ⟨j, lt_trans hj role.column.isLt⟩ :=
  Classical.choose (prefixColumn_exists role j hj)

/-- The station of the earlier column `j` at `slot`, with `role`'s word, side, parity
and frame. -/
def prefixStation (role : SelectStationRole) (j : Nat) (hj : j < role.column.val)
    (slot : Fin ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd).slots
      (prefixColumn role j hj).row.b (prefixColumn role j hj).row.bp).length) :
    SelectStationRole where
  word := role.word
  side := role.side
  odd := role.odd
  column := ⟨j, lt_trans hj role.column.isLt⟩
  trace := prefixColumn role j hj
  slot := slot
  frame := role.frame
  frame_eq := role.frame_eq

def currentStation (take : SelectStationRole)
    (i : Fin (take.slot.val + 1)) : SelectStationRole where
  word := take.word
  side := take.side
  odd := take.odd
  column := take.column
  trace := take.trace
  slot := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_iff.mpr take.slot.isLt)⟩
  frame := take.frame
  frame_eq := take.frame_eq

def priorColumnRoles (take : SelectStationRole)
    (j : Fin take.column.val) : List SelectStationRole :=
  let tr := prefixColumn take j.val j.isLt
  (List.finRange
    ((Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).slots
      tr.row.b tr.row.bp).length).map fun i =>
        prefixStation take j.val j.isLt i

def currentColumnRoles (take : SelectStationRole) : List SelectStationRole :=
  (List.finRange (take.slot.val + 1)).map (currentStation take)

def rolesThroughTake (take : SelectStationRole) : List SelectStationRole :=
  (List.finRange take.column.val).flatMap (priorColumnRoles take) ++
    currentColumnRoles take

noncomputable def S_f (c : ReceiverContext code) : List SelectStationRole := by
  classical
  exact if h : Nonempty (SfPlan (hcode := hcode) (hseed := hseed) c) then
    rolesThroughTake (Classical.choice h).take
  else []

/-- The selected prefix trace, including the TAKE column itself. -/
def columnTrace (take : SelectStationRole) (j : Nat) (hj : j ≤ take.column.val) :
    SelectColumn take.side take.odd take.word.bits ⟨j,lt_of_le_of_lt hj take.column.isLt⟩ :=
  if h : j < take.column.val then prefixColumn take j h else by
    have he : j = take.column.val := le_antisymm hj (Nat.le_of_not_gt h)
    subst j
    exact take.trace

/-- The full placed station list at any retained column. -/
def columnMoves (take : SelectStationRole) (j : Fin (take.column.val+1)) :
    List Tile.Construction.Intake.DeliveryLinks.Move :=
  Tile.Construction.Passes.Cbp.StationLinks.stationMoves take.side take.odd take.frame
      take.word.bits.length j.val
    (columnTrace take j.val (Nat.lt_succ_iff.mp j.isLt)).row

end

end Tile.Construction.Progress.CaseEntrySf



end


