-- Prove2me | Definitions.hex_66.hex_ef.Def_Tile_Construction_Progress_CaseHeadNoClaim
-- name    : Tile_Construction_Progress_CaseHeadNoClaim
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:07:06.390913+00:00
-- url     : https://prove2.me/theorems/66ef4a77-de69-5a68-8aae-ecb463edd54d
-- title:
--   Tile.Construction.Progress.CaseHeadNoClaim
-- statement:
--   M4 §2.2: an actual HEAD exists, but no centre claim.
--
--   Definition layer of module `Tile.Construction.Progress.CaseHeadNoClaim` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Progress/CaseHeadNoClaim.lean

import Definitions.hex_80.hex_36.Def_Tile_Construction_Progress_ContextUnique_grp

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseHeadNoClaim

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

/-- Pre-claim intake roles: every receiver role except RET and CD. -/
def IsIntake {c : ReceiverContext code} : ReceiverRole hcode hseed c → Prop
  | .ret _ => False
  | .cd _ => False
  | _ => True

/-- The centre claim role. -/
def IsClaim {c : ReceiverContext code} : ReceiverRole hcode hseed c → Prop
  | .claim => True
  | _ => False

/-- The HEAD role: first Q6 column, first tile. -/
def IsHeadRole {c : ReceiverContext code} : ReceiverRole hcode hseed c → Prop
  | .q6 column index => column.val = 0 ∧ index.val = 0
  | _ => False

/-- The reset row after PROBE row `row`, if `row` is below the height. -/
def resetRolesAt (hcode : code.Valid) (hseed : code.seed.length = 1) (c : ReceiverContext code)
    (row : Fin (c.height+1)) : List (ReceiverRole hcode hseed c) :=
  if h : row.val < c.height then
    (List.finRange (c.resetMoves hcode hseed ⟨row.val,h⟩).length).map
      (fun i => .reset ⟨row.val,h⟩ i)
  else []

/-- `I(c)` in birth order: Q6 columns, CHAIN, PROBE/reset rows interleaved,
APEX, claim (`docs/r5-m4-proof.md` line 111). -/
def intakeRoles (hcode : code.Valid) (hseed : code.seed.length = 1) (c : ReceiverContext code) :
    List (ReceiverRole hcode hseed c) :=
  ((List.finRange c.original.bits.length).flatMap fun column =>
      (List.finRange (c.q6Moves column).length).map fun i => .q6 column i) ++
  (List.finRange c.chainMoves.length).map (fun i => .chain i) ++
  ((List.finRange (c.height+1)).flatMap fun row =>
      (List.finRange (c.probeMoves hcode hseed row).length).map (fun i => .probe row i) ++
        resetRolesAt hcode hseed c row) ++
  (List.finRange 55).map (fun i => .apex i) ++
  [.claim]

/-- The prescribed full-tile script of `I(c)`. -/
def intakeScript (hcode : code.Valid) (hseed : code.seed.length = 1) (c : ReceiverContext code) :
    List (Position 3 × TileType 3 (GluePort String)) :=
  (intakeRoles hcode hseed c).map ReceiverRole.move

/-- The common actual setting: a finite actual history with authenticated
ancestry and materials, an actual receiver context `c` with registered material,
neither a claim nor owner SELECT material of `c.receiver`, and `c.receiver`
undecoded. -/
def Setting (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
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
    ∀ (child : (SourceHistory.finite placements run).NonseedOccurrence)
      (c : ReceiverContext code) (role : ReceiverRole hcode hseed c),
      (ancestry.registration child).source = .receiver c role →
      ¬ClaimPresent ancestry c.receiver → ¬SelectPresent ancestry c.receiver →
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
          c.receiver = none →
      P st placements run raw ancestry c

/-- OPEN, static (CP3 §§3–7): every `I(c)` tile is an installed full tile. -/
def IntakeStock (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  Setting code hcode hseed fun _ _ _ _ _ c =>
    ∀ a ∈ intakeScript hcode hseed c, a.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock

/-- OPEN, static: one prescribed full tile per `I(c)` site (equal sites of
two entries, e.g. a shared LO occurrence, carry equal tiles). -/
def IntakeFunctional (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  Setting code hcode hseed fun _ _ _ _ _ c =>
    ∀ r ∈ intakeRoles hcode hseed c, ∀ r' ∈ intakeRoles hcode hseed c,
      r.move.1 = r'.move.1 → r.move.2 = r'.move.2

/-- OPEN, static: the claim is the only `I(c)` entry at the centre. -/
def ClaimSiteUnique (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  Setting code hcode hseed fun _ _ _ _ _ c =>
    ∀ r ∈ intakeRoles hcode hseed c,
      r.move.1 = (ReceiverRole.claim : ReceiverRole hcode hseed c).move.1 → IsClaim r

/-- OPEN, static (CP3 §§3–7 "every tile has an earlier prescribed positive
parent or the actual gate root"): every non-HEAD entry of `I(c)` has an earlier
entry at a face neighbour with a positive bond. -/
def IntakeParents (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  Setting code hcode hseed fun _ _ _ _ _ c =>
    ∀ i : Fin (intakeRoles hcode hseed c).length,
      IsHeadRole ((intakeRoles hcode hseed c).get i) ∨
      ∃ (e : Direction 3) (j : Fin (intakeRoles hcode hseed c).length), j.val < i.val ∧
        ((intakeRoles hcode hseed c).get j).move.1 =
          Position.translate e.step ((intakeRoles hcode hseed c).get i).move.1 ∧
        0 < bondStrength (simulator code hcode hseed).glue.interactionLaw
          ((intakeRoles hcode hseed c).get i).move.2 ((intakeRoles hcode hseed c).get j).move.2 e

/-- OPEN, static (§2.2 line 117, disjoint half-open quadrants): intake
material of another side of the same receiver, other than its claim, misses
every `I(c)` site. -/
def SidesDisjoint (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  Setting code hcode hseed fun _ placements run _ ancestry c =>
    ∀ (o' : (SourceHistory.finite placements run).NonseedOccurrence)
      (c' : ReceiverContext code) (r' : ReceiverRole hcode hseed c'),
      (ancestry.registration o').source = .receiver c' r' →
      c'.receiver = c.receiver → c'.side ≠ c.side → IsIntake r' → ¬IsClaim r' →
      ∀ r ∈ intakeRoles hcode hseed c, r.move.1 ≠ r'.move.1

/-- OPEN (§2.2 lines 113, 117: literal seed residue, nonseed interior): the
initial seed is vacant or exact on `I(c)` and vacant at the claim site. -/
def SeedIntake (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  Setting code hcode hseed fun _ _ _ _ _ c =>
    ∀ r ∈ intakeRoles hcode hseed c,
      (simulator code hcode hseed).seed r.move.1 = none ∨
        (¬IsClaim r ∧ (simulator code hcode hseed).seed r.move.1 = some r.move.2)

/-- OPEN (§2.2 line 117: deep intake sites exclude foreign exports; at the
shallow Q6/CHAIN interface notch localization identifies the same incoming edge
and exact raw word, and the same-word residue comparison excludes a conflicting
exporter): actual foreign outgoing material on an `I(c)` site is the prescribed
tile and not at the claim site. -/
def ForeignExportIntake (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  Setting code hcode hseed fun _ placements run _ ancestry c =>
    ∀ (o : (SourceHistory.finite placements run).NonseedOccurrence)
      (role : Tile.Construction.Passes.Out.OutgoingSource.Occurrence),
      (ancestry.registration o).source = .outgoing role → role.owner ≠ c.receiver →
      ∀ r ∈ intakeRoles hcode hseed c,
        ((SourceHistory.finite placements run).placement o).position = r.move.1 →
        ¬IsClaim r ∧ ((SourceHistory.finite placements run).placement o).tile = r.move.2

end

end Tile.Construction.Progress.CaseHeadNoClaim


