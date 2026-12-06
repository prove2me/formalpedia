-- Prove2me | Definitions.hex_f6.hex_87.Def_Tile_Construction_Invariant_FirstDecodeReduced_grp
-- name    : Tile_Construction_Invariant_FirstDecodeReduced_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T14:41:07.498985+00:00
-- url     : https://prove2.me/theorems/f6871267-5e51-5466-82ef-fdc84d22fb3d
-- title:
--   Invariant.FirstDecodeReduced and 6 more modules
-- statement:
--   Definition layer of 7 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Invariant.StationCell`, `Tile.Construction.Invariant.ParentPresent`, `Tile.Construction.Invariant.FirstDecodeChronology`, `Tile.Construction.Invariant.FirstDecodeLocal`, `Tile.Construction.Invariant.ReceiverInput`, `Tile.Construction.Invariant.SourceAncestry`, `Tile.Construction.Invariant.FirstDecodeReduced`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Invariant/StationCell.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Invariant/ParentPresent.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Invariant/FirstDecodeChronology.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Invariant/FirstDecodeLocal.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Invariant/ReceiverInput.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Invariant/SourceAncestry.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Invariant/FirstDecodeReduced.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_3e.hex_d7.Def_Tile_Blocks_BlockLocality
import Definitions.hex_db.hex_54.Def_Tile_Construction_Take_Decode_grp

-- source: Tile.Construction.Invariant.StationCell
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.StationCell

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

/-- The native commit cell of SELECT column `m`. -/
def commitCell (n m : Nat) : Position 3 :=
  Tile.Construction.Model.Repr.selectCommitRel (Tile.Construction.Model.Scale.wordLengthR5 n)
      (Tile.Construction.Model.Scale.radiusR5 n) m

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)

end Tile.Construction.Invariant.StationCell



end

-- source: Tile.Construction.Invariant.ParentPresent
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.ParentPresent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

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
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The finite past of a birth enables that very birth. -/
theorem past_canAttach (child : history.NonseedOccurrence) (past : history.FinitePast child) :
    (simulator code hcode hseed).CanAttach past.state (history.placement child).position
      (history.placement child).tile := by
  obtain ⟨state, prun⟩ := past
  cases history with
  | finite placements run =>
    change Fin placements.length at child
    obtain ⟨middle, h1, h2⟩ := run.splitAt (simulator code hcode hseed) child.val
      (Nat.le_of_lt child.isLt)
    have hst : state = middle := prun.final_unique (simulator code hcode hseed) h1
    subst hst
    rw [List.drop_eq_getElem_cons child.isLt] at h2
    cases h2 with
    | cons enabled _ => exact enabled
  | omega source trace finish_eq =>
    change Nat at child
    have hst : state = source.state child :=
      prun.final_unique (simulator code hcode hseed) (trace.prefixRun child)
    subst hst
    exact trace.enabled child

/-- The finite past of a birth is a substate of the final assembly. -/
theorem past_sub (child : history.NonseedOccurrence) (past : history.FinitePast child) :
    Configuration.IsSubconfiguration past.state.1 finish.1 := by
  obtain ⟨state, prun⟩ := past
  cases history with
  | finite placements run =>
    change Fin placements.length at child
    obtain ⟨middle, h1, h2⟩ := run.splitAt (simulator code hcode hseed) child.val
      (Nat.le_of_lt child.isLt)
    have hst : state = middle := prun.final_unique (simulator code hcode hseed) h1
    subst hst
    exact h2.isSubconfiguration (simulator code hcode hseed)
  | omega source trace finish_eq =>
    change Nat at child
    have hst : state = source.state child :=
      prun.final_unique (simulator code hcode hseed) (trace.prefixRun child)
    subst hst
    intro p t h
    have := source.stage_le_limitRaw (simulator code hcode hseed) child p t h
    rw [← finish_eq]
    simpa only [System.OmegaSequence.limitState_val] using this

variable (htemp : code.temperature = 1)

include htemp

omit htemp in
/-- The parent relation of the raw skeleton, as a relation on occurrences. -/
def ParentOf (raw : RawSkeleton history) (parent child : history.NonseedOccurrence) : Prop :=
  (raw.parent child).atom.ref = .birth (history.rank parent)

end

end Tile.Construction.Invariant.ParentPresent



end

-- source: Tile.Construction.Invariant.FirstDecodeChronology
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.FirstDecodeChronology

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Native.CommitLegal

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

/-- **(C) The native seed has no prime TAKE tile.** -/
def SeedNoTakePrime (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (p : Position 3) (τ : TileType 3 (GluePort String)) (d : Fin 4) (k : Nat),
    (simulator code hcode hseed).seed p = some τ →
    ¬ Tile.Construction.Take.Prime.TakePrime (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k τ

/-- **Residual for lane (A):** the receiver's normalized SELECT word reads `0` at every
advertised site bit. -/
def SiteBitsZero {code : CanonicalTargetCode 2} (context : ReceiverContext code) : Prop :=
  ∀ j, j < Tile.Construction.Select.Sites.siteCount code.tiles.length →
    ∀ h : Tile.Construction.Select.Sites.siteBit code.tiles.length
        (Tile.Construction.Model.Scale.widths code.tiles.length).1 j <
        context.selectWord.bits.length,
      context.selectWord.bits[Tile.Construction.Select.Sites.siteBit code.tiles.length
        (Tile.Construction.Model.Scale.widths code.tiles.length).1 j]'h = false

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

end Tile.Construction.Invariant.FirstDecodeChronology



end

-- source: Tile.Construction.Invariant.FirstDecodeLocal
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.FirstDecodeLocal

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Native.CommitLegal

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

/-- **(C) TAKE classification.**  In every authenticated history, a nonseed occurrence whose
tile is a prime TAKE tile of decoder side `d` is registered as an even SELECT station on the
installed side `sideIdx d` whose current row is the semantic TAKE. -/
def TakeClassification (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) (child : history.NonseedOccurrence)
    (d : Fin 4) (k : Nat),
    Tile.Construction.Take.Prime.TakePrime (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k
        (history.placement child).tile →
    ∃ (role : SelectStationRole)
        (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice ∧
      role.IsTake ∧ role.odd = false ∧ role.side = Tile.Construction.Seed.MacroSeedLane.sideIdx d

/-- **(C) No seed-centre birth.**  No nonseed occurrence of an authenticated history carries
a tile that the prime decoder's seed table classifies. -/
def NoSeedCentreBirth (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}
    (_ancestry : AuthenticatedAncestry raw) (child : history.NonseedOccurrence),
    (Tile.Construction.Take.PrimeLayout.primeDecodeTables code hcode hseed).seedOf
        (history.placement child).tile =
      none

section Generic

variable {SL : Type} [DecidableEq SL] {scale : ℕ+} {Side : Type}
  {code : CanonicalTargetCode 2} (hcode : code.Valid)
  (S : System 3 SL)
  (L : CommitLayout (Blocks.Offset 3 scale) (TileType 3 (GluePort SL)) Side
    (TileType 2 (GluePort code.Label)))

/-- The event places no seed-classified tile at the centre offset of its block. -/
def SeedCentreFresh {before after : S.State} (event : S.OneStepEvent before after) : Prop :=
  Blocks.offset scale event.position = L.center → L.seedOf event.tile = none

/-- `TakeLast` at the one state `st`. -/
def TakeLastAt (st : S.State) : Prop :=
  ∀ (b : Position 3) (d : Side) (k : ℕ) (τ : TileType 3 (GluePort SL)),
    k < L.entryCount d →
    Blocks.extract scale st.1 b (L.station d k) = some τ → L.IsTake d k τ →
      (∃ σ, Blocks.extract scale st.1 b L.center = some σ) ∧
      ∀ σ, Blocks.extract scale st.1 b L.center = some σ → L.sideOf σ = some d →
        (∀ j < k, ∃ ρ, Blocks.extract scale st.1 b (L.station d j) = some ρ) ∧
        EntryReady L d k (Blocks.extract scale st.1 b)

/-- `TakeLastPositional` at the one state `st`. -/
def TakeLastPositionalAt (st : S.State) : Prop :=
  ∀ (b : Position 3) (d : Side) (k : ℕ) (τ : TileType 3 (GluePort SL)),
    k < L.entryCount d →
    Blocks.extract scale st.1 b (L.station d k) = some τ → L.IsTake d k τ →
      (∃ σ, Blocks.extract scale st.1 b L.center = some σ) ∧
      ∀ σ, Blocks.extract scale st.1 b L.center = some σ → L.sideOf σ = some d →
        ∀ j < k, ∃ ρ, Blocks.extract scale st.1 b (L.station d j) = some ρ

/-- `TakeAuthenticated` at the one event `event`. -/
def TakeAuthAt (slice : Blocks.SliceEmbedding 2 3) {before after : S.State}
    (event : S.OneStepEvent before after) : Prop :=
  ∀ (q : Position 2) (d : Side) (k : ℕ) (t : TileType 2 (GluePort code.Label)),
    Tile.Blocks.ownerBlock scale event = slice.embed q →
    SelectBirth L (Blocks.extract scale before.1 (slice.embed q))
      (Blocks.offset scale event.position) event.tile d k →
    L.entry d k (Blocks.extract scale before.1 (slice.embed q)) = some t →
      ∃ (e : Direction 2) (u : TileType 2 (GluePort code.Label)),
        (L.toRepresentation (targetDim := 2)).represented slice before.1
          (Position.translate e.step q) = some u ∧
          t ∈ Tile.Construction.Encoding.SideEncoder.bindingSet code hcode u e

end Generic

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

/-- The prime positional layout L′ of S*. -/
noncomputable abbrev layoutStar := Tile.Construction.Platform.Construction.layout code hcode hseed 0
    []

end Tile.Construction.Invariant.FirstDecodeLocal



end

-- source: Tile.Construction.Invariant.ReceiverInput
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.ReceiverInput

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence SourcePiece RunContext RunKind WordVersion NativeFrame Engine HandoffTarget)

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

theorem tdn_bitRun (j : Tile.Construction.Passes.Tdn.Core.Pass) :
    ∀ w : List Bool,
      Tile.Construction.Passes.Out.OutgoingSource.bitRun (Engine.delta (.tdn j))
          (Engine.initial (.tdn j)) w =
        (w, Engine.initial (.tdn j))
  | [] => rfl
  | b :: w => by
      have h := tdn_bitRun j w
      simp only [Engine.initial] at h ⊢
      simp only [Tile.Construction.Passes.Out.OutgoingSource.bitRun, Engine.delta, h]

/-- A TDN pass writes exactly the bits it reads. -/
theorem tdn_output (j : Tile.Construction.Passes.Tdn.Core.Pass) (w : List Bool) :
    Engine.output (.tdn j) w = w := by
  unfold Engine.output
  rw [tdn_bitRun j w]

/-- **Only TDN.12 hands a word to Q6**, and that word has the TDN word's bits. -/
theorem handoff_q6 {piece : SourcePiece} {frame : NativeFrame} {word : WordVersion}
    {parity : Bool} {frame' : NativeFrame}
    (h : piece.handoff frame = some (.q6 word parity frame')) :
    ∃ (w : WordVersion) (pass : Fin 12) (p : Bool),
      piece = .tdnRoute w pass p ∧ word.bits = w.bits := by
  cases piece with
  | tdnRoute w pass p =>
      refine ⟨w, pass, p, rfl, ?_⟩
      simp only [SourcePiece.handoff] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, HandoffTarget.q6.injEq] at h
        rw [← h.1]
        simp only [WordVersion.write, SourcePiece.output, tdn_output]
  | travelRoute w p mode key live =>
      simp only [SourcePiece.handoff, Tile.Construction.Passes.Out.OutgoingSource.travelReceiver]
          at h
      split at h <;> simp at h
  | delayNew run deposit =>
      simp only [SourcePiece.handoff] at h
      split at h <;> simp at h
  | tdmRoute w pass mode p =>
      simp only [SourcePiece.handoff] at h
      split at h <;> simp at h
  | copy w p pass mode =>
      simp only [SourcePiece.handoff] at h
      split at h <;> simp at h
  | _ => simp [SourcePiece.handoff] at h

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- The conclusion of `tdn_from_travel`: an actual strictly earlier registered TRAVEL
route occurrence, handing off to TDN, wrote exactly these bits. -/
def TravelOrigin (ancestry : AuthenticatedAncestry raw) (child : history.NonseedOccurrence)
    (bits : List Bool) : Prop :=
  ∃ (origin : history.NonseedOccurrence) (tr : Occurrence) (w : WordVersion)
    (par : Tile.Construction.Passes.Delay.Control.Parity)
        (mode : Tile.Construction.Travel.TrvKey.Mode)
    (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) w.bits) = some (.live key)),
    history.rank origin < history.rank child ∧
    (ancestry.registration origin).source = .outgoing tr ∧
    tr.source = .travelRoute w par mode key live ∧
    (∃ pass, Tile.Construction.Travel.TrvKey.receiver key = .tdn pass) ∧
    bits = Engine.output (.travel mode) w.bits

/-- A receiver context anchored at an exposed native seed branch: its original word,
receiving block and incoming side are those of that literal seed branch. -/
def SeedAnchored (context : ReceiverContext code) : Prop :=
  ∃ anchor : SeedQ6Anchor code hcode hseed,
    context.original = seedQ6Word code hcode hseed anchor.branch ∧
    context.receiver = seedQ6Receiver code hseed anchor.branch ∧
    context.side = Tile.Construction.Model.ServiceInstallLayout.opp
        (Tile.Construction.Seed.MacroSeedLane.sideIdx anchor.branch)

end

end Tile.Construction.Invariant.ReceiverInput



end

-- source: Tile.Construction.Invariant.SourceAncestry
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.SourceAncestry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent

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
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- The raw-ancestor relation. -/
abbrev Anc (raw : RawSkeleton history) := Relation.ReflTransGen (ParentOf raw)

/-- A raw parent is strictly earlier. -/
theorem parentOf_rank_lt {parent child : history.NonseedOccurrence}
    (h : ParentOf raw parent child) : history.rank parent < history.rank child := by
  have hearly := (raw.parent child).atom.earlier
  unfold ParentOf at h
  rw [h] at hearly
  exact hearly

/-- Receiver roles from the claim onwards: the claim, RET and C′/D′. -/
def AfterClaim {context : ReceiverContext code} : ReceiverRole hcode hseed context → Prop
  | .claim => True
  | .ret _ => True
  | .cd _ => True
  | _ => False

/-- **Every registered claim, RET or C′/D′ occurrence of a receiver has a registered claim
of the same receiver among its raw ancestors.** -/
theorem claim_ancestor (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (context : ReceiverContext code)
      (role : ReceiverRole hcode hseed context),
      (ancestry.registration child).source = .receiver context role → AfterClaim role →
      ∃ anc, Anc raw anc child ∧ (ancestry.registration anc).source = .receiver context .claim := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro context role hsrc hrole
  have step : ∀ r : ReceiverRole hcode hseed context,
      (ancestry.registration child).source = .receiver context r → r ≠ .claim → AfterClaim r →
      ∃ anc, Anc raw anc child ∧
        (ancestry.registration anc).source = .receiver context .claim := by
    intro r hr hne hrr
    rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
    · rw [hr] at hinit
      cases r with
      | q6 _ _ => exact hrr.elim
      | _ => simp only [AuthSource.Initial] at hinit
    · have hpc : ParentOf raw parent child := href
      have hlt := parentOf_rank_lt hpc
      rw [hr] at hedge
      generalize hps : (ancestry.registration parent).source = ps at hedge
      cases hedge with
      | receiver _ before _ edge =>
          have hb : AfterClaim before := by
            cases edge <;> first | exact trivial | exact (hne rfl).elim | exact hrr.elim
          rw [← hn] at ih
          obtain ⟨anc, hanc, hreg⟩ := ih _ hlt parent rfl context before hps hb
          exact ⟨anc, hanc.tail hpc, hreg⟩
      | outgoingReceiver => exact hrr.elim
  cases role with
  | claim => exact ⟨child, .refl, hsrc⟩
  | ret i => exact step _ hsrc (by simp) trivial
  | cd j => exact step _ hsrc (by simp) trivial
  | _ => exact hrole.elim

end

end Tile.Construction.Invariant.SourceAncestry



end

-- source: Tile.Construction.Invariant.FirstDecodeReduced
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.FirstDecodeReduced

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ReceiverInput Tile.Construction.Take.Auth

open Tile.Construction.Passes.Cbp.Adm0

/-- **The single remaining residual of `first_decode_legality`** (lane A, TRAVEL source):
the `hTravel` premise of `Tile.Construction.Take.Auth.first_decode_of_residuals`, at every event,
BEFORE state and authenticated AFTER history of the field. -/
def TravelSourceEncoded (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ {before after : (simulator code hcode hseed).State},
    (simulator code hcode hseed).OneStepEvent before after →
    (simulator code hcode hseed).Producible before →
    ∀ (history : SourceHistory code hcode hseed after)
      (raw : RawSkeleton history) (ancestry : AuthenticatedAncestry raw),
      SourceMaterial.AuthenticatedMaterials ancestry →
      ∀ (src : history.NonseedOccurrence) (context : ReceiverContext code)
        (index : Fin (context.cdMoves hcode hseed).length),
        (ancestry.registration src).source = .receiver context (.cd index) →
        TravelOrigin ancestry src context.original.bits →
        SourceEncoded code hcode hseed before context

end Tile.Construction.Invariant.FirstDecodeReduced



end


