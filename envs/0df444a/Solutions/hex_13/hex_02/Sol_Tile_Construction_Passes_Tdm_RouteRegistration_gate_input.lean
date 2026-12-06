-- Prove2me | solution 1 for Tile.Construction.Passes.Tdm.RouteRegistration.gate_input
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:01:42.169111+00:00
-- url     : https://prove2.me/submissions/3725b632-d0d7-438f-b8a5-cdb59d19c833

import Definitions.hex_a1.hex_e0.Def_Tile_Checker_RouteTransport
import Definitions.hex_c1.hex_50.Def_Tile_Construction_Passes_Tdm_RouteRegistration
import Theorems.hex_8f.hex_c5.Thm_Tile_Construction_Passes_Tdm_RouteDir_spellTM_inj
import Theorems.hex_29.hex_92.Thm_Tile_Construction_Passes_Tdn_RouteOrient_inLab_shallow

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.ATAM.Advance
section

namespace Tile

namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- Stepping back along the opposite direction returns to where you were. -/
@[simp]
theorem nbr_nbr_opposite (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e) e.opposite = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile



end

-- source: Tile.ATAM.Frontier
section

namespace Tile

namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

variable [DecidableEq (Geometry.Position d)]

omit [DecidableEq (Geometry.Position d)] in
theorem mem_incomingTiles {S : System d Label} {u t : TileType d (GluePort Label)}
    {e : Geometry.Direction d} :
    t ∈ incomingTiles S u e ↔
      t ∈ S.tileSet ∧ 0 < S.glue.interactionLaw.strength (t e.opposite) (u e) := by
  simp [incomingTiles]

variable [DecidableEq (TileType d (GluePort Label))]

end ATAM

end Tile



end

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

open Tile.Checker.FiniteSeed

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

@[simp]
theorem mem_expectedPortEntries_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (direction : Geometry.Direction d) (port : GluePort Label)
    (tile : PhysicalTile (d := d) (Label := Label)) :
    ((direction, port), tile) ∈ expectedPortEntries tileSet ↔
      tile ∈ tileSet ∧ tile direction = port := by
  simp [expectedPortEntries, and_comm]

/-- A checked lookup is exactly the physical inventory fibre at that face
direction and port value. -/
theorem mem_lookup_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (hcheck : index.checkB tileSet = true)
    (key : PortKey (d := d) (Label := Label))
    (tile : PhysicalTile (d := d) (Label := Label)) :
    tile ∈ index.lookup key ↔
      tile ∈ tileSet ∧ tile key.1 = key.2 := by
  have htable : index.proposedEntries = expectedPortEntries tileSet :=
    of_decide_eq_true hcheck
  constructor
  · intro htile
    by_cases hkey : key ∈ index.keys
    · have hfiber : tile ∈ index.fiber key := by
        simpa [lookup, hkey] using htile
      have hentry : (key, tile) ∈ index.proposedEntries := by
        apply Finset.mem_biUnion.mpr
        refine ⟨key, hkey, ?_⟩
        exact Finset.mem_image.mpr ⟨tile, hfiber, rfl⟩
      rw [htable] at hentry
      exact (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mp hentry
    · simp [lookup, hkey] at htile
  · intro hphysical
    have hentry : (key, tile) ∈ expectedPortEntries tileSet :=
      (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mpr hphysical
    rw [← htable] at hentry
    rcases Finset.mem_biUnion.mp hentry with ⟨key', hkey', himage⟩
    rcases Finset.mem_image.mp himage with ⟨tile', htile', heq⟩
    have hkeyEq : key' = key := congrArg Prod.fst heq
    have htileEq : tile' = tile := congrArg Prod.snd heq
    subst key'
    subst tile'
    simpa [lookup, hkey'] using htile'

end PortIndex

/-- The one-time port-index check identifies the fast receiver query with the
repository's full-inventory `incomingTiles` semantics. -/
theorem indexedIncoming_eq_incomingTiles
    (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (producer : PhysicalTile (d := d) (Label := Label))
    (out : Geometry.Direction d) :
    indexedIncoming S index producer out = incomingTiles S producer out := by
  ext candidate
  simp only [mem_incomingTiles]
  cases hport : producer out with
  | none =>
      simp [indexedIncoming, hport, GluePhysics.interactionLaw,
        GluePhysics.bond]
  | some label =>
      by_cases hpositive : 0 < S.glue.strength label
      · simp [indexedIncoming, hport, hpositive,
          PortIndex.mem_lookup_iff index S.tileSet hindex,
          GluePhysics.interactionLaw, GluePhysics.bond_pos_iff]
      · simp [indexedIncoming, hport, hpositive,
          GluePhysics.interactionLaw, GluePhysics.bond_pos_iff]

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

@[simp] theorem replay_nil (snapshot : KernelSnapshot d Label) :
    replay snapshot [] = snapshot := rfl

@[simp] theorem replay_cons (snapshot : KernelSnapshot d Label)
    (row : SingletonRow d Label) (rest : List (SingletonRow d Label)) :
    replay snapshot (row :: rest) = replay (advance snapshot row) rest := rfl

end KernelSnapshot

@[simp]
theorem mem_directions (direction : Geometry.Direction d) :
    direction ∈ directions d := by
  rcases direction with ⟨axis, sign⟩
  cases sign <;> simp [directions]

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Checker.RouteTransport
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The canonical index passes the inventory check of its own stock. -/
theorem canonicalIndex_checkB (T : Finset (PhysicalTile d Label)) :
    (canonicalIndex T).checkB T = true := by
  unfold PortIndex.checkB
  apply decide_eq_true
  ext ⟨k, t⟩
  simp only [PortIndex.proposedEntries, canonicalIndex, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨k', -, t', ⟨⟨k'', t''⟩, ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨k, ⟨(k, t), hmem, rfl⟩, t, ⟨(k, t), ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩

variable {Label' : Type*} [DecidableEq Label']

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Family.Frames
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace FrameAction

variable {Label : Type}

/-- On a frame-0 tile the standard rotation is the side tile: turned by `ρ^k`, every
label tagged `k` (`PassDriverReturnSides.sideTile`). -/
theorem standard_rotateTile_tag0 (Label₀ : Type) (k : Fin 4) (t : PhysicalTile 3 Label₀) :
    (standard Label₀).rotateTile k (GlueLift.liftTile (tag0 Label₀) t) =
      GlueLift.liftTile (fun l => (l, k))
        (Tile.ATAM.rotateTile (Tile.Construction.Native.QT.rhoPow k.val) t) := by
  have h0 : ∀ j : Fin 4, (0 : Fin 4) + j = j := by decide
  funext d
  simp only [rotateTile_apply, standard_rotDir_symm_apply, standard_rotLabel,
    GlueLift.liftTile_apply, Tile.ATAM.rotateTile, Option.map_map]
  congr 1
  funext l
  simp [tagAdd, tag0, h0]

end FrameAction

namespace Family

variable {Label : Type} [DecidableEq Label]

end Family

end Tile.Construction.Family



end

-- source: Tile.Construction.Frames.Frozen
section

set_option autoImplicit false

namespace Tile.Construction.Frames.Frozen

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem tile_injective (j : Fin 4) : Function.Injective (tile j) := by
  intro s t h
  funext d
  have hd := congrFun h ((Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow j.val)) d)
  simp only [tile, Equiv.symm_apply_apply] at hd
  exact Option.map_injective (label_injective j) hd

end Tile.Construction.Frames.Frozen



end

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem P_injective : Function.Injective P := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [P] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- Neighbours are unit steps. -/
theorem nbr_P (c : Pt) (d : Direction 3) : nbr (P c) d = P (mv c d) := by
  obtain ⟨a, s⟩ := d
  funext i
  simp only [nbr, Position.translate, Direction.step, P, mv, dv]
  fin_cases a <;> cases s <;> fin_cases i <;>
    simp [AxisSign.coefficient, add_comm]

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

theorem GoodRoute.mono {B B' : Finset (Position 3)} (hB : B ⊆ B') :
    ∀ (pred : Position 3) (ms : List (PhysicalMove 3 L)),
      GoodRoute S B pred ms → GoodRoute S B' pred ms
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | _, a :: b :: rest, ⟨⟨out, h1, h2, h3⟩, hr⟩ =>
    ⟨⟨out, h1, h2, fun e he => (h3 e he).imp_right (Or.imp_left (fun h => hB h))⟩,
      GoodRoute.mono hB a.1 (b :: rest) hr⟩

/-- **Good routes glue at a shared move**: a good route ending in `b`, and a
good route starting at `b` behind the last cell of the first, form one. -/
theorem GoodRoute.append {B : Finset (Position 3)} :
    ∀ (A : List (PhysicalMove 3 L)) (pred q : Position 3) (b : PhysicalMove 3 L)
      (C : List (PhysicalMove 3 L)),
      GoodRoute S B pred (A ++ [b]) → GoodRoute S B q (b :: C) →
      (A = [] → q = pred) → (∀ A0 x, A = A0 ++ [x] → q = x.1) →
      GoodRoute S B pred (A ++ b :: C)
  | [], _, q, b, C, _, h2, hq, _ => by
    rw [hq rfl] at h2; exact h2
  | [a], _, q, b, C, h1, h2, _, hl => by
    have hq := hl [] a rfl
    subst hq
    exact ⟨h1.1, h2⟩
  | a :: a' :: A, pred, q, b, C, h1, h2, _, hl => by
    refine ⟨h1.1, ?_⟩
    have := GoodRoute.append (a' :: A) a.1 q b C h1.2 h2 (by simp) (by
      intro A0 x hA
      exact hl (a :: A0) x (by rw [hA]; rfl))
    exact this

/-- **A good route is a checked route**: with the predecessor and the blockers
occupied, the route cells distinct and vacant of the occupied set, a good
route satisfies `RouteOK` for the canonical index (every other face of a
placed tile looks at an occupied cell or admits nothing). -/
theorem routeOK_of_good {B : Finset (Position 3)} :
    ∀ (ms : List (PhysicalMove 3 L)) (pred : Position 3) (occ : Finset (Position 3)),
      GoodRoute S B pred ms → pred ∈ occ → B ⊆ occ → (ms.map Prod.fst).Nodup →
      (∀ m ∈ ms, m.1 ∉ occ) → RouteOK S (canonicalIndex S.tileSet) occ ms
  | [], _, _, _, _, _, _, _ => trivial
  | [_], _, _, _, _, _, _, _ => trivial
  | a :: b :: rest, pred, occ, ⟨⟨out, h1, h2, h3⟩, hr⟩, hpred, hB, hnd, hvac => by
    have hidx := indexedIncoming_eq_incomingTiles S (canonicalIndex S.tileSet)
      (canonicalIndex_checkB S.tileSet)
    refine ⟨⟨out, h1, hvac b (by simp), by rw [hidx]; exact h2, fun e he => ?_⟩, ?_⟩
    · rcases h3 e he with h | h | h
      · exact Or.inl (h ▸ hpred)
      · exact Or.inl (hB h)
      · exact Or.inr (by rw [hidx]; exact h)
    · have hnd' := List.nodup_cons.mp hnd
      refine routeOK_of_good (b :: rest) a.1 (insert a.1 occ) hr (Finset.mem_insert_self _ _)
        (hB.trans (Finset.subset_insert _ _)) hnd'.2 ?_
      intro m hm hmem
      rcases Finset.mem_insert.mp hmem with h | h
      · exact hnd'.1 (h ▸ List.mem_map_of_mem hm)
      · exact hvac m (List.mem_cons_of_mem _ hm) h

end Good

theorem mv_add (c s : Pt) (d : Direction 3) : mv (c + s) d = mv c d + s := by
  simp only [mv]; abel

theorem blk_sub {s : Pt} {Bl : List Pt} {B : Finset (Position 3)}
    (h : ∀ c ∈ Bl, P (c + s) ∈ B) : blk s Bl ⊆ B := by
  intro q hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  exact h c hc

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Lift.Lift1J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P P_injective nbr_P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute routeOK_of_good)

section Route

variable {L' : Type} [DecidableEq L']

end Route

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

theorem relabel_relabel {α β γ : Type} (g : β → γ) (h : α → β) (t : PhysicalTile 3 α) :
    relabel g (relabel h t) = relabel (g ∘ h) t := by
  funext e
  simp [relabel, Option.map_map]

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

end SourcePass

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

end Seam

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Intake.DeliveryLinkTypes
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryLinks

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

theorem place_step (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    f.place (Position.translate e.step p) =
      Position.translate (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).step (f.place p) := by
  unfold NativeFrame.place
  rw [QuarterTurn.rotate_step]
  show f.origin + ((QuarterTurn.rotateDirection _ e).step + _) =
    (QuarterTurn.rotateDirection _ e).step + (f.origin + _)
  exact add_left_comm _ _ _

end Tile.Construction.Intake.DeliveryLinks



end

-- source: Tile.Construction.Passes.Fup.Links
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin columnOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fupTile fupMoves)

open Tile.Construction.Passes.Fup.PieceGenerated (Entry Cell cellPos decodeEntry inventoryTileAt rawRouteCheck)

section Root

variable (root : Root)

theorem origin_pos {Lb : Type} [DecidableEq Lb] {D : Tile.Construction.Passes.Driver.Driver 3 Lb}
    {s : ℤ}
    (h : D.shift = pos s 0 0) (k : ℕ) : D.origin k = pos ((k : ℤ) * s) 0 0 := by
  funext a
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply, h]
  fin_cases a <;> simp [pos]

theorem stationOrigin_pos {Lb : Type} [DecidableEq Lb]
    {D : Tile.Construction.Passes.Driver.Driver 3 Lb}
    (h : D.shift = pos (-32) 0 0) {L c : ℕ} (hc : c < L) :
    stationOrigin D L c = pos (32 * (c : ℤ)) 0 0 := by
  unfold stationOrigin
  rw [origin_pos h, origin_pos h]
  funext a
  fin_cases a <;> simp [pos, Position.translate_apply] <;> omega

theorem columnOrigin_eq {L c : ℕ} (hc : c < L) : columnOrigin L c = pos (32 * (c : ℤ)) 0 0 :=
  stationOrigin_pos rfl hc

end Root

end Tile.Construction.Passes.Fup.Links



end

-- source: Tile.Construction.Passes.Lift.PaintChain
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

/-- The prefix of a chain is a chain. -/
theorem BondChain.of_append_left (ys : List SMove) :
    ∀ xs : List SMove, BondChain (xs ++ ys) → BondChain xs
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => ⟨h.1, BondChain.of_append_left ys (b :: rest) h.2⟩

end Tile.Construction.Passes.Lift.PaintChain

namespace Tile.Construction.Passes.Lift.PaintChain.MoveMap

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

variable {L : Type} [DecidableEq L] {G : GluePhysics L}

/-- A positive bond of the source glue between adjacent moves is carried. -/
theorem bonds (F : MoveMap G) (a b : PhysicalMove 3 L) (e : Direction 3)
    (hpos : nbr a.1 e = b.1) (hb : 0 < bondStrength G.interactionLaw a.2 b.2 e) :
    Bonds (F.apply a) (F.apply b) :=
  ⟨F.dir e, by rw [apply_fst, apply_fst, ← F.nbr_eq, hpos], F.bond_pos a.2 b.2 e hb⟩

end Tile.Construction.Passes.Lift.PaintChain.MoveMap

namespace Tile.Construction.Passes.Lift.PaintChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

end Good

end Tile.Construction.Passes.Lift.PaintChain



end

-- source: Tile.Construction.Passes.Delay.DepositProbeTailBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem frozen_eq_frame (s : String) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label j s = Tile.Construction.Labels.SourceSpell.frame s j :=
        rfl

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



end

-- source: Tile.Construction.Passes.Lift.PaintLiftRaw
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftRaw

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves setFace)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN)

open Tile.Construction.Passes.Out.BtermLiftJ (P dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel relabelMove relabel_relabel tx)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR MoveR spellWR baseR spellR txR TR LoR WR HR routeR tailPieceR tailForkTileR lowerPieceR westPieceR westTileR middleForkTileR headPieceR TB LoB WB HB Low)

open Tile.Construction.Passes.Lift.PaintChain

noncomputable section

/-- **The five raw blocks are clean** (no shear or missing label), kernel-checked. -/
theorem clean_blocks :
    TBr.all (fun m => cleanTile m.2) = true ∧ (LoBr true).all (fun m => cleanTile m.2) = true ∧
    (LoBr false).all (fun m => cleanTile m.2) = true ∧ WR.all (fun m => cleanTile m.2) = true ∧
    headPieceR.all (fun m => cleanTile m.2) = true := by
  decide

/-- **The launch label occurs only on the head's last tile, on `+z`**, kernel-checked. -/
theorem launch_blocks :
    TBr.all (fun m => noLaunch m.2) = true ∧ (LoBr true).all (fun m => noLaunch m.2) = true ∧
    (LoBr false).all (fun m => noLaunch m.2) = true ∧ WR.all (fun m => noLaunch m.2) = true ∧
    headPieceR.dropLast.all (fun m => noLaunch m.2) = true ∧
    headPieceR.getLast?.all (fun m => launchZp m.2) = true := by
  decide

theorem headPieceR_ne : headPieceR ≠ [] := by
  intro h
  have : headPieceR.length = 0 := by rw [h]; rfl
  exact absurd this (by decide)

theorem last_launchZp : launchZp (headPieceR.getLast headPieceR_ne).2 = true := by
  have h := launch_blocks.2.2.2.2.2
  rw [List.getLast?_eq_some_getLast headPieceR_ne, Option.all_some] at h
  exact h

end

end Tile.Construction.Passes.Lift.PaintLiftRaw



end

-- source: Tile.Construction.Passes.Tdn.RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Pt relabel relabelMove)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR serialPieceR tailPieceR tailForkTileR lowerPieceR westTileR westPieceR middleForkTileR headPieceR MoveR setFaceR)

section Shear

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P P_injective nbr_P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

/-- The face grammar, kernel-checked on the five fixed blocks. -/
theorem facesOK_true : facesOK = true := by decide +kernel

/-- The block route checks, kernel-checked on the five fixed blocks. -/
theorem routeOK_true : routeOK = true := by decide +kernel

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

theorem routeSys_tileSet : routeSys.tileSet = stockR := rfl

theorem bondR_pos_iff (a : GluePort GR) (g : GR) :
    0 < routeSys.glue.interactionLaw.strength a (some g) ↔ a = some g := by
  cases a with
  | none => simp [routeSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw]
  | some a =>
    by_cases h : a = g
    · subst h
      simp [routeSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, refPhR]
    · simp [routeSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, h]

theorem recvR_blank (t : PhysicalTile 3 GR) (d : Direction 3) (ht : t d = none) :
    incomingTiles routeSys t d = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun u _ hb => ?_
  have hb' : 0 < routeSys.glue.bond (u d.opposite) (t d) := hb
  rw [ht] at hb'
  simp at hb'

theorem headE_mem {L : List EntR} (h : ∀ x ∈ L, x ∈ allE) : headE L ∈ allE := by
  cases L with
  | nil => exact luE_mem
  | cons x L => exact h x (by simp)

theorem faceOKR_sound {en : EntR} {nx : List EntR} (hnx : ∀ n ∈ nx, n ∈ allE) {e : Direction 3}
    (h : faceOKR en nx e = true) : FaceR en e := by
  unfold faceOKR at h
  cases ht : en.t e with
  | none => exact Or.inl ht
  | some l =>
    rw [ht] at h
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨n, hn, h1, h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨n, hnx n hn, h1, by rw [ht, h2]⟩)

theorem facesCk_sound {last : List EntR} (hl : ∀ n ∈ last, n ∈ allE) :
    ∀ L : List EntR, (∀ x ∈ L, x ∈ allE) → facesCk last L = true →
      ∀ en ∈ L, (en.t en.ind).isSome ∧ ∀ e, FaceR en e
  | [], _, _ => by simp
  | [en], _, h => by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [facesCk, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨h.1, fun e => faceOKR_sound hl (h.2 e (mem_dirs e))⟩
  | en :: en' :: rest, hsub, h => by
    simp only [facesCk, Bool.and_eq_true, List.all_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h.1.1, fun e => faceOKR_sound (by simpa using hsub en' (by simp))
        (h.1.2 e (mem_dirs e))⟩
    · exact facesCk_sound hl (en' :: rest) (fun y hy => hsub y (List.mem_cons_of_mem _ hy))
        h.2 x hx

theorem sub_allE : (∀ x ∈ eT, x ∈ allE) ∧ (∀ x ∈ eLo true, x ∈ allE) ∧
    (∀ x ∈ eLo false, x ∈ allE) ∧ (∀ x ∈ eW, x ∈ allE) ∧ (∀ x ∈ eH, x ∈ allE) := by
  simp only [allE, List.mem_append, List.mem_singleton]
  exact ⟨fun x h => by simp [h], fun x h => by simp [h], fun x h => by simp [h],
    fun x h => by simp [h], fun x h => by simp [h]⟩

/-- **The route face grammar**: every entry has a non-blank receiving face and
every face is blank, receiving, or producing towards a receiving face. -/
theorem faces_all : ∀ en ∈ allE, (en.t en.ind).isSome ∧ ∀ e, FaceR en e := by
  have h := facesOK_true
  simp only [facesOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩ := h
  obtain ⟨sT, sLt, sLf, sW, sH⟩ := sub_allE
  intro en hen
  simp only [allE, List.mem_append, List.mem_singleton] at hen
  rcases hen with ((((hen | hen) | hen) | hen) | hen) | rfl
  · exact facesCk_sound (by simp [headE_mem sLt, headE_mem sH]) eT sT h1 en hen
  · exact facesCk_sound (by simp [headE_mem sW]) _ sLt h2 en hen
  · exact facesCk_sound (by simp [headE_mem sW]) _ sLf h3 en hen
  · exact facesCk_sound (by simp [headE_mem sLf, headE_mem sH]) eW sW h4 en hen
  · exact facesCk_sound (by simp [luE_mem]) eH sH h5 en hen
  · exact facesCk_sound (by simp) [luE] (by simp [luE_mem]) h6 luE (by simp)

theorem nodup_all : (allE.map inLabR).Nodup := by
  have h := facesOK_true
  simp only [facesOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem inFaceR (en : EntR) (h : (en.t en.ind).isSome = true) :
    en.t en.ind = some (inLabR en) := by
  unfold inLabR
  cases ht : en.t en.ind with
  | none => rw [ht] at h; exact absurd h (by simp)
  | some l => rfl

theorem find_allE {L : List EntR} (hnd : (L.map inLabR).Nodup) {en : EntR} (hen : en ∈ L) :
    L.find? (fun x => inLabR x == inLabR en) = some en := by
  induction L with
  | nil => simp at hen
  | cons x xs ih =>
    by_cases hx : inLabR x = inLabR en
    · rw [List.find?_cons_of_pos (by simp [hx])]
      by_contra hxe
      have hen' : en ∈ xs := by
        rcases List.mem_cons.mp hen with h | h
        · exact absurd (congrArg some h.symm) hxe
        · exact h
      exact (List.nodup_cons.mp hnd).1 (hx ▸ List.mem_map_of_mem hen')
    · rw [List.find?_cons_of_neg (by simp [hx])]
      have hen' : en ∈ xs := by
        rcases List.mem_cons.mp hen with h | h
        · exact absurd (congrArg inLabR h.symm) hx
        · exact h
      exact ih (List.nodup_cons.mp hnd).2 hen'

/-- **The receiving face of every route entry**: the tagged label it receives
has that tagged entry as its unique receiver, on its receiving face. -/
theorem recvR_in (j : Pass) (p : Bool) (en : EntR) (hen : en ∈ allE) :
    recvR (tagR j p (inLabR en)) = some (relabel (tagR j p) en.t) ∧
      dirR (tagR j p (inLabR en)) = en.ind := by
  simp only [tagR, recvR, dirR, searchR, find_allE nodup_all hen]
  exact ⟨rfl, rfl⟩

theorem face_specR (u : PhysicalTile 3 GR) (hu : u ∈ stockR) (e : Direction 3) (γ : GR)
    (h : u e = some γ) : (recvR γ = some u ∧ e = dirR γ) ∨ e = (dirR γ).opposite := by
  obtain ⟨⟨j, p⟩, -, hc⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨en, hen, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
  obtain ⟨hin, hface⟩ := faces_all en hen
  simp only [relabel] at h
  cases ht : en.t e with
  | none => rw [ht] at h; exact absurd h (by simp)
  | some l =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    rcases hface e with hb | hind | ⟨n, hn, he, hl⟩
    · rw [ht] at hb; exact absurd hb (by simp)
    · subst hind
      have hl : l = inLabR en := by rw [inFaceR en hin] at ht; exact (Option.some.inj ht).symm
      subst hl
      obtain ⟨h1, h2⟩ := recvR_in j p en hen
      exact Or.inl ⟨h1, h2.symm⟩
    · rw [ht] at hl
      have hll := Option.some.inj hl
      subst hll
      right
      rw [(recvR_in j p n hn).2]
      exact he

/-- **The receivers of a producing route face** are exactly the next entry. -/
theorem recvR_next (j : Pass) (p : Bool) (en n : EntR) (hn : n ∈ allE)
    (hout : en.t n.ind.opposite = some (inLabR n)) :
    incomingTiles routeSys (relabel (tagR j p) en.t) n.ind.opposite =
      {relabel (tagR j p) n.t} := by
  obtain ⟨h1, h2⟩ := recvR_in j p n hn
  ext w
  rw [mem_incomingTiles, Finset.mem_singleton, show relabel (tagR j p) en.t n.ind.opposite =
    some (tagR j p (inLabR n)) by simp [relabel, hout], bondR_pos_iff, routeSys_tileSet]
  constructor
  · rintro ⟨hw, hf⟩
    rcases face_specR w hw _ _ hf with ⟨hr, -⟩ | h
    · rw [h1] at hr; exact (Option.some.inj hr).symm
    · rw [h2, Direction.opposite_opposite] at h
      exact absurd h.symm (Direction.opposite_ne_self _)
  · rintro rfl
    refine ⟨mem_stockR j p n hn, ?_⟩
    rw [Direction.opposite_opposite]
    simp [relabel, inFaceR n (faces_all n hn).1]

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P nbr_P mv_add blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

/-- **A checked block is a good route at every shift** in any system whose
receivers on the route entries are the next entries. -/
theorem block_good (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (Bl : List Pt) (nx : EntR) (s : Pt)
    (hout : ∀ en ∈ allE, ∀ n ∈ allE, n.ind.opposite ≠ en.ind →
      en.t n.ind.opposite = some (inLabR n) →
      incomingTiles S (M en.t) n.ind.opposite = {M n.t})
    (hblank : ∀ en ∈ allE, ∀ e, e ≠ en.ind → en.t e = none → incomingTiles S (M en.t) e = ∅)
    (hnx : ∃ n ∈ allE, n.t = nx.t ∧ n.ind = nx.ind) :
    ∀ (pred : Pt) (L : List EntR), (∀ x ∈ L, x ∈ allE) → blockCk Bl nx pred L = true →
      GoodRoute S (blk s Bl) (P (pred + s)) (L.map (mvS M s) ++ [mvS M s nx])
  | _, [], _, _ => trivial
  | pred, [en], hsub, h => by
    have hen := hsub en (by simp)
    obtain ⟨n, hn, hnt, hni⟩ := hnx
    simp only [blockCk, stepR, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      List.all_eq_true] at h
    obtain ⟨⟨⟨hmv, hlab⟩, hne⟩, hall⟩ := h
    have hl : inLabR nx = inLabR n := by simp [inLabR, hnt, hni]
    refine ⟨⟨nx.ind.opposite, ?_, ?_, fun e he => ?_⟩, trivial⟩
    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, mvS]
      rw [nbr_P, mv_add, hmv]
    · simp only [mvS]
      rw [← hni, ← hnt]
      exact hout en hen n hn (by rw [hni]; exact hne) (by rw [hni, hlab, hl])
    · have := hall e (mem_dirs e)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Option.isNone_iff_eq_none, List.contains_iff_mem] at this
      rcases this with (((h1 | ⟨h2, h3⟩) | ⟨h4, h5⟩) | h6)
      · exact absurd h1 he
      · left; simp only [mvS]; rw [nbr_P, mv_add, h3]
      · right; right; exact hblank en hen e h4 h5
      · right; left
        simp only [mvS]
        rw [nbr_P, mv_add]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem h6)
  | pred, en :: en' :: rest, hsub, h => by
    have hen := hsub en (by simp)
    have hen' := hsub en' (by simp)
    simp only [blockCk, stepR, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      List.all_eq_true] at h
    obtain ⟨⟨⟨⟨hmv, hlab⟩, hne⟩, hall⟩, hrest⟩ := h
    refine ⟨⟨en'.ind.opposite, ?_, hout en hen en' hen' hne hlab, fun e he => ?_⟩, ?_⟩
    · simp only [List.map_cons, List.cons_append, mvS]
      rw [nbr_P, mv_add, hmv]
    · have := hall e (mem_dirs e)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Option.isNone_iff_eq_none, List.contains_iff_mem] at this
      rcases this with (((h1 | ⟨h2, h3⟩) | ⟨h4, h5⟩) | h6)
      · exact absurd h1 he
      · left; simp only [mvS]; rw [nbr_P, mv_add, h3]
      · right; right; exact hblank en hen e h4 h5
      · right; left
        simp only [mvS]
        rw [nbr_P, mv_add]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem h6)
    · have := block_good S M Bl nx s hout hblank hnx en.c (en' :: rest)
        (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hrest
      simpa [mvS] using this

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute GoodRoute.mono GoodRoute.append blk_sub)

variable {L' : Type} [DecidableEq L']

theorem mem_BR {n : ℕ} {c : Pt} (h : c ∈ blockersR n) : P c ∈ BR n :=
  List.mem_toFinset.mpr (List.mem_map_of_mem h)

theorem glue {S : System 3 L'} {B : Finset (Position 3)} (L : List EntR)
    (f : EntR → PhysicalMove 3 L') (pred : Position 3) (b : PhysicalMove 3 L')
    (C : List (PhysicalMove 3 L')) (c : Pt) (hL : L.getLast?.map EntR.c = some c)
    (h1 : GoodRoute S B pred (L.map f ++ [b]))
    (h2 : ∀ en, L.getLast? = some en → en.c = c → GoodRoute S B (f en).1 (b :: C)) :
    GoodRoute S B pred (L.map f ++ b :: C) := by
  cases hl : L.getLast? with
  | none => rw [hl] at hL; simp at hL
  | some en =>
    have hc : en.c = c := by rw [hl] at hL; simpa using hL
    refine GoodRoute.append _ pred (f en).1 b C h1 (h2 en hl hc) (fun h => ?_) (fun A0 x hx => ?_)
    · have : L = [] := by simpa using h
      subst this; simp at hl
    · have hne : L ≠ [] := by rintro rfl; simp at hl
      rw [← List.dropLast_append_getLast hne, List.map_append, List.map_singleton] at hx
      have := (List.append_inj' hx rfl).2
      simp only [List.cons.injEq, and_true] at this
      rw [← this]
      rw [List.getLast?_eq_some_getLast hne] at hl
      simp only [Option.some.injEq] at hl
      rw [hl]

theorem sh32_zero : sh32 0 = 0 := by simp [sh32]

theorem guide_shift (m : ℕ) (hm : 1 ≤ m) : ((-1, 8, 6) : Pt) + sh32 (m : ℤ) = guideC (m - 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [guideC, sh32, Nat.add_sub_cancel, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

theorem guide_shift' (n : ℕ) (hn : 1 ≤ n) :
    ((31, 8, 6) : Pt) + sh32 ((n : ℤ) - 1) = guideC (n - 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', n = m' + 1 := ⟨n - 1, by omega⟩
  simp only [guideC, sh32, Nat.add_sub_cancel, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

theorem pt_shift (a b : Pt) (i j : ℤ) (h1 : a.1 + 32 * i = b.1 + 32 * j) (h2 : a.2 = b.2) :
    a + sh32 i = b + sh32 j := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [sh32, Prod.mk_add_mk, Prod.mk.injEq] at h2 ⊢
  exact ⟨h1, by rw [h2]⟩

omit [DecidableEq L'] in
theorem mvS_shE {M : PhysicalTile 3 LR → PhysicalTile 3 L'} (en : EntR) (m : ℤ) :
    mvS M (sh32 m) (shE (-32) en) = mvS M (sh32 (m - 1)) en := by
  simp only [mvS, shE]
  congr 2
  apply pt_shift <;> simp; ring

omit [DecidableEq L'] in
theorem segG_succ (lo : Bool → List EntR) (w : List EntR)
    (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n m : ℕ) :
    segG lo w M n (m + 1) =
      (lo (decide (m + 1 = n)) ++ w).map (mvS M (sh32 (m : ℤ))) ++ segG lo w M n m := by
  simp [segG, List.range_succ, List.reverse_append]

omit [DecidableEq L'] in
theorem map_cons_head (g : EntR → PhysicalMove 3 L') (L : List EntR) (hL : L ≠ [])
    (R : List (PhysicalMove 3 L')) : L.map g ++ R = g (headE L) :: (L.tail.map g ++ R) := by
  cases L with
  | nil => exact absurd rfl hL
  | cons x L => rfl

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

theorem good_segG : ∀ m, m ≤ n →
    GoodRoute S (BR n) (P ((31, 8, 5) + sh32 ((m : ℤ) - 1)))
      (segG lo w M n m ++ (h ++ [lu]).map (mvS M (sh32 0)))
  | 0, _ => by
    have he : ((31, 8, 5) : Pt) + sh32 (((0 : ℕ) : ℤ) - 1) = (-1, 8, 5) + sh32 0 := by
      apply pt_shift <;> simp
    simp only [segG, List.range_zero, List.reverse_nil, List.flatMap_nil, List.nil_append,
      List.map_append, List.map_singleton, he]
    exact hH
  | m + 1, hm => by
    have ih := good_segG m (by omega)
    have hpred : ((31, 8, 5) : Pt) + sh32 (((m + 1 : ℕ) : ℤ) - 1) = (31, 8, 5) + sh32 (m : ℤ) := by
      apply pt_shift <;> simp
    rw [segG_succ, List.map_append, List.append_assoc, List.append_assoc, hpred,
      map_cons_head _ w nW]
    refine glue (lo _) _ _ _ _ (30, 8, 5) (eLo _) (hLo _ _) ?_
    intro en _ hc
    rw [show (mvS M (sh32 (m : ℤ)) en).1 = P ((30, 8, 5) + sh32 (m : ℤ)) by simp [mvS, hc],
      ← map_cons_head _ w nW]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp only [segG, List.range_zero, List.reverse_nil, List.flatMap_nil, List.nil_append,
        Nat.cast_zero, List.map_append]
      rw [map_cons_head _ h nH]
      refine glue w _ _ _ _ (-1, 8, 5) eWl hWl ?_
      intro en' _ hc'
      have := good_segG 0 (by omega)
      simp only [segG, List.range_zero, List.reverse_nil, List.flatMap_nil, List.nil_append,
        List.map_append] at this
      rw [map_cons_head _ h nH] at this
      have he : ((31, 8, 5) : Pt) + sh32 (((0 : ℕ) : ℤ) - 1) = (-1, 8, 5) + sh32 0 := by
        apply pt_shift <;> simp
      rw [show (mvS M (sh32 0) en').1 = P ((-1, 8, 5) + sh32 0) by simp [mvS, hc'], ← he]
      exact this
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hf' : decide (m' + 1 = n) = false := by simp; omega
      rw [segG_succ, hf', List.map_append, List.append_assoc,
        map_cons_head _ (lo false) (nLo false)]
      have hW := hWc (m' + 1) (by omega) (by omega)
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hW
      refine glue w _ _ _ _ (-1, 8, 5) eWl hW ?_
      intro en' _ hc'
      have := ih
      rw [segG_succ, hf', List.map_append, List.append_assoc, List.append_assoc,
        map_cons_head _ (lo false) (nLo false)] at this
      have he : ((31, 8, 5) : Pt) + sh32 (((m' + 1 : ℕ) : ℤ) - 1) =
          (-1, 8, 5) + sh32 ((m' + 1 : ℕ) : ℤ) := by
        apply pt_shift <;> simp; ring
      rw [show (mvS M (sh32 ((m' + 1 : ℕ) : ℤ)) en').1 = P ((-1, 8, 5) + sh32 ((m' + 1 : ℕ) : ℤ))
        by simp [mvS, hc'], ← he]
      simpa only [List.append_assoc, List.append_eq] using this

end Generic

/-- Fixed facts about the block ends. -/
theorem ends_facts :
    eT.getLast?.map EntR.c = some (31, 8, 5) ∧
    (eLo true).getLast?.map EntR.c = some (30, 8, 5) ∧
    (eLo false).getLast?.map EntR.c = some (30, 8, 5) ∧
    eW.getLast?.map EntR.c = some (-1, 8, 5) ∧
    eW ≠ [] ∧ eH ≠ [] ∧ eLo true ≠ [] ∧ eLo false ≠ [] := by
  have h : eT.getLast?.map EntR.c = some (31, 8, 5) ∧
    (eLo true).getLast?.map EntR.c = some (30, 8, 5) ∧
    (eLo false).getLast?.map EntR.c = some (30, 8, 5) ∧
    eW.getLast?.map EntR.c = some (-1, 8, 5) ∧
    eW.isEmpty = false ∧ eH.isEmpty = false ∧ (eLo true).isEmpty = false ∧
    (eLo false).isEmpty = false := by decide +kernel
  simp only [List.isEmpty_eq_false_iff] at h
  exact h

theorem block_facts : blockCk [(31, 8, 6)] (headE (eLo true)) (31, 1, 0) eT = true ∧
    blockCk [] (headE eW) (31, 8, 5) (eLo true) = true ∧
    blockCk [] (headE eW) (31, 8, 5) (eLo false) = true ∧
    blockCk [(-1, 8, 6)] (shE (-32) (headE (eLo false))) (30, 8, 5) eW = true ∧
    blockCk [(-1, 8, 4)] (headE eH) (30, 8, 5) eW = true ∧
    blockCk [] luE (-1, 8, 5) eH = true := by
  have h := routeOK_true
  simp only [routeOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **The keyed route is a good route** of any system with the route receivers,
behind the last station's fork, against the guide cells and the head guard. -/
theorem good_routeM (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (hout : ∀ en ∈ allE, ∀ n ∈ allE, n.ind.opposite ≠ en.ind →
      en.t n.ind.opposite = some (inLabR n) →
      incomingTiles S (M en.t) n.ind.opposite = {M n.t})
    (hblank : ∀ en ∈ allE, ∀ e, e ≠ en.ind → en.t e = none → incomingTiles S (M en.t) e = ∅)
    (n : ℕ) (hn : 1 ≤ n) :
    GoodRoute S (BR n) (P ((31, 1, 0) + sh32 ((n : ℤ) - 1))) (routeM M n) := by
  obtain ⟨hT, hLt, hLf, hWc, hWl, hH⟩ := block_facts
  obtain ⟨sT, sLt, sLf, sW, sH⟩ := sub_allE
  obtain ⟨eTl, eLt, eLf, eWl, nW, nH, nLt, nLf⟩ := ends_facts
  have bg := fun Bl nx s (hnx : ∃ n ∈ allE, n.t = EntR.t nx ∧ n.ind = EntR.ind nx) =>
    block_good S M Bl nx s hout hblank hnx
  have hseg := good_segG S M eLo eW eH luE n
    (fun f s => GoodRoute.mono (blk_sub (by simp)) _ _
      (bg [] (headE eW) s ⟨_, headE_mem sW, rfl, rfl⟩ (31, 8, 5) (eLo f)
        (by cases f <;> assumption) (by cases f <;> assumption)))
    (fun m hm1 hmn => by
      have h := bg [(-1, 8, 6)] (shE (-32) (headE (eLo false))) (sh32 (m : ℤ))
        ⟨_, headE_mem sLf, rfl, rfl⟩ (30, 8, 5) eW sW hWc
      rw [mvS_shE] at h
      refine GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc; simp only [List.mem_singleton] at hc; subst hc
      rw [guide_shift m hm1]
      exact mem_BR (List.mem_append_left _ (List.mem_map.mpr
          ⟨m - 1, List.mem_range.mpr (by omega), rfl⟩)))
    (GoodRoute.mono (blk_sub (by
      intro c hc; simp only [List.mem_singleton] at hc; subst hc
      rw [sh32_zero, add_zero]
      exact mem_BR (by simp [blockersR]))) _ _
      (bg [(-1, 8, 4)] (headE eH) (sh32 0) ⟨_, headE_mem sH, rfl, rfl⟩ (30, 8, 5) eW sW hWl))
    (GoodRoute.mono (blk_sub (by simp)) _ _
      (bg [] luE (sh32 0) ⟨_, luE_mem, rfl, rfl⟩ (-1, 8, 5) eH sH hH))
    (fun f => by cases f <;> assumption) eWl nW nH (fun f => by cases f <;> assumption)
    n le_rfl
  have hTg := GoodRoute.mono (blk_sub (B := BR n) (by
    intro c hc; simp only [List.mem_singleton] at hc; subst hc
    rw [guide_shift' n hn]
    exact mem_BR (List.mem_append_left _ (List.mem_map.mpr
        ⟨n - 1, List.mem_range.mpr (by omega), rfl⟩)))) _ _
    (bg [(31, 8, 6)] (headE (eLo true)) (sh32 ((n : ℤ) - 1)) ⟨_, headE_mem sLt, rfl, rfl⟩
      (31, 1, 0) eT sT hT)
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hd : decide (n' + 1 = n' + 1) = true := by simp
  have hs : sh32 (((n' + 1 : ℕ) : ℤ) - 1) = sh32 (n' : ℤ) := by push_cast; ring_nf
  rw [routeM, segG_succ, hd, List.map_append, List.append_assoc, List.append_assoc,
    map_cons_head _ (eLo true) nLt]
  rw [hs] at hTg ⊢
  refine glue eT _ _ _ _ (31, 8, 5) eTl hTg ?_
  intro en _ hc
  have := hseg
  rw [segG_succ, hd, List.map_append, List.append_assoc, List.append_assoc,
    map_cons_head _ (eLo true) nLt] at this
  rw [show (mvS M (sh32 (n' : ℤ)) en).1 = P ((31, 8, 5) + sh32 (n' : ℤ)) by simp [mvS, hc]]
  rw [show (((n' + 1 : ℕ) : ℤ) - 1) = (n' : ℤ) by push_cast; ring] at this
  simpa only [headM, List.append_assoc] using this

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P P_injective)

theorem routeM_fst {L' : Type} [DecidableEq L'] (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (n : ℕ) :
    (routeM M n).map Prod.fst = (cellsR n).map P := by
  simp [routeM, cellsR, segG, headM, cT, cS, cH, mvS, List.map_map, Function.comp_def,
    List.map_flatMap]

theorem geo_nT : cT.Nodup := by decide +kernel

theorem geo_nS : ∀ f, (cS f).Nodup := by decide +kernel

theorem geo_nH : cH.Nodup := by decide +kernel

theorem geo_T : ∀ c ∈ cT, (31 ≤ c.1 ∧ c.1 ≤ 32 ∧ 2 ≤ c.2.1) ∧ c ∉ cS true ∧ c ≠ (31, 8, 6) := by
  decide +kernel

theorem geo_S : ∀ f, ∀ c ∈ cS f, (-1 ≤ c.1 ∧ c.1 ≤ 32 ∧ (c.1 ≤ 0 → c.2 = (8, 5)) ∧
    (31 ≤ c.1 → c.2 ≠ (8, 5)) ∧ 8 ≤ c.2.1) ∧ c ≠ (31, 8, 6) := by decide +kernel

theorem geo_H : ∀ c ∈ cH, (-3 ≤ c.1 ∧ c.1 ≤ 1 ∧ 8 ≤ c.2.1) ∧ (∀ f, c ∉ cS f) ∧
    c ≠ (-1, 8, 4) := by decide +kernel

theorem geo : Geo := ⟨geo_nT, geo_nS, geo_nH, geo_T, geo_S, geo_H⟩

attribute [local irreducible] cT cS cH

theorem shift_eq (a b : Pt) (i j : ℤ) (h : a + sh32 i = b + sh32 j) :
    a.1 + 32 * i = b.1 + 32 * j ∧ a.2 = b.2 := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [sh32, Prod.mk_add_mk, Prod.mk.injEq, add_zero] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem mem_segC {n m : ℕ} {c : Pt}
    (h : c ∈ (List.range m).reverse.flatMap (fun i => (cS (decide (i + 1 = n))).map
        (· + sh32 (i : ℤ)))) :
    ∃ i, i < m ∧ ∃ c0 ∈ cS (decide (i + 1 = n)), c = c0 + sh32 (i : ℤ) := by
  simp only [List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_map] at h
  obtain ⟨i, hi, c0, hc0, rfl⟩ := h
  exact ⟨i, hi, c0, hc0, rfl⟩

theorem segC_nodup (n : ℕ) : ∀ m, ((List.range m).reverse.flatMap
    (fun i => (cS (decide (i + 1 = n))).map (· + sh32 (i : ℤ)))).Nodup
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons]
    refine List.Nodup.append ((geo.nS _).map (add_left_injective _)) (segC_nodup n m) ?_
    intro a ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, hi, c0, hc0, he⟩ := mem_segC hb
    obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
    have g := (geo.S _ c hc).1
    have g0 := (geo.S _ c0 hc0).1
    have hi' : (i : ℤ) + 1 ≤ m := by exact_mod_cast hi
    have hc1 : c.1 ≤ 0 := by push_cast at h1; omega
    have hc01 : 31 ≤ c0.1 := by push_cast at h1; omega
    exact g0.2.2.2.1 hc01 (h2 ▸ g.2.2.1 hc1)

/-- **The route cells are distinct.** -/
theorem cellsR_nodup (n : ℕ) (hn : 1 ≤ n) : (cellsR n).Nodup := by
  have G := geo
  refine List.Nodup.append (G.nT.map (add_left_injective _)) ?_ ?_
  · refine List.Nodup.append (segC_nodup n n) (G.nH.map (add_left_injective _)) ?_
    intro a ha hb
    obtain ⟨i, hi, c0, hc0, rfl⟩ := mem_segC ha
    obtain ⟨c, hc, he⟩ := List.mem_map.mp hb
    obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
    have g := (G.H c hc)
    have g0 := (G.S _ c0 hc0).1
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [Nat.cast_zero, mul_zero, add_zero] at h1
      have : c = c0 := Prod.ext (by omega) h2
      exact g.2.1 _ (this ▸ hc0)
    · have : (1 : ℤ) ≤ i := by exact_mod_cast hi0
      omega
  · intro a ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    have g := G.T c hc
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨i, hi, c0, hc0, he⟩ := mem_segC hb
      obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
      have g0 := (G.S _ c0 hc0).1
      have hi' : (i : ℤ) + 1 ≤ n := by exact_mod_cast hi
      by_cases hin : i + 1 = n
      · subst hin
        simp only [decide_true] at hc0
        have : c = c0 := Prod.ext (by push_cast at h1; omega) h2
        exact g.2.1 (this ▸ hc0)
      · have hi2 : (i : ℤ) + 2 ≤ n := by have := Nat.lt_of_le_of_ne hi hin; omega
        omega
    · obtain ⟨c0, hc0, he⟩ := List.mem_map.mp hb
      obtain ⟨h1, -⟩ := shift_eq _ _ _ _ he
      have g0 := G.H c0 hc0
      have : (1 : ℤ) ≤ n := by exact_mod_cast hn
      omega

/-- **The route cells are off the blockers and the predecessor.** -/
theorem cellsR_off (n : ℕ) (hn : 1 ≤ n) :
    ∀ c ∈ cellsR n, c ∉ blockersR n ∧ c ≠ predR n := by
  have G := geo
  intro r hr
  have hgu : ∀ (c0 : Pt) (s : ℤ) (i : ℕ), c0 + sh32 s = guideC i → c0.1 + 32 * s = 32 * i + 31 ∧
      c0.2 = (8, 6) := by
    intro c0 s i he
    have := shift_eq c0 (31, 8, 6) s i (by rw [he]; simp [guideC, sh32]; ring)
    exact ⟨by simpa [add_comm] using this.1, this.2⟩
  simp only [blockersR, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
    not_or, not_exists, not_and, predR]
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨⟨x1, x2, y2⟩, -, hne⟩ := G.T c hc
    refine ⟨⟨fun i _ he => ?_, fun he => ?_⟩, fun he => ?_⟩
    · obtain ⟨h1, h2⟩ := hgu c _ i he.symm
      have : c = (31, 8, 6) := Prod.ext (by push_cast at h1 ⊢; omega) h2
      exact hne this
    · have := shift_eq c (-1, 8, 4) _ 0 (by rw [he]; simp [sh32])
      have : (1 : ℤ) ≤ n := by exact_mod_cast hn
      push_cast at *; omega
    · have h2 := (shift_eq _ _ _ _ he).2
      have : c.2.1 = 1 := congrArg Prod.fst h2
      omega
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨j, hj, c, hc, rfl⟩ := mem_segC hr
    obtain ⟨⟨x1, x2, xl, xh, y8⟩, hne⟩ := G.S _ c hc
    refine ⟨⟨fun i _ he => ?_, fun he => ?_⟩, fun he => ?_⟩
    · obtain ⟨h1, h2⟩ := hgu c _ i he.symm
      by_cases hij : (i : ℤ) = j
      · exact hne (Prod.ext (by omega) h2)
      · have : c.1 ≤ 0 := by omega
        rw [xl this] at h2; simp at h2
    · have hs := shift_eq c (-1, 8, 4) _ 0 (by rw [he]; simp [sh32])
      have hj0 : (0 : ℤ) ≤ j := by positivity
      have hx : c.1 ≤ 0 := by simp at hs; omega
      have h2 := hs.2
      rw [xl hx] at h2; simp at h2
    · have h2 := (shift_eq _ _ _ _ he).2
      have : c.2.1 = 1 := congrArg Prod.fst h2
      omega
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨⟨x1, x2, y8⟩, -, hne⟩ := G.H c hc
    refine ⟨⟨fun i _ he => ?_, fun he => ?_⟩, fun he => ?_⟩
    · obtain ⟨h1, -⟩ := hgu c _ i he.symm
      have : (0 : ℤ) ≤ i := by positivity
      simp at h1; omega
    · exact hne (by simpa [sh32_zero] using he)
    · have h2 := (shift_eq _ _ _ _ he).2
      have : c.2.1 = 1 := congrArg Prod.fst h2
      omega

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P P_injective routeOK_of_good)

variable {L' : Type} [DecidableEq L']

/-- **A good keyed route is a checked route** (`RouteOK` for the canonical
index), in any system with the route receivers. -/
theorem routeOK_route (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (hout : ∀ en ∈ allE, ∀ n ∈ allE, n.ind.opposite ≠ en.ind →
      en.t n.ind.opposite = some (inLabR n) →
      incomingTiles S (M en.t) n.ind.opposite = {M n.t})
    (hblank : ∀ en ∈ allE, ∀ e, e ≠ en.ind → en.t e = none → incomingTiles S (M en.t) e = ∅)
    (n : ℕ) (hn : 1 ≤ n) :
    RouteOK S (canonicalIndex S.tileSet) (occR n) (routeM M n) := by
  refine routeOK_of_good _ _ _ (good_routeM S M hout hblank n hn)
    (Finset.mem_union_right _ (Finset.mem_singleton_self _)) Finset.subset_union_left ?_ ?_
  · rw [routeM_fst]; exact (cellsR_nodup n hn).map P_injective
  · intro m hm hocc
    have hm' : m.1 ∈ (routeM M n).map Prod.fst := List.mem_map_of_mem hm
    rw [routeM_fst] at hm'
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp hm'
    rw [← hce] at hocc
    obtain ⟨h1, h2⟩ := cellsR_off n hn c hc
    rcases Finset.mem_union.mp hocc with h | h
    · obtain ⟨c', hc', he⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact h1 (P_injective he ▸ hc')
    · exact h2 (P_injective (Finset.mem_singleton.mp h))

/-- **Non-vacuity**: the route reference system obeys its own law. -/
theorem routeLaw_ref : RouteLaw id routeSys := ⟨rfl, fun _ _ _ _ _ _ => by simp⟩

/-- **The checked keyed route in `U`**, over any number `n ≥ 1` of stations. -/
theorem routeOK_routeJ {F : PhysicalTile 3 GR → PhysicalTile 3 L'} {U : System 3 L'}
    (hR : RouteLaw F U) (j : Pass) (p : Bool) (n : ℕ) (hn : 1 ≤ n) :
    RouteOK U (canonicalIndex U.tileSet) (occR n)
      (routeM (fun t => F (relabel (tagR j p) t)) n) :=
  routeOK_route U _
    (fun en hen n' hn' hne hlab => by
      rw [hR.recv j p en hen _ hne, recvR_next j p en n' hn' hlab, Finset.image_singleton])
    (fun en hen e he hb => by
      rw [hR.recv j p en hen e he, recvR_blank _ _ (by simp [relabel, hb]), Finset.image_empty])
    n hn

/-- The route in the reference system itself. -/
theorem routeOK_routeRef (j : Pass) (p : Bool) (n : ℕ) (hn : 1 ≤ n) :
    RouteOK routeSys (canonicalIndex routeSys.tileSet) (occR n)
      (routeM (fun t => relabel (tagR j p) t) n) :=
  routeOK_routeJ routeLaw_ref j p n hn

end RouteJ

section Roles

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Passes.Tdm.RouteOrder (tailRoles lowerFirstRoles lowerMiddleRoles westRoles headRoles firstBlock middleBlock routeRoleOrder expandRole shearedRoleOrder)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

theorem relabel_setFaceR (g : LR → String) (t : PhysicalTile 3 LR) (d : Direction 3)
    (o : Option LR) :
    relabel g (setFaceR t d o) = Tile.Construction.Family.F0Tdm.withFace (relabel g t) d
        (o.map g) := by
  funext e
  simp only [relabel, setFaceR, Tile.Construction.Family.F0Tdm.withFace]
  split_ifs <;> rfl

theorem serialTile_relabel (g : LR → String) (xs : List Pt) (producer : Pt) (incoming : LR)
    (edge : ℕ → LR) (finalPort : Option (Direction 3 × LR)) (i : Fin xs.length) :
    relabel g (serialTileR xs producer incoming edge finalPort i) =
      Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer (g incoming) (g ∘ edge)
        (finalPort.map fun x => (x.1, g x.2)) i := by
  funext e
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile, serialTileR, relabel,
    Tile.Construction.Passes.Lift.Lft1Route.point, Tile.Construction.Passes.Lift.Lft1Route.prior,
    Tile.Construction.Passes.Tdm.RouteFamily.point, Tile.Construction.Passes.Tdm.RouteFamily.prior]
  cases finalPort with
  | none => split_ifs <;> simp_all
  | some fp => split_ifs <;> simp_all

theorem tileEqR_sound {t t' : PhysicalTile 3 LR} (h : tileEqR t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

end Roles

section HeadCells

open Tile.Construction.Native.KeyParams (markerIdx)

open Tile.Construction.Native.KeyData (gateIdx)

theorem gateB_true : gateB = true := by decide +kernel

/-- **The gate (the last head role) is the last entry of the head block**, at
the local cell `(-1, 18, -7)`. -/
theorem gate_ent : ∃ en, eH.getLast? = some en ∧ en.c = (-1, 18, -7) ∧
    en.t = roleTileL (.base (.head gateIdx)) := by
  have h := gateB_true
  unfold gateB at h
  cases hl : eH.getLast? with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some en =>
    rw [hl] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨en, rfl, h.1, tileEqR_sound h.2⟩

end HeadCells

section RouteRoles

open Tile.Construction.Passes.Tdm.RouteOrder (shearedRoleOrder)

variable {L' : Type} [DecidableEq L']

theorem routeM_split (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n : ℕ) :
    routeM M n = routeBody M n ++ [mvS M (sh32 0) luE] := by
  simp [routeM, routeBody, headM, List.map_append, List.append_assoc]

end RouteRoles

section Frame

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P P_injective)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

theorem headE_eT : (headE eT).c = (31, 2, 0) := by decide

theorem eT_ne : eT ≠ [] := by
  have h : eT.isEmpty = false := by decide
  simpa using h

end Frame

end Tile.Construction.Passes.Tdn.RouteJ



end

-- source: Tile.Construction.Passes.Delay.DepositTravelBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.Travel.TrvControl.row
    Tile.Construction.Travel.TrvControl.stateName
  Tile.Construction.Travel.TrvControl.sourceStateName Tile.Construction.Travel.TrvControl.written
      Tile.Construction.Travel.TrvControl.step
  Tile.Construction.Travel.TrvSpelling.sourceStateName
      Tile.Construction.Travel.TrvSpelling.transitionTuple

theorem plain_frame_tile (j : Fin 4) (t : PhysicalTile 3 String) :
    GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
      ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
        (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String) t)) =
            Tile.Construction.Frames.Frozen.tile j t := by
  rw [Tile.Construction.Family.FrameAction.standard_rotateTile_tag0]
  funext e
  simp only [GlueLift.liftTile_apply,Option.map_map,Tile.Construction.Frames.Frozen.tile_apply]
  congr 1
  funext s
  change Tile.Construction.Family.F0DelayTagged.render (s,j) =
      Tile.Construction.Frames.Frozen.label j s
  rw [render_eq_frame,frozen_eq_frame]

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide

open Tile.Construction.Travel.TrvStation

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Travel.TrvRoute

end Tile.Construction.Passes.Delay.DepositTravelBoundary



end

-- source: Tile.Construction.Orientation.SelectInput
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectInput

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Native.SelectClassifier

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

/-- A generic list search finds its unique satisfying member. No concrete
list or decision table is evaluated. -/
theorem find_unique {α : Type*} (p : α → Bool) (e : α) :
    ∀ l : List α, e ∈ l → p e = true →
      (∀ a, p a = true → a = e) → l.find? p = some e := by
  intro l
  induction l with
  | nil => intro hm _ _; cases hm
  | cons a l ih =>
      intro hm hp hu
      cases hpa : p a with
      | false =>
          have hm' : e ∈ l := by
            rcases List.mem_cons.mp hm with he | he
            · subst a
              rw [hpa] at hp
              cases hp
            · exact he
          simpa [List.find?_cons, hpa] using ih hm' hp hu
      | true =>
          have he : a = e := hu a hpa
          subst a
          simp only [List.find?_cons, hp]

/-- The existing routeDirection search returns the actual unit direction.
Injectivity is a coordinate argument, not a finite shape computation. -/
theorem routeDirection_nbr (p : Position 3) (e : Direction 3) :
    routeDirection p (nbr p e) = e := by
  have hu : ∀ d : Direction 3, decide (nbr p d = nbr p e) = true → d = e := by
    intro d hd
    have heq : nbr p d = nbr p e := of_decide_eq_true hd
    apply Direction.step_injective
    funext axis
    have h := congrFun heq axis
    simp only [nbr, Position.translate_apply] at h
    omega
  have hf := find_unique (fun d : Direction 3 => decide (nbr p d = nbr p e)) e
    (directions 3) (mem_directions e) (by simp) hu
  unfold routeDirection
  rw [hf] <;> rfl

/-- The source route direction is characterized by any proved unit step. -/
theorem routeDirection_eq_of_nbr (p q : Position 3) (e : Direction 3)
    (h : nbr p e = q) : routeDirection p q = e := by
  rw [← h]
  exact routeDirection_nbr p e

end Tile.Construction.Orientation.SelectInput



end

-- source: Tile.Construction.Family.FOrientCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.FOrientCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

/-- **A bond between two oriented tiles off the first input face is on the second input face.** -/
theorem pair {R : String → Direction 3 → Prop} (hR : Functional R) {T U : PhysicalTile 3 String}
    {i i' : Direction 3} (hT : OrientedBy R T i) (hU : OrientedBy R U i') (e : Direction 3)
    (L : String) (h1 : T e = some L) (h2 : U e.opposite = some L) (he : e ≠ i) :
    e.opposite = i' := by
  by_contra hne
  have r1 := hT.2 e L h1 he
  have r2 := hU.2 e.opposite L h2 hne
  rw [Direction.opposite_opposite] at r2
  exact Direction.opposite_ne_self e (hR _ _ _ r1 r2)

end Tile.Construction.Family.FOrientCore



end

-- source: Tile.Construction.Passes.Lift.LftCopyGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort paritySpell bitSpell storeEdgeSpell)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Select.StoreSpelling (NoByte NoStartIn)

open Tile.Construction.Labels.ReplaceChunks (concat render Chunk)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lft1Spelling (paritySpell)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

theorem noLaunch_of_shallow (l : LR) (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l)
    (hne : l ≠ .launch) (hbad : ∀ n, l ≠ .shear .launch n) : NoLaunch l := by
  cases l
  case launch => exact (hne rfl).elim
  case shear a n =>
    change NoLaunch a
    change Tile.Construction.Passes.Lift.SpellFaithful.NotShear a at hl
    cases a
    case launch => exact (hbad n rfl).elim
    case shear a m => exact hl.elim
    case missing => exact hl.elim
    all_goals trivial
  all_goals trivial

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR MoveR setFaceR shiftedR crossedGlueR bridgeTileR bridgeMovesR beforeBridgeR afterBridgeR shearGoR shearMovesR headPieceR WR HR TR LoR allE luE luTileR)

open Tile.Construction.Passes.Lift.PaintLiftRaw (cleanL cleanTile noLaunch launchZp clean_blocks launch_blocks TBr LoBr)

open Tile.Construction.Passes.Out.BtermLiftJ (mem_dirs)

theorem allGood_cons {m : MoveR} {xs : List MoveR} :
    AllGood (m :: xs) ↔ TileGood m.2 ∧ AllGood xs := by simp [AllGood]

theorem allGood_append {xs ys : List MoveR} :
    AllGood (xs ++ ys) ↔ AllGood xs ∧ AllGood ys := by
  simp only [AllGood, List.mem_append]
  exact ⟨fun h => ⟨fun m hm => h m (.inl hm), fun m hm => h m (.inr hm)⟩,
    fun h m hm => hm.elim (h.1 m) (h.2 m)⟩

theorem rawGood_cons {m : MoveR} {xs : List MoveR} :
    RawGood (m :: xs) ↔ (YNoLaunch m.2 ∧ TileGood m.2) ∧ RawGood xs := by
  simp [RawGood]

theorem getD_ne_launch (o : Option LR) (ho : o ≠ some .launch) :
    o.getD .missing ≠ .launch := by
  cases o with
  | none => intro h; cases h
  | some l => intro h; exact ho (congrArg some h)

theorem crossed_ne_launch (m : MoveR) (hm : YNoLaunch m.2) (up : Bool) :
    crossedGlueR m up ≠ .launch := by
  cases up
  · exact getD_ne_launch _ hm.2
  · exact getD_ne_launch _ hm.1

theorem setFace_good (t : PhysicalTile 3 LR) (d : Direction 3) (g : Option LR)
    (ht : TileGood t) (hg : ∀ l, g = some l → GoodLabel l) :
    TileGood (setFaceR t d g) := by
  intro e l h
  simp only [setFaceR] at h
  split_ifs at h
  · exact hg l h
  · exact ht e l h

theorem clean_tile_good (t : PhysicalTile 3 LR) (ht : cleanTile t = true) :
    TileGood t := by
  intro e l he
  have h := List.all_eq_true.mp ht e (mem_dirs e)
  simp only [he, Option.all_some] at h
  cases l with
  | shear l k => simp [cleanL] at h
  | _ => trivial

theorem noLaunch_y (t : PhysicalTile 3 LR) (ht : noLaunch t = true) :
    YNoLaunch t := by
  exact ⟨of_decide_eq_true (List.all_eq_true.mp ht yp (mem_dirs yp)),
    of_decide_eq_true (List.all_eq_true.mp ht ym (mem_dirs ym))⟩

theorem launchZp_y (t : PhysicalTile 3 LR) (ht : launchZp t = true) :
    YNoLaunch t := by
  have hp := of_decide_eq_true (List.all_eq_true.mp ht yp (mem_dirs yp))
  have hm := of_decide_eq_true (List.all_eq_true.mp ht ym (mem_dirs ym))
  exact ⟨fun h => (by decide : yp ≠ zp) (hp.mp h),
    fun h => (by decide : ym ≠ zp) (hm.mp h)⟩

theorem raw_of_clean_noLaunch (xs : List MoveR)
    (hc : xs.all (fun m => cleanTile m.2) = true)
    (hn : xs.all (fun m => noLaunch m.2) = true) : RawGood xs := by
  intro m hm
  exact ⟨noLaunch_y _ (List.all_eq_true.mp hn m hm),
    clean_tile_good _ (List.all_eq_true.mp hc m hm)⟩

theorem rawT_good : RawGood TBr :=
  raw_of_clean_noLaunch _ clean_blocks.1 launch_blocks.1

theorem rawLo_good (first : Bool) : RawGood (LoBr first) := by
  cases first
  · exact raw_of_clean_noLaunch _ clean_blocks.2.2.1 launch_blocks.2.2.1
  · exact raw_of_clean_noLaunch _ clean_blocks.2.1 launch_blocks.2.1

theorem rawW_good : RawGood WR :=
  raw_of_clean_noLaunch _ clean_blocks.2.2.2.1 launch_blocks.2.2.2.1

theorem rawH_good : RawGood headPieceR := by
  intro m hm
  refine ⟨?_, clean_tile_good _ (List.all_eq_true.mp clean_blocks.2.2.2.2 m hm)⟩
  have hs : headPieceR.dropLast ++
      [headPieceR.getLast Tile.Construction.Passes.Lift.PaintLiftRaw.headPieceR_ne] =
          headPieceR := by
    simp only [List.dropLast_append_getLast]
  rw [← hs] at hm
  rcases List.mem_append.mp hm with hm | hm
  · exact noLaunch_y _ (List.all_eq_true.mp launch_blocks.2.2.2.2.1 m hm)
  · have he := List.mem_singleton.mp hm
    rw [he]
    exact launchZp_y _ Tile.Construction.Passes.Lift.PaintLiftRaw.last_launchZp

end Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J (Ent GLab LL ents relabel tag spellG2 dirG inLab spellW)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

open Tile.Construction.Passes.Lift.Lft1Control (State written step)

open Tile.Construction.Passes.Lift.Lft1Spelling

attribute [local irreducible] Old

end Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

end Tile.Construction.Passes.Lift.LftCopyGrammar



end

-- source: Tile.Construction.Passes.Tdn.RouteOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR inFaceR faces_all nodup_all spellT roleTileL)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

theorem inLabR_inj {en en' : EntR} (hen : en ∈ allE) (hen' : en' ∈ allE)
    (h : inLabR en = inLabR en') : en = en' :=
  List.inj_on_of_nodup_map nodup_all hen hen' h

end Tile.Construction.Passes.Tdn.RouteOrient



end

-- source: Tile.Construction.Passes.Tdm.RouteRef
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.RouteRef

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tailForkTileR westTileR middleForkTileR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR inFaceR faces_all roleTileU roleTileL baseTileL bridgeRoleL tailTileL lowerTileL headTileL clearAndSetL tile2R relabel_setFaceR serialTile_relabel crossedL)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Family.FOrientCore (OrientedBy)

theorem roleTileU_spellM (j : Pass) (μ : Mode) (p : Bool) (r : Role) :
    relabel (spellTM j μ p) (roleTileU r) = Tile.Construction.Passes.Tdm.RouteFamily.roleTile j μ p
        r := by
  cases r with
  | tail i => rw [roleTileU, tailTileL, serialTile_relabel]; rfl
  | tailFork =>
    funext e; simp only [roleTileU, relabel, tailForkTileR,
        Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
      Tile.Construction.Passes.Tdm.RouteFamily.tailForkTile]; split_ifs <;> rfl
  | lowerFirst i => rw [roleTileU, lowerTileL, serialTile_relabel]; rfl
  | lowerMiddle i => rw [roleTileU, lowerTileL, serialTile_relabel]; rfl
  | west i =>
    funext e; simp only [roleTileU, relabel, westTileR,
        Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
      Tile.Construction.Passes.Tdm.RouteFamily.westTile]; split_ifs <;> rfl
  | middleFork =>
    funext e; simp only [roleTileU, relabel, middleForkTileR,
        Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
      Tile.Construction.Passes.Tdm.RouteFamily.middleForkTile]; split_ifs <;> rfl
  | head i => rw [roleTileU, headTileL, serialTile_relabel]; rfl

theorem shearBridgeR (j : Pass) (μ : Mode) (p : Bool) (crossed : LR) (k : ℕ)
    (i o : Direction 3) :
    relabel (spellTM j μ p) (tile2R i (.shear crossed k) o (.shear crossed (k + 1))) =
      Tile.Construction.Family.F0Tdm.shearBridgeTile (spellTM j μ p crossed) k i o := by
  funext e
  simp only [relabel, tile2R, Tile.Construction.Family.F0Tdm.shearBridgeTile]
  split_ifs <;> rfl

/-- **The local role tiles spelled are the TDM source role tiles.** -/
theorem roleTileL_spellM (j : Pass) (μ : Mode) (p : Bool) (r : ShearedRole) :
    relabel (spellTM j μ p) (roleTileL r) = Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile
        j μ p r := by
  cases r with
  | base r =>
    have hb := roleTileU_spellM j μ p
    cases r with
    | lowerFirst i =>
      simp only [roleTileL, baseTileL, Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile,
        Tile.Construction.Passes.Tdm.RouteShear.baseTile]
      have h := hb (.lowerFirst i)
      simp only [roleTileU, Tile.Construction.Passes.Tdm.RouteFamily.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, Tile.Construction.Passes.Tdm.RouteShear.clearAndSet] <;> rfl
    | lowerMiddle i =>
      simp only [roleTileL, baseTileL, Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile,
        Tile.Construction.Passes.Tdm.RouteShear.baseTile]
      have h := hb (.lowerMiddle i)
      simp only [roleTileU, Tile.Construction.Passes.Tdm.RouteFamily.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, Tile.Construction.Passes.Tdm.RouteShear.clearAndSet] <;> rfl
    | head i =>
      simp only [roleTileL, baseTileL, Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile,
        Tile.Construction.Passes.Tdm.RouteShear.baseTile]
      have h := hb (.head i)
      simp only [roleTileU, Tile.Construction.Passes.Tdm.RouteFamily.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, Tile.Construction.Passes.Tdm.RouteShear.clearAndSet] <;> rfl
    | tail i => exact hb (.tail i)
    | tailFork => exact hb .tailFork
    | west i => exact hb (.west i)
    | middleFork => exact hb .middleFork
  | bridge c k =>
    cases c <;>
    simp only [roleTileL, bridgeRoleL, Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile,
      Tile.Construction.Passes.Tdm.RouteShear.bridgeTile] <;>
    split_ifs <;> rw [shearBridgeR] <;> rfl

/-- **Every TDM route entry tile is oriented on its receiving face.** -/
theorem route_oriented (j : Pass) (μ : Mode) (p : Bool) (en : EntR) (hen : en ∈ allE) :
    OrientedBy RecvTMR (rTileM j μ p en) en.ind := by
  obtain ⟨hin, hface⟩ := faces_all en hen
  constructor
  · intro L h
    change (en.t en.ind).map (spellTM j μ p) = some L at h
    rw [inFaceR en hin, Option.map_some, Option.some.injEq] at h
    exact ⟨j, μ, p, en, hen, h, rfl⟩
  · intro e L h he
    change (en.t e).map (spellTM j μ p) = some L at h
    rcases hface e with hb | hind | ⟨n, hn, he', hl⟩
    · rw [hb] at h; cases h
    · exact absurd hind he
    · rw [hl, Option.map_some, Option.some.injEq] at h
      refine ⟨j, μ, p, n, hn, h, ?_⟩
      rw [he', Direction.opposite_opposite]

end Tile.Construction.Passes.Tdm.RouteRef



end

-- source: Tile.Construction.Passes.Tdm.RouteDir
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.RouteDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr)

open Tile.Construction.Passes.Tdn.RouteOrient (inLab_shallow inLabR_inj)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Passes.Delay.SpellFaithful2 (tagsT codeT)

open Tile.Construction.Family.FOrientCore (Functional)

theorem recvTMR_functional : Functional RecvTMR := by
  rintro L d d'
    ⟨j, μ, p, en, hen, rfl, rfl⟩
    ⟨j', μ', p', en', hen', he, rfl⟩
  have hl := spellTM_inj j j' μ μ' p p' _ _
    (inLab_shallow en hen) (inLab_shallow en' hen') he.symm
  rw [inLabR_inj hen hen' hl]

end Tile.Construction.Passes.Tdm.RouteDir



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

theorem plainTile_eq (j : Fin 4) (t : PhysicalTile 3 String) :
    plainTile j t = Tile.Construction.Frames.Frozen.tile j t :=
  Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile j t

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.Dispatch

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource.Dispatch

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticF

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

end Tile.Construction.Passes.Out.OutgoingSource.StaticF

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Simulation

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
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

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic



end

-- source: Tile.Construction.Passes.Delay.StationParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationParents

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Stage.J

open Tile.Construction.Passes.Out.OutgoingSource (DelayRun NativeFrame SourcePiece Engine columnOrigin delayTile)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

noncomputable section

/-- One checked station step supplies the *positive source bond*. It is
obtained from indexedIncoming and canonical index soundness, not merely
from adjacency, or from a fabricated GoodStep certificate. -/
theorem localStep_positive
    {L : Type} [DecidableEq L]
    (S : System 3 L) (index : PortIndex 3 L)
    (hindex : index.checkB S.tileSet = true)
    {B : Finset (Position 3)} {a b : PhysicalMove 3 L}
    {out : Direction 3}
    (h : LocalStepOK S index B ⟨a, out, b⟩) :
    ∃ e : Direction 3,
      nbr a.1 e = b.1 ∧
      0 < bondStrength S.glue.interactionLaw a.2 b.2 e := by
  obtain ⟨hpos, _, hrecv, _⟩ := h
  refine ⟨out, hpos, ?_⟩
  have hm : b.2 ∈ incomingTiles S a.2 out := by
    rw [← indexedIncoming_eq_incomingTiles S index hindex a.2 out]
    rw [hrecv]
    exact Finset.mem_singleton_self _
  have hb := (mem_incomingTiles.mp hm).2
  rw [← bondStrength_reverse]
  simpa only [bondStrength, Direction.opposite_opposite] using hb

/-- Generic RouteOK recursion, preserving its source occupancy update.
Each adjacent source step is mapped by a genuine positive-bond MoveMap. -/
theorem routeOK_bondChain
    {L : Type} [DecidableEq L]
    (S : System 3 L) (index : PortIndex 3 L)
    (hindex : index.checkB S.tileSet = true)
    (F : Tile.Construction.Passes.Lift.PaintChain.MoveMap S.glue) :
    ∀ (B : Finset (Position 3)) (route : List (PhysicalMove 3 L)),
      RouteOK S index B route →
      Tile.Construction.Passes.Lift.PaintChain.BondChain (route.map F.apply)
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | B, a :: b :: rest, h => by
      obtain ⟨out, hstep⟩ := h.1
      obtain ⟨e, hp, hb⟩ :=
        localStep_positive S index hindex hstep
      exact ⟨F.bonds a b e hp hb,
        routeOK_bondChain S index hindex F
          (insert a.1 B) (b :: rest) h.2⟩

end

end Tile.Construction.Passes.Delay.StationParents



end

-- source: Tile.Construction.Passes.Tdm.TdnParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.TdnParents

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove relabel_relabel)

noncomputable section

/-- Pointwise tile spelling commutes with the whole structural return
grammar, including its original reversed segment order. -/
theorem routeM_map {L : Type} [DecidableEq L] {K : Type} [DecidableEq K]
    (M : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1RouteJ.LR → PhysicalTile 3 L) (g : L → K)
        (n : Nat) :
    (Tile.Construction.Passes.Tdn.RouteJ.routeM M n).map (relabelMove g)=
      Tile.Construction.Passes.Tdn.RouteJ.routeM (fun t => relabel g (M t)) n := by
  simp only [Tile.Construction.Passes.Tdn.RouteJ.routeM,Tile.Construction.Passes.Tdn.RouteJ.headM,
      Tile.Construction.Passes.Tdn.RouteJ.segG,
    List.map_append,List.map_flatMap,List.map_map,Function.comp_def,
        Tile.Construction.Passes.Tdn.RouteJ.mvS,relabelMove]
  rfl

/-- The complete emitted shared return body has positive bonds under any
original source spelling. Only the reference next-pass LU is discarded. -/
theorem routeBody_chain (g : Tile.Construction.Passes.Lift.Lift1RouteJ.LR → String) (n : Nat)
    (hn : 1 ≤ n) :
    BondChain (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile g) n) := by
  let tag := Tile.Construction.Passes.Tdn.RouteJ.tagR (0 : Tile.Construction.Passes.Tdn.Core.Pass)
      false
  let spell : Tile.Construction.Passes.Tdn.RouteJ.GR → String := fun x => g x.2.2
  have hr := Tile.Construction.Passes.Tdn.RouteJ.routeOK_routeRef
      (0 : Tile.Construction.Passes.Tdn.Core.Pass) false n hn
  have hc := Tile.Construction.Passes.Delay.StationParents.routeOK_bondChain
      Tile.Construction.Passes.Tdn.RouteJ.routeSys
    (canonicalIndex Tile.Construction.Passes.Tdn.RouteJ.routeSys.tileSet)
    (canonicalIndex_checkB Tile.Construction.Passes.Tdn.RouteJ.routeSys.tileSet)
    (MoveMap.relabel (G := Tile.Construction.Passes.Tdn.RouteJ.routeSys.glue) spell) _ _ hr
  have hm :
      ((Tile.Construction.Passes.Tdn.RouteJ.routeM (fun t => relabel tag t) n).map
        (MoveMap.relabel (G := Tile.Construction.Passes.Tdn.RouteJ.routeSys.glue) spell).apply)=
      Tile.Construction.Passes.Tdn.RouteJ.routeM (GlueLift.liftTile g) n := by
    change (Tile.Construction.Passes.Tdn.RouteJ.routeM (fun t => relabel tag t) n).map
        (relabelMove spell)=_
    rw [routeM_map]
    apply congrArg (fun M => Tile.Construction.Passes.Tdn.RouteJ.routeM M n)
    funext t
    rw [relabel_relabel]
    rfl
  change BondChain ((Tile.Construction.Passes.Tdn.RouteJ.routeM (fun t => relabel tag t) n).map
    (MoveMap.relabel (G := Tile.Construction.Passes.Tdn.RouteJ.routeSys.glue) spell).apply) at hc
  rw [hm,Tile.Construction.Passes.Tdn.RouteJ.routeM_split] at hc
  exact BondChain.of_append_left _ _ hc

/-- The original return body starts at the reset-tail entry, with its
complete spelled tile; the remaining route stays opaque. -/
theorem routeBody_head (g : Tile.Construction.Passes.Lift.Lift1RouteJ.LR → String) (n : Nat) :
    (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile g) n).head?=
      some (Tile.Construction.Passes.Out.BtermLiftJ.P ((31,2,
          0)+Tile.Construction.Passes.Tdn.RouteJ.sh32 ((n:ℤ)-1)),
        GlueLift.liftTile g (Tile.Construction.Passes.Tdn.RouteJ.headE
            Tile.Construction.Passes.Tdn.RouteJ.eT).t) := by
  unfold Tile.Construction.Passes.Tdn.RouteJ.routeBody
  rw [Tile.Construction.Passes.Tdn.RouteJ.map_cons_head _ _
      Tile.Construction.Passes.Tdn.RouteJ.eT_ne]
  simp only [List.head?_cons,Tile.Construction.Passes.Tdn.RouteJ.mvS,
      Tile.Construction.Passes.Tdn.RouteJ.headE_eT]

/-- The actual TDM return uses its original mode and parity spelling. -/
theorem tdm_route_chain (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p : Bool) (n : Nat)
    (hn : 1 ≤ n) :
    BondChain (Tile.Construction.Passes.Tdn.RouteJ.routeBody
      (GlueLift.liftTile (Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell j mode p)) n) :=
  routeBody_chain _ n hn

end

end Tile.Construction.Passes.Tdm.TdnParents



end

-- source: Tile.Construction.Return.KeyedReturnContact
section

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (RT tileOf refSys refStock bodyM routeM blockers luTile standTile inDir recvR)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem place_nbr (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    nbr (f.place p) (turnJ f.turn e) = f.place (nbr p e) :=
  (Tile.Construction.Intake.DeliveryLinks.place_step f p e).symm

end Tile.Construction.Return.KeyedReturnContact



end

-- source: Tile.Construction.Passes.Tdm.RouteRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (yp ym)

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

namespace ActualInput

open Tile.Construction.Passes.Lift.Lift1RouteJ (MoveR setFaceR)

open Tile.Construction.Passes.Tdn.RouteJ (shiftedT crossedGlueT bridgeTileT bridgeMovesT beforeBridgeT afterBridgeT shearGoT shearMovesT)

open Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain (GoodLabel TileGood YNoLaunch AllGood RawGood allGood_cons allGood_append rawGood_cons setFace_good)

/-- The negative shear changes bridge directions, not its label invariant. -/
theorem bridge_good (g : LR) (up : Bool) (k : Fin 7) (hg : g ≠ .launch) :
    TileGood (bridgeTileT g up k) := by
  intro e l h
  simp only [bridgeTileT] at h
  split_ifs at h <;> cases h <;> exact hg

theorem bridges_good (a b : MoveR) (g : LR) (up : Bool) (hg : g ≠ .launch) :
    AllGood (bridgeMovesT a b g up) := by
  intro m hm
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
  exact bridge_good g up k hg

theorem before_good (a : MoveR) (g : LR) (up : Bool)
    (ha : TileGood a.2) (hg : g ≠ .launch) :
    TileGood (beforeBridgeT a g up).2 :=
  setFace_good _ _ _ ha (by rintro l ⟨⟩; exact hg)

theorem after_good (a : MoveR) (g : LR) (up : Bool)
    (ha : TileGood a.2) (hg : g ≠ .launch) :
    TileGood (afterBridgeT a g up).2 :=
  setFace_good _ _ _ (setFace_good _ _ _ ha (by rintro l ⟨⟩))
    (by rintro l ⟨⟩; exact hg)

theorem go_good (oldPrev shiftedPrev : MoveR) (xs : List MoveR)
    (hraw : YNoLaunch oldPrev.2) (hprev : TileGood shiftedPrev.2)
    (hxs : RawGood xs) : AllGood (shearGoT oldPrev shiftedPrev xs) := by
  induction xs generalizing oldPrev shiftedPrev with
  | nil => simpa [shearGoT,AllGood] using hprev
  | cons cur rest ih =>
    rw [rawGood_cons] at hxs
    have hnext : TileGood (shiftedT cur).2 := hxs.1.2
    have hup : crossedGlueT oldPrev true ≠ .launch :=
      Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.crossed_ne_launch oldPrev hraw true
    have hdown : crossedGlueT oldPrev false ≠ .launch :=
      Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.crossed_ne_launch oldPrev hraw false
    simp only [shearGoT]
    split
    · rw [allGood_append,allGood_cons]
      exact ⟨⟨before_good _ _ _ hprev hup,bridges_good _ _ _ _ hup⟩,
        ih _ _ hxs.1.1 (after_good _ _ _ hnext hup) hxs.2⟩
    · split
      · rw [allGood_append,allGood_cons]
        exact ⟨⟨before_good _ _ _ hprev hdown,bridges_good _ _ _ _ hdown⟩,
          ih _ _ hxs.1.1 (after_good _ _ _ hnext hdown) hxs.2⟩
      · rw [allGood_cons]
        exact ⟨hprev,ih _ _ hxs.1.1 hnext hxs.2⟩

theorem moves_good (xs : List MoveR) (hxs : RawGood xs) :
    AllGood (shearMovesT xs) := by
  cases xs with
  | nil => simp [shearMovesT,AllGood]
  | cons first rest =>
    rw [rawGood_cons] at hxs
    exact go_good _ _ _ hxs.1.1 hxs.1.2 hxs.2

theorem annotated_tile (pr : Tile.Construction.Passes.Out.BtermLiftJ.Pt) (xs : List MoveR)
    (en : Tile.Construction.Passes.Tdn.RouteJ.EntR) (hen : en ∈
        Tile.Construction.Passes.Tdn.RouteJ.annotateR pr xs) :
    ∃ m ∈ xs, en.t=m.2 := by
  induction xs generalizing pr with
  | nil => cases hen
  | cons m rest ih =>
    simp only [Tile.Construction.Passes.Tdn.RouteJ.annotateR,List.mem_cons] at hen
    rcases hen with rfl | hen
    · exact ⟨m,List.mem_cons_self,rfl⟩
    · obtain ⟨n,hn,equal⟩ := ih _ hen
      exact ⟨n,List.mem_cons_of_mem _ hn,equal⟩

/-- Original raw-block certificates and structural shear induction exclude
sheared launch on every emitted route tile face, without a new decision table. -/
theorem tile_good (en : Tile.Construction.Passes.Tdn.RouteJ.EntR) (hen : en ∈ actualE) :
    TileGood en.t := by
  simp only [actualE,List.mem_append] at hen
  rcases hen with (((hen | hen) | hen) | hen) | hen
  · obtain ⟨m,hm,equal⟩ := annotated_tile _ _ en hen
    rw [equal]
    exact moves_good _ Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.rawT_good m hm
  · obtain ⟨m,hm,equal⟩ := annotated_tile _ _ en hen
    rw [equal]
    exact moves_good _ (Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.rawLo_good true) m
        hm
  · obtain ⟨m,hm,equal⟩ := annotated_tile _ _ en hen
    rw [equal]
    exact moves_good _ (Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.rawLo_good false) m
        hm
  · obtain ⟨m,hm,equal⟩ := annotated_tile _ _ en hen
    rw [equal]
    exact (Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.rawW_good m hm).2
  · obtain ⟨m,hm,equal⟩ := annotated_tile _ _ en hen
    rw [equal]
    exact moves_good _ Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.rawH_good m hm

end ActualInput

/-- Both recursive parser-domain restrictions come from the actual receiver,
including bridges; the reference stock's extra LU is not emitted. -/
theorem actual_receiving_domain (en : Tile.Construction.Passes.Tdn.RouteJ.EntR)
    (hen : en ∈ actualE) :
    Shallow (Tile.Construction.Passes.Tdn.RouteJ.inLabR en) ∧
      Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch
          (Tile.Construction.Passes.Tdn.RouteJ.inLabR en) := by
  have all : en ∈ Tile.Construction.Passes.Tdn.RouteJ.allE :=
      List.mem_append_left [Tile.Construction.Passes.Tdn.RouteJ.luE] hen
  have shallow := Tile.Construction.Passes.Tdn.RouteOrient.inLab_shallow en all
  refine ⟨shallow,Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.noLaunch_of_shallow _
      shallow ?_ ?_⟩
  · have labels := Tile.Construction.Passes.Tdn.RouteJ.nodup_all
    have decomposition : Tile.Construction.Passes.Tdn.RouteJ.allE=actualE ++
        [Tile.Construction.Passes.Tdn.RouteJ.luE] := rfl
    have lu : Tile.Construction.Passes.Tdn.RouteJ.inLabR
        Tile.Construction.Passes.Tdn.RouteJ.luE=LR.launch := rfl
    rw [decomposition,List.map_append,List.map_cons,List.map_nil,lu] at labels
    exact (List.nodup_append.mp labels).2.2 _ (List.mem_map_of_mem hen) _ (by simp)
  · intro n equal
    have good := ActualInput.tile_good en hen en.ind _
      (Tile.Construction.Passes.Tdn.RouteJ.inFaceR en (Tile.Construction.Passes.Tdn.RouteJ.faces_all
          en all).1)
    rw [equal] at good
    exact good rfl

/-- The source constructor calls precisely the already checked TDM spelling. -/
theorem source_spell (j : Pass) (mu p : Bool) :
    Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell j mu p=spellTM j mu p := by
  funext l
  induction l with
  | shear l k ih =>
    simp only [Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell,spellTM,ih]
  | _ => rfl

/-- Full emitted route tiles retain their original source entry. The
prospective LU in the reference route is absent from this statement. -/
theorem body_entry {L : Type} [DecidableEq L]
    (M : PhysicalTile 3 LR → PhysicalTile 3 L) (n : Nat)
    (move : PhysicalMove 3 L) (member : move ∈ Tile.Construction.Passes.Tdn.RouteJ.routeBody M n) :
    ∃ en ∈ actualE,move.2=M en.t := by
  have tail : ∀ x ∈ Tile.Construction.Passes.Tdn.RouteJ.eT,x ∈ actualE := by
    intro x hx; simp only [actualE,List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
  have lo : ∀ b,∀ x ∈ Tile.Construction.Passes.Tdn.RouteJ.eLo b,x ∈ actualE := by
    intro b x hx
    cases b <;> simp only [actualE,List.mem_append]
    · exact Or.inl (Or.inl (Or.inr hx))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
  have west : ∀ x ∈ Tile.Construction.Passes.Tdn.RouteJ.eW,x ∈ actualE := by
    intro x hx; simp only [actualE,List.mem_append]; exact Or.inl (Or.inr hx)
  have head : ∀ x ∈ Tile.Construction.Passes.Tdn.RouteJ.eH,x ∈ actualE := by
    intro x hx; simp only [actualE,List.mem_append]; exact Or.inr hx
  simp only [Tile.Construction.Passes.Tdn.RouteJ.routeBody,Tile.Construction.Passes.Tdn.RouteJ.segG,
      List.mem_append,
    List.mem_map,List.mem_flatMap] at member
  rcases member with ⟨en,hen,rfl⟩ | ⟨i,hi,⟨en,hen,rfl⟩⟩ | ⟨en,hen,rfl⟩
  · exact ⟨en,tail en hen,rfl⟩
  · refine ⟨en,?_,rfl⟩
    rcases hen with lower | we
    · exact lo _ en lower
    · exact west en we
  · exact ⟨en,head en hen,rfl⟩

/-- Rendering changes tile payloads only; segment order and all positions
are the original symbolic routeBody, including arbitrary station count. -/
theorem body_map {L K : Type} [DecidableEq L] [DecidableEq K]
    (M : PhysicalTile 3 LR → PhysicalTile 3 L)
    (F : PhysicalTile 3 L → PhysicalTile 3 K) (n : Nat) :
    (Tile.Construction.Passes.Tdn.RouteJ.routeBody M n).map (fun m => (m.1,F m.2))=
      Tile.Construction.Passes.Tdn.RouteJ.routeBody (fun t => F (M t)) n := by
  simp only [Tile.Construction.Passes.Tdn.RouteJ.routeBody,Tile.Construction.Passes.Tdn.RouteJ.segG,
      List.map_append,
    List.map_flatMap,List.map_map]
  rfl

theorem source_moves (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion) (j : Pass)
    (mu p : Bool)
    (f : Fin 4) :
    (Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.tdmRoute word j mu p).moves f=
      Tile.Construction.Passes.Tdn.RouteJ.routeBody
        (fun t =>
            Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Lift.Lift1J.relabel
            (spellTM j mu p) t))
        word.bits.length := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.moves,
      Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq,
    source_spell]
  exact body_map _ _ _

open Tile.Construction.Passes.Out.OutgoingSource

/-- The actual route endpoint is the original head gate, not the LU
appended by the reference route. This equality keeps the entire tile. -/
theorem source_gate (word : WordVersion) (j : Pass) (mu p : Bool)
    (r : Occurrence) (source : r.source=.tdmRoute word j mu p)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.localMove=(Tile.Checker.TreeStock.pos (-1) 18 (-7),
      Tile.Construction.Frames.Frozen.tile r.frame.turn
        (Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile j mu p
          (.base (.head Tile.Construction.Native.KeyData.gateIdx)))) := by
  obtain ⟨en,headLast,cell,tile⟩ := Tile.Construction.Passes.Tdn.RouteJ.gate_ent
  have endpoint : (r.source.moves r.frame.turn).getLast?=some
      (Tile.Checker.TreeStock.pos (-1) 18 (-7),
        Tile.Construction.Frames.Frozen.tile r.frame.turn
          (Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile j mu p
            (.base (.head Tile.Construction.Native.KeyData.gateIdx)))) := by
    rw [source,source_moves]
    simp only [Tile.Construction.Passes.Tdn.RouteJ.routeBody,List.getLast?_append,List.getLast?_map,
        headLast,
      Option.map_some,Option.orElse_some]
    apply congrArg some
    simp only [Tile.Construction.Passes.Tdn.RouteJ.mvS,cell,tile,
        Tile.Construction.Passes.Tdn.RouteJ.sh32,Int.mul_zero]
    apply Prod.ext
    · rfl
    · rw [Tile.Construction.Passes.Tdm.RouteRef.roleTileL_spellM]
  rw [List.getLast?_eq_getElem?,show (r.source.moves r.frame.turn).length-1=r.index.val by omega,
    List.getElem?_eq_getElem r.index.isLt] at endpoint
  exact Option.some.inj endpoint

open Tile.Simulation

open Tile.Construction.Tower.History

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Adjacent original bonds and source position uniqueness propagate the
assigned input from the source head. No inventory receiver law is assumed. -/
theorem chain_inputs (R : String → Direction 3 → Prop)
    (functional : Tile.Construction.Family.FOrientCore.Functional R)
    (xs : List Tile.Construction.Passes.Lift.PaintChain.SMove) (pred : Position 3)
    (unique : (pred::xs.map Prod.fst).Nodup)
        (chain : Tile.Construction.Passes.Lift.PaintChain.BondChain xs)
    (support : ∀ m ∈ xs,∃ d,Tile.Construction.Family.FOrientCore.OrientedBy R m.2 d)
    (base : ∀ m,xs.head?=some m → ∀ d,Tile.Construction.Family.FOrientCore.OrientedBy R m.2 d →
        nbr m.1 d=pred)
    (i : Nat) (a : Tile.Construction.Passes.Lift.PaintChain.SMove) (current : xs[i]?=some a)
    (d : Direction 3) (orientation : Tile.Construction.Family.FOrientCore.OrientedBy R a.2 d) :
    nbr a.1 d=previous pred xs i := by
  induction xs generalizing pred i with
  | nil => simp at current
  | cons first rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at current
      subst a
      exact base first rfl d orientation
    | succ i =>
      cases rest with
      | nil => simp at current
      | cons second rest =>
        obtain ⟨input,oriented⟩ := support first (List.mem_cons_self)
        obtain ⟨out,edge,positive⟩ := chain.1
        have off : out ≠ input := by
          intro same
          have backward : second.1=pred := edge.symm.trans (same ▸ base first rfl input oriented)
          apply (List.nodup_cons.mp unique).1
          exact List.mem_map.mpr ⟨second,by simp,backward⟩
        obtain ⟨label,face,face',restPositive⟩ :=
          (GluePhysics.bond_pos_iff Tile.Construction.Platform.TileNumbering.glue _ _).mp positive
        have nextBase : ∀ m,(second::rest).head?=some m → ∀ e,
            Tile.Construction.Family.FOrientCore.OrientedBy R m.2 e → nbr m.1 e=first.1 := by
          intro m hm e he
          simp only [List.head?_cons,Option.some.injEq] at hm
          subst m
          have backward := Tile.Construction.Family.FOrientCore.pair functional oriented he out
              label face face' off
          rw [←edge,←backward]
          exact nbr_nbr_opposite _ _
        have same : previous pred (first::second::rest) (i+1)=
            previous first.1 (second::rest) i := by
          cases i with
          | zero => rfl
          | succ k =>
            have bound : k < (second::rest).length := by
              have h := (List.getElem?_eq_some_iff.mp current).1
              simp only [List.length_cons] at h ⊢
              omega
            simp only [previous,List.getElem?_cons_succ,List.getElem?_eq_getElem bound,
              Option.map_some,Option.getD_some]
        rw [same]
        exact ih first.1 (List.nodup_cons.mp unique).2 chain.2
          (fun m hm => support m (List.mem_cons_of_mem _ hm)) nextBase i current

/-- The original producer is outside the entire checked route, including
its appended reference LU; restriction to the emitted body retains it. -/
theorem body_unique (j : Pass) (mu p : Bool) (n : Nat) (positive : 1≤n) :
    (Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Tdn.RouteJ.predR n)::
      (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile (spellTM j mu p)) n).map
          Prod.fst).Nodup := by
  let M : PhysicalTile 3 LR → PhysicalTile 3 String := GlueLift.liftTile (spellTM j mu p)
  have unique : ((Tile.Construction.Passes.Tdn.RouteJ.routeM M n).map Prod.fst).Nodup := by
    rw [Tile.Construction.Passes.Tdn.RouteJ.routeM_fst]
    exact (Tile.Construction.Passes.Tdn.RouteJ.cellsR_nodup n positive).map
        Tile.Construction.Passes.Out.BtermLiftJ.P_injective
  have off : Tile.Construction.Passes.Out.BtermLiftJ.P
      (Tile.Construction.Passes.Tdn.RouteJ.predR n) ∉
      (Tile.Construction.Passes.Tdn.RouteJ.routeM M n).map Prod.fst := by
    rw [Tile.Construction.Passes.Tdn.RouteJ.routeM_fst]
    intro member
    obtain ⟨c,hc,equal⟩ := List.mem_map.mp member
    exact ((Tile.Construction.Passes.Tdn.RouteJ.cellsR_off n positive c hc).2)
      (Tile.Construction.Passes.Out.BtermLiftJ.P_injective equal)
  have all : (Tile.Construction.Passes.Out.BtermLiftJ.P
      (Tile.Construction.Passes.Tdn.RouteJ.predR n)::
      (Tile.Construction.Passes.Tdn.RouteJ.routeM M n).map Prod.fst).Nodup :=
          List.nodup_cons.mpr ⟨off,unique⟩
  rw [Tile.Construction.Passes.Tdn.RouteJ.routeM_split,List.map_append] at all
  change ((Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Tdn.RouteJ.predR n)::
    (Tile.Construction.Passes.Tdn.RouteJ.routeBody M n).map Prod.fst)++_).Nodup at all
  exact (List.nodup_append.mp all).1

/-- Every original route input, including ordinal zero, points to its
actual source predecessor. The reset head is the induction base; original
positive bonds and non-repeating positions exclude reverse propagation. -/
theorem body_inputs (j : Pass) (mu p : Bool) (n : Nat) (positive : 1≤n)
    (i : Nat) (move : Tile.Construction.Passes.Lift.PaintChain.SMove)
    (current : (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile (spellTM j mu p))
        n)[i]?=some move)
    (d : Direction 3) (orientation : Tile.Construction.Family.FOrientCore.OrientedBy
      Tile.Construction.Passes.Tdm.RouteRef.RecvTMR move.2 d) :
    nbr move.1 d=previous (Tile.Construction.Passes.Out.BtermLiftJ.P
        (Tile.Construction.Passes.Tdn.RouteJ.predR n))
      (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile (spellTM j mu p)) n) i := by
  apply chain_inputs Tile.Construction.Passes.Tdm.RouteRef.RecvTMR
      Tile.Construction.Passes.Tdm.RouteDir.recvTMR_functional
    _ _ (body_unique j mu p n positive) _ _ _ i move current d orientation
  · rw [←source_spell]
    exact Tile.Construction.Passes.Tdm.TdnParents.tdm_route_chain j mu p n positive
  · intro m hm
    obtain ⟨en,hen,tile⟩ := body_entry _ _ m hm
    refine ⟨en.ind,?_⟩
    rw [tile]
    exact Tile.Construction.Passes.Tdm.RouteRef.route_oriented j mu p en
        (List.mem_append_left [Tile.Construction.Passes.Tdn.RouteJ.luE] hen)
  · intro m head input oriented
    rw [Tile.Construction.Passes.Tdm.TdnParents.routeBody_head] at head
    have eq := Option.some.inj head
    subst m
    have face : GlueLift.liftTile (spellTM j mu p) (Tile.Construction.Passes.Tdn.RouteJ.headE
        Tile.Construction.Passes.Tdn.RouteJ.eT).t
        ym=some (spellTM j mu p .resetStart) := rfl
    have known : Tile.Construction.Passes.Tdm.RouteRef.RecvTMR (spellTM j mu p .resetStart) ym := by
      refine ⟨j,mu,p,Tile.Construction.Passes.Tdn.RouteJ.headE
          Tile.Construction.Passes.Tdn.RouteJ.eT,
        Tile.Construction.Passes.Tdn.RouteJ.headE_mem
            Tile.Construction.Passes.Tdn.RouteJ.sub_allE.1,rfl,rfl⟩
    have inputEq : input=ym := by
      by_contra different
      have other := oriented.2 ym _ face (Ne.symm different)
      exact Direction.opposite_ne_self ym
        (Tile.Construction.Passes.Tdm.RouteDir.recvTMR_functional _ _ _ other known)
    rw [inputEq,Tile.Construction.Passes.Out.BtermLiftJ.nbr_P,
        Tile.Construction.Passes.Out.BtermLiftJ.mv_add]
    rfl

theorem previous_nonzero {L : Type} (pred : Position 3)
    (xs : List (PhysicalMove 3 L)) (k : Nat) (nonzero : k ≠ 0) (bound : k-1<xs.length) :
    previous pred xs k=(xs[k-1]'bound).1 := by
  cases k with
  | zero => exact (nonzero rfl).elim
  | succ k =>
    have hk : k<xs.length := by omega
    simp only [previous,Nat.add_sub_cancel,List.getElem?_eq_getElem hk,
      Option.map_some,Option.getD_some]

/-- Original route occurrences recover their complete native entry and
assigned input from their own source list, including ordinal zero. -/
theorem occurrence_entry (word : WordVersion) (j : Pass) (mu p : Bool)
    (r : Occurrence) (source : r.source=.tdmRoute word j mu p) :
    ∃ en ∈ actualE,r.tile=Tile.Construction.Frames.Frozen.tile r.frame.turn
        (Tile.Construction.Passes.Tdm.RouteRef.rTileM j mu p en) ∧
      r.inputFace=r.frame.direction en.ind ∧
      nbr r.position (r.frame.direction en.ind)=r.predecessorPosition := by
  let xs := Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile (spellTM j mu p))
      word.bits.length
  have positive : 1≤word.bits.length := by
    have h := r.nonemptyWord
    rw [source] at h
    exact List.length_pos_of_ne_nil h
  have moves : r.source.moves r.frame.turn=xs.map
      (fun m => (m.1,Tile.Construction.Frames.Frozen.tile r.frame.turn m.2)) := by
    rw [source]
    simp only [SourcePiece.moves,plainTile_eq,source_spell]
    rfl
  have length : (r.source.moves r.frame.turn).length=xs.length := by rw [moves,List.length_map]
  have bound : r.index.val<xs.length := lt_of_lt_of_eq r.index.isLt length
  let m := xs[r.index.val]'bound
  have lookup (k : Nat) (hk : k<(r.source.moves r.frame.turn).length) :
      (r.source.moves r.frame.turn)[k]'hk=
        ((xs[k]'(lt_of_lt_of_eq hk length)).1,
          Tile.Construction.Frames.Frozen.tile r.frame.turn (xs[k]'(lt_of_lt_of_eq hk
              length)).2) := by
    have same := congrArg (fun ys : List StringMove => ys[k]?) moves
    simp only [List.getElem?_map,List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem (lt_of_lt_of_eq hk length),Option.map_some,Option.some.injEq] at same
    exact same
  have move : r.localMove=(m.1,Tile.Construction.Frames.Frozen.tile r.frame.turn m.2) := lookup _ _
  obtain ⟨en,hen,tile⟩ := body_entry (GlueLift.liftTile (spellTM j mu p)) word.bits.length m
    (List.getElem_mem bound)
  have pred : r.predecessorLocal=previous (Tile.Construction.Passes.Out.BtermLiftJ.P
      (Tile.Construction.Passes.Tdn.RouteJ.predR word.bits.length))
      xs r.index.val := by
    unfold Occurrence.predecessorLocal
    split
    next zero =>
      rw [zero]
      rw [source,SourcePiece.producer]
      simp only [previous]
      rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega)]
      have cast : ((word.bits.length-1 : Nat) : Int)=(word.bits.length : Int)-1 := by omega
      funext axis
      fin_cases axis <;>
        simp [Tile.Construction.Passes.Tdn.RouteJ.predR,Tile.Construction.Passes.Tdn.RouteJ.sh32,
            Tile.Construction.Passes.Out.BtermLiftJ.P,
          Position.translate_apply,Tile.Checker.TreeStock.pos,cast] <;> ring
    next nonzero =>
      rw [lookup (r.index.val-1) (by omega)]
      rw [previous_nonzero _ _ _ nonzero (by omega)]
  have oriented : Tile.Construction.Family.FOrientCore.OrientedBy
      Tile.Construction.Passes.Tdm.RouteRef.RecvTMR m.2 en.ind := by
    rw [tile]
    exact Tile.Construction.Passes.Tdm.RouteRef.route_oriented j mu p en
        (List.mem_append_left [Tile.Construction.Passes.Tdn.RouteJ.luE] hen)
  have aligned : nbr r.localMove.1 en.ind=r.predecessorLocal := by
    rw [move,pred]
    exact body_inputs j mu p word.bits.length positive r.index.val m
      (List.getElem?_eq_getElem bound) en.ind oriented
  refine ⟨en,hen,?_,?_,?_⟩
  · change r.localMove.2=_
    rw [move,tile]
    rfl
  · change r.frame.direction (Tile.Construction.Select.Select.routeDirection r.localMove.1
      r.predecessorLocal)=_
    rw [Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ aligned]
  · change nbr (r.frame.place r.localMove.1) (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn
      en.ind)=
      r.frame.place r.predecessorLocal
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,aligned]

attribute [local irreducible] SourcePiece.moves

/-- Exactly the original fixed head gate's two faces. The source label
parameters remain outside this literal source-geometry equality. -/
theorem gate_local :
    Tile.Construction.Passes.Tdn.RouteJ.roleTileL (.base
        (.head Tile.Construction.Native.KeyData.gateIdx))=
      (fun d => if d=Tile.Checker.TreeStock.zm then some (LR.headEdge 49)
        else if d=Tile.Checker.TreeStock.zp then some LR.launch else none) := by
  funext e
  rcases e with ⟨axis,sign⟩
  fin_cases axis <;> cases sign <;> decide +kernel

/-- At the actual terminal source occurrence, the assigned face is zm.
The launch on zp stays a producing port; no launch receiver is discarded. -/
theorem gate_input_proof (word : WordVersion) (j : Pass) (mu p : Bool)
    (r : Occurrence) (source : r.source=.tdmRoute word j mu p)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.inputFace=Tile.Checker.TreeStock.zm ∧
      nbr r.position Tile.Checker.TreeStock.zm=r.predecessorPosition := by
  obtain ⟨en,hen,tile,input,neighbor⟩ := occurrence_entry word j mu p r source
  have gate := congrArg Prod.snd (source_gate word j mu p r source last)
  have native := Tile.Construction.Frames.Frozen.tile_injective r.frame.turn (tile.symm.trans gate)
  rw [←Tile.Construction.Passes.Tdm.RouteRef.roleTileL_spellM] at native
  have face : (Tile.Construction.Passes.Tdn.RouteJ.roleTileL
      (.base (.head Tile.Construction.Native.KeyData.gateIdx)) en.ind).map
      (spellTM j mu p)=some (spellTM j mu p (Tile.Construction.Passes.Tdn.RouteJ.inLabR en)) := by
    change Tile.Construction.Passes.Lift.Lift1J.relabel (spellTM j mu p)
      (Tile.Construction.Passes.Tdn.RouteJ.roleTileL (.base
          (.head Tile.Construction.Native.KeyData.gateIdx))) en.ind=_
    rw [←native]
    change (en.t en.ind).map (spellTM j mu p)=_
    rw [Tile.Construction.Passes.Tdn.RouteJ.inFaceR en
        (Tile.Construction.Passes.Tdn.RouteJ.faces_all en
      (List.mem_append_left [Tile.Construction.Passes.Tdn.RouteJ.luE] hen)).1]
    rfl
  have direction : en.ind=Tile.Checker.TreeStock.zm := by
    rw [gate_local] at face
    dsimp only at face
    split_ifs at face with back forward
    · exact back
    · simp only [Option.map_some,Option.some.injEq] at face
      have label := Tile.Construction.Passes.Tdm.RouteDir.spellTM_inj j j mu mu p p LR.launch
        (Tile.Construction.Passes.Tdn.RouteJ.inLabR en) (by trivial)
            (actual_receiving_domain en hen).1 face
      have nonlaunch := (actual_receiving_domain en hen).2
      rw [←label] at nonlaunch
      exact nonlaunch.elim
    · cases face
  have fixed : r.frame.direction Tile.Checker.TreeStock.zm=Tile.Checker.TreeStock.zm := by
    change Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn Tile.Checker.TreeStock.zm=_
    generalize r.frame.turn=f
    fin_cases f <;> rfl
  rw [direction,fixed] at input neighbor
  exact ⟨input,neighbor⟩

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1J (Pt)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR tailForkTileR westTileR middleForkTileR setFaceR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL roleTileU baseTileL bridgeRoleL crossedL tailTileL lowerTileL headTileL clearAndSetL tile2R)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion SourcePiece StringMove Occurrence plainTile plainTile_eq)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM rTileM)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Family.OwnedCore (StemIn HeadIn Sep)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Ent inLab)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (tag entsN)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM rTileM)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM rTileM)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Tdm.Core (Pass)

open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Tower.History

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Passes.Tdm.RouteRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Tdm in
open Tile.Construction.Passes.Tdm.RouteRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (yp ym) in
open Tile.Construction.Passes.Tdm.Core (Pass Mode) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR) in
open Tile.Construction.Passes.Tdm.RouteRef (spellTM) in
open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr) in
open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (MoveR setFaceR) in
open Tile.Construction.Passes.Tdn.RouteJ (shiftedT crossedGlueT bridgeTileT bridgeMovesT beforeBridgeT afterBridgeT shearGoT shearMovesT) in
open Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain (GoodLabel TileGood YNoLaunch AllGood RawGood) in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Simulation in
open Tile.Construction.Tower.History in
theorem solution :
    ∀ (word : WordVersion) (j : Pass) (mu p : Bool)
    (r : Occurrence) (source : r.source=.tdmRoute word j mu p)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length),
    r.inputFace=Tile.Checker.TreeStock.zm ∧
      nbr r.position Tile.Checker.TreeStock.zm=r.predecessorPosition :=
  @Tile.Construction.Passes.Tdm.RouteRegistration.gate_input_proof
end
