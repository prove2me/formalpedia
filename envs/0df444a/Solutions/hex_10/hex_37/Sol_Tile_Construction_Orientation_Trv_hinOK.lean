-- Prove2me | solution 1 for Tile.Construction.Orientation.Trv.hinOK
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:41:22.212141+00:00
-- url     : https://prove2.me/submissions/a26ad32e-7e32-4040-9d76-9b64b582ab51

import Definitions.hex_72.hex_cf.Def_Tile_Construction_Orientation_Trv
import Theorems.hex_cc.hex_6f.Thm_Tile_Construction_Travel_J_allShapesT
import Theorems.hex_3e.hex_d1.Thm_Tile_Construction_Passes_Lift_LftTravelReceiver_incoming_char7
import Theorems.hex_64.hex_36.Thm_Tile_Construction_Travel_TrvStationRegistration_incoming_canonical

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Seed.ColumnsTdnGenerated
section

set_option autoImplicit false

namespace Tile.Construction.Seed.ColumnsTdn

open Tile.Construction.Seed.Columns

theorem portCode_name : labelName[portCode]? = some "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]" := by decide

end Tile.Construction.Seed.ColumnsTdn



end

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Lift.Lift1JBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Reader (Role readerPos)

end Mirror

section Store

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

end Store

section Station

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint predecessor successor)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown crossesIn)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

section Shear

variable (base : LL → String)

end Shear

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

theorem faceF_mono {L L' : List Ent} (h : ∀ x ∈ L, x ∈ L') {en : Ent} {e : Direction 3}
    (hf : FaceF L en e) : FaceF L' en e := by
  rcases hf with h1 | h1 | ⟨l, hl, (⟨hp, n, hn, he⟩ | h2)⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨l, hl, Or.inl ⟨hp, n, h n hn, he⟩⟩)
  · exact Or.inr (Or.inr ⟨l, hl, Or.inr h2⟩)

theorem faceOK_sound {en : Ent} {next : Option Ent} {e : Direction 3} {L : List Ent}
    (hn : ∀ n, next = some n → n ∈ L) (h : faceOK en next e = true) : FaceF L en e := by
  unfold faceOK at h
  cases ht : en.t e with
  | none => exact Or.inl ht
  | some l =>
    rw [ht] at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact Or.inr (Or.inl h)
    · right; right
      refine ⟨l, ht, ?_⟩
      cases hp : isPriv l
      · rw [hp] at h
        simp only [Bool.false_eq_true, if_false, beq_iff_eq] at h
        exact Or.inr ⟨rfl, h⟩
      · rw [hp] at h
        simp only [if_true] at h
        cases next with
        | none => simp at h
        | some n =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact Or.inl ⟨rfl, n, hn n rfl, h.1, h.2⟩

/-- Every entry of a checked station has an admissible receiving label and
the face grammar. -/
theorem stationCk_ents {p : Parity} {b final : Bool} :
    ∀ (pred : Pt) (L : List Ent), stationCk p b final pred L = true →
      ∀ en ∈ L, inOK p b en = true ∧ ∀ e, FaceF L en e
  | _, [], _ => by simp
  | pred, [en], h => by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [stationCk, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨h.1.1, fun e => faceOK_sound (by simp) (h.1.2 e (mem_dirs e))⟩
  | pred, en :: en' :: rest, h => by
    simp only [stationCk, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h1, fun e => faceOK_sound (by simp) (h2 e (mem_dirs e))⟩
    · obtain ⟨a, b'⟩ := stationCk_ents en.c (en' :: rest) h4 x hx
      exact ⟨a, fun e => faceF_mono (fun y hy => List.mem_cons_of_mem _ hy) (b' e)⟩

attribute [local irreducible] stockG

theorem inFace_some {p : Parity} {b : Bool} {en : Ent} (h : inOK p b en = true) :
    en.t en.ind = some (inLab en) := by
  simp only [inOK, Bool.and_eq_true] at h
  have hs := h.1
  unfold inLab
  cases ht : en.t en.ind with
  | none => rw [ht] at hs; exact absurd hs (by simp)
  | some l => rfl

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Lift.Lift1J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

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

-- source: Tile.Construction.Travel.J
section

set_option autoImplicit false

namespace Tile.Construction.Travel.J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove spellW tile2L readerTileL readerPieceL startTileL startSecondTileL bridgeStartTileL northCornerTileL northRunTileL evenTerminalL oddTerminalL rawStorePieceL storeBridgeL changedStoreTileL nativeStorePieceL returnTileL returnBridgeL changedReturnTileL nativeReturnPathL evenLoTailL oddLoTailL changedLoTileL loPieceL nativeReturnPieceL nativeStationPieceL guideTileL guidePieceL forkTileL stationPieceL)

section Mirror

open Tile.Construction.Travel.TrvReader (Role readerPos)

end Mirror

section Station

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF faceF_mono faceOK_sound stationCk_ents inFace_some guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

attribute [local irreducible] stockG

theorem ShapeFacts.ent {p : Parity} {b w : Bool} (hF : ShapeFacts p b w) :
    ∀ en ∈ entsT p b w, inOK p b en = true ∧ ∀ e, FaceF (entsT p b w) en e :=
  stationCk_ents parentC _ (hF.ck false)

theorem inFace_some {p : Parity} {b : Bool} {en : Ent} (h : inOK p b en = true) :
    en.t en.ind = some (inLab en) := by
  simp only [inOK, Bool.and_eq_true] at h
  have hs := h.1
  unfold inLab
  cases ht : en.t en.ind with
  | none => rw [ht] at hs; exact absurd hs (by simp)
  | some l => rfl

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (relabel_relabel)

theorem spellG_tag (p : Parity) (s : State) (b : Bool) (l : LL) :
    spellG (tag p s b l) = spellT p s b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | _ => rfl

theorem spellG_comp_tag (p : Parity) (s : State) (b : Bool) :
    spellG ∘ tag p s b = spellT p s b := funext (spellG_tag p s b)

section Route

open Tile.Construction.Travel.TrvRoute (point prior)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Family.SelectKeyedRoute (Port Phase Role sourceFaces)

end Route

section RouteJ

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces)

open Tile.Construction.Passes.Out.BtermLiftJ (blockersL cellsM luTile luEntry toMove sh bodyM headCell)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Seams

open Tile.Construction.Travel.TrvKey (Key Mode receiver)

open Tile.Construction.Travel.TrvRoute (nextLaunch trvLaunch tdnLaunch resetStart)

end Seams

end Tile.Construction.Travel.J



end

-- source: Tile.Construction.Prefix.ReaderCensus
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderCensus

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Labels.Inventory (r5Inventory Fam)

open Tile.Construction.Family.AlphabetPresenter (NoZFace)

open Tile.Construction.Family.AlphabetPresenter.NP (Stem Sep)

section Race

open Tile.Construction.Race.Race55Source

end Race

section Ret

open Tile.Construction.Return.Source

end Ret

section Z10B

end Z10B

/-- The frame-`j` launch spelled by `Tile.Construction.Family.F0TaggedCore.render` is the target. -/
theorem render_tgt (j : Fin 4) :
    Tile.Construction.Family.F0TaggedCore.render
        ("c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]", j) = tgt j := by
  fin_cases j <;> decide

end Tile.Construction.Prefix.ReaderCensus



end

-- source: Tile.Construction.Passes.Delay.SpellFaithful2
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellFaithful2

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

section Tdn

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (spellT GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

end Tdn

section Travel

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

end Travel

section Bterm

open Tile.Construction.Family.SelectKeyedRoute (Port spell launchSpell stem parityName keyName phaseName)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

@[simp] theorem toString_str (s : String) : toString s = s := rfl

end Bterm

section CdRet

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Family.FrameAction (dirPerm)

end CdRet

section LiftStation

open Tile.Construction.Passes.Lift.Lift1J (GLab LL spellG spellC spellW baseL tag tag' ents stockG ctxTiles t0Tile globSys isCur)

open Tile.Construction.Passes.Lift.Lft1Control (State step written stateName finalKey renderStateName StateName renderFinalKey)

end LiftStation

section TrvStation

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag tag' entsT stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur)

open Tile.Construction.Travel.TrvControl (State step written stateName finalKey renderStateName StateName renderFinalKey FinalKey)

theorem trv_name_head (x : State) : ∃ rest,
    (Tile.Construction.Travel.TrvControl.sourceStateName x).toList =
      'T' :: 'R' :: 'V' :: '.' :: rest := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  rcases stateName x with i | m | k
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩
  · cases m <;> exact ⟨_, by simp [renderStateName]; exact rfl⟩
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩

theorem trv_keyName_head (k : Tile.Construction.Travel.TrvKey.Key) : ∃ rest,
    (Tile.Construction.Travel.TrvKey.keyName k).toList = 'T' :: 'R' :: 'V' :: rest := by
  cases k <;> exact ⟨_, by simp [Tile.Construction.Travel.TrvKey.keyName]; exact rfl⟩

end TrvStation

end Tile.Construction.Passes.Delay.SpellFaithful2



end

-- source: Tile.Construction.Travel.TrvStationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag entsT dirG allShapesT inFace_some spellG_comp_tag)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab isPriv dirF FaceF relabel_relabel relabelMove)

theorem strTile_eq (p : Parity) (s : State) (b : Bool) (en : Ent) :
    strTile p s b en = relabel spellG (relabel (tag p s b) en.t) := by
  rw [relabel_relabel, spellG_comp_tag]
  rfl

/-- The receiving face of an entry carries a label. -/
theorem in_some (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) : (strTile p s b en en.ind).isSome = true := by
  have h := inFace_some ((allShapesT p b (written s b)).ent en hen).1
  simp only [strTile, relabel, h, Option.map_some, Option.isSome_some]

end Tile.Construction.Travel.TrvStationOrient



end

-- source: Tile.Construction.Travel.TrvLabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvLabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State StateName renderStateName stateName)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort paritySpell)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (GLab spellG spellT baseT dirG portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (LL dirF)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

open Tile.Construction.Travel.TrvStationOrient (EndsBr)

theorem char7_eq {c c' : Char} {L : String} (h : Char7 c L) (h' : Char7 c' L) : c = c' := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  rw [hr] at hr'
  simp only [List.cons.injEq] at hr'
  exact hr'.2.2.2.2.2.2.2.1

theorem reset_c7 (p : Parity) (q : State) : Char7 'r' (resetStartSpell p q) := by
  dsimp only [Char7, resetStartSpell]; simp []

/-- Every non-launch port label is keyed by its route key. -/
theorem port_keyed (p : Parity) (k : Key) (π : Port) (hπ : π ≠ .launch) :
    ∃ base, portSpell p k π = Tile.Construction.Travel.TrvRoute.keyed k base := by
  cases π with
  | launch => exact absurd rfl hπ
  | tailEdge i => exact ⟨_, rfl⟩
  | tailFork => exact ⟨_, rfl⟩
  | resetLower f => cases f <;> exact ⟨_, rfl⟩
  | lowerEdge f i => cases f <;> exact ⟨_, rfl⟩
  | resetWestIn => exact ⟨_, rfl⟩
  | westEdge i => exact ⟨_, rfl⟩
  | resetArrive => exact ⟨_, rfl⟩
  | resetUpper => exact ⟨_, rfl⟩
  | headEdge i => exact ⟨_, rfl⟩

/-- The three spelling classes of a canonical station label. -/
theorem station_class (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT γ =
    true) :
    (∃ g, spellG γ = northPortSpell g) ∨
    (∃ p x g, spellG γ = guidePortSpell p x g) ∨
    (dirG γ = ym ∧ ∃ p x, spellG γ = resetStartSpell p x) := by
  rcases γ with ⟨p, x, l⟩ | ⟨p, s, b, l⟩
  · cases l with
    | lo nxt n => exact Or.inl ⟨.lo p x n, rfl⟩
    | ln e => exact Or.inl ⟨.ln p x e, rfl⟩
    | bi => exact Or.inl ⟨.bi p x, rfl⟩
    | cp => exact Or.inl ⟨.cp p x, rfl⟩
    | branch b' => exact Or.inl ⟨.branch p x b', rfl⟩
    | q b' => exact Or.inl ⟨.q p x b', rfl⟩
    | d b' => exact Or.inl ⟨.d p x b', rfl⟩
    | sa b' => exact Or.inl ⟨.sa p x b', rfl⟩
    | guide g => exact Or.inr (Or.inl ⟨p, x, baseT.guidePortT g, rfl⟩)
    | reset => exact Or.inr (Or.inr ⟨rfl, p, x, rfl⟩)
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonT,
        Tile.Construction.Passes.Lift.Lift1J.isCur])
  · cases l with
    | store e => exact Or.inl ⟨.store (Tile.Construction.Travel.TrvSpelling.transitionOf p s b)
        (baseT.storeEdgeT e), rfl⟩
    | northPath n => exact Or.inl ⟨.northPath (Tile.Construction.Travel.TrvSpelling.transitionOf p s
        b) n, rfl⟩
    | evenJog e => exact Or.inl ⟨.evenJog (Tile.Construction.Travel.TrvSpelling.transitionOf p s b)
        e, rfl⟩
    | evenDrop e => exact Or.inl ⟨.evenDrop (Tile.Construction.Travel.TrvSpelling.transitionOf p s
        b) e, rfl⟩
    | oddRepair n => exact Or.inl ⟨.oddRepair (Tile.Construction.Travel.TrvSpelling.transitionOf p s
        b) n, rfl⟩
    | returnPath n => exact Or.inl ⟨.returnPath (Tile.Construction.Travel.TrvSpelling.transitionOf p
        s b) n, rfl⟩
    | bridge k o => exact Or.inl ⟨.bridge (Tile.Construction.Travel.TrvSpelling.transitionOf p s b)
        k o, rfl⟩
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonT,
        Tile.Construction.Passes.Delay.SpellFaithful2.privBase])

end Tile.Construction.Travel.TrvLabelDir



end

-- source: Tile.Construction.Travel.TrvComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces Phase)

open Tile.Construction.Travel.J (GLab spellG dirG portSpell spellRL portRL tail0RL entsT tag outRouteRL trvRoute allShapesT inFace_some)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove relabel_relabel inLab)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir recvR RT tileOf toMove bodyM tailPiece segPiece headPiece segsM sh)

open Tile.Construction.Travel.TrvStationOrient (strTile strTile_eq EndsBr rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir NotBr)

theorem recvR_of_inPort (r : Role) : recvR (inPort r) = .role r := by
  cases r with
  | tailRest i => rfl
  | tailFork => rfl
  | lower ph i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega
  | west i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega
  | middleFork => rfl
  | head i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega

theorem role_in (p : Parity) (k : Key) (r : Role) :
    roleTile p k r (inR r) = some (portSpell p k (inPort r)) := by
  have h := Tile.Construction.Passes.Out.BtermLiftJ.recv_face (inPort r)
  rw [recvR_of_inPort] at h
  simp only [roleTile, relabel, inR]
  change (sourceFaces r (inDir (inPort r))).map (portSpell p k) = _
  rw [show sourceFaces r (inDir (inPort r)) = some (inPort r) from h]
  rfl

theorem tail0_ym (p : Parity) (k : Key) :
    tail0Tile p k ym = some (Tile.Construction.Travel.TrvRoute.resetStart p k) := rfl

end Tile.Construction.Travel.TrvComponentOrient



end

-- source: Tile.Construction.Travel.TrvStationInverse
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationInverse

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvSpelling (northPortSpell guidePortSpell resetStartSpell)

open Tile.Construction.Travel.TrvKey (Key)

open Tile.Construction.Family.SelectKeyedRoute (Role Port)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG recvTile allShapesT ShapeFacts portSpell)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab inFace_some inOK isPriv)

open Tile.Construction.Travel.TrvStationOrient (strTile strTile_eq rot)

open Tile.Construction.Travel.TrvComponentOrient (Oriented FrameSafe roleTile tail0Tile tail0_ym inR role_in inPort)

open Tile.Construction.Travel.TrvLabelDir (RecvDir station_class char7_eq)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

/-- No keyed-route role is entered at the `launch` port: `inPort` is a
tail, lower, west, arrive or head port. -/
theorem inPort_ne_launch (r : Role) : inPort r ≠ Port.launch := by
  cases r with
  | tailRest i => simp [inPort]
  | tailFork => simp [inPort]
  | lower ph i => by_cases h : i.val = 0 <;> simp [inPort, h]
  | west i => by_cases h : i.val = 0 <;> simp [inPort, h]
  | middleFork => simp [inPort]
  | head i => by_cases h : i.val = 0 <;> simp [inPort, h]

end Tile.Construction.Travel.TrvStationInverse



end

-- source: Tile.Construction.Family.FReceivingCompat
section

set_option autoImplicit false

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Tdn.Core (Pass)

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Tdn.Core (Pass)

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvLabelDir (Char7 char7_eq)

open Tile.Construction.Travel.TrvStationOrient (EndsBr)

attribute [local irreducible] NoL

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvLabelDir (Char7 port_keyed)

open Tile.Construction.Travel.TrvStationOrient (EndsBr)

open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn)

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

theorem trv_name_hasV (s : Tile.Construction.Travel.TrvControl.State) :
    'V' ∈ (Tile.Construction.Travel.TrvControl.sourceStateName s).toList := by
  obtain ⟨r, hr⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.trv_name_head s
  rw [hr]
  simp

theorem trv_private_name_hasV (p : Tile.Construction.Travel.J.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    'V' ∈ (Tile.Construction.Travel.TrvSpelling.sourceStateName p s).toList := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.sourceStateName]
  simp only [String.toList_append, List.mem_append,
    trv_name_hasV, or_true]

theorem trv_tuple_hasV (tr : Tile.Construction.Travel.TrvSpelling.Transition) :
    'V' ∈ (Tile.Construction.Travel.TrvSpelling.transitionTuple tr).toList := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.transitionTuple]
  simp only [String.toList_append, List.mem_append,
    trv_private_name_hasV, or_true, true_or]

theorem trv_north_hasV (g : Tile.Construction.Travel.TrvSpelling.NorthPort) :
    'V' ∈ (Tile.Construction.Travel.TrvSpelling.northPortSpell g).toList := by
  cases g <;>
    dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell,
      Tile.Construction.Travel.TrvSpelling.northBase] <;>
    simp only [String.toList_append, List.mem_append,
      trv_private_name_hasV, trv_tuple_hasV, or_true, true_or]

theorem trv_guide_hasV (p : Tile.Construction.Travel.J.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (g :
        Tile.Construction.Travel.TrvSpelling.GuidePort) :
    'V' ∈ (Tile.Construction.Travel.TrvSpelling.guidePortSpell p s g).toList := by
  cases g <;>
    dsimp only [Tile.Construction.Travel.TrvSpelling.guidePortSpell] <;>
    simp only [String.toList_append, List.mem_append,
      trv_name_hasV, or_true, true_or]

theorem trv_key_hasV (k : Tile.Construction.Travel.TrvKey.Key) :
    'V' ∈ (Tile.Construction.Travel.TrvKey.keyName k).toList := by
  obtain ⟨r, hr⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.trv_keyName_head k
  rw [hr]
  simp

theorem trv_keyed_hasV (k : Tile.Construction.Travel.TrvKey.Key) (base : String) :
    'V' ∈ (Tile.Construction.Travel.TrvRoute.keyed k base).toList := by
  dsimp only [Tile.Construction.Travel.TrvRoute.keyed]
  simp only [String.toList_append, List.mem_append, trv_key_hasV, or_true]

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.FOrientCore (Functional Safe OrientedBy)

end Tile.Construction.Family.FReceivingCompat



end

-- source: Tile.Construction.Orientation.ResidueGate
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.ResidueGate

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead)

open Tile.Construction.Orientation.Cone (ConeLaw ZmClosed PortFace)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The seed port label of side `k` is the framed odd Q6SER HEAD launch. -/
theorem port_eq (k : Fin 4) :
    Tile.Construction.Seed.Inventory.runtimeLabel (Tile.Construction.Seed.ColumnsTdn.portCode, k) =
      Tile.Construction.Frames.Frozen.label k Tile.Construction.Labels.DRPString.portLabel := by
  have hname : Tile.Construction.Seed.Inventory.labelName
      Tile.Construction.Seed.ColumnsTdn.portCode =
      "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]" := by
    simp only [Tile.Construction.Seed.Inventory.labelName,
        Tile.Construction.Seed.ColumnsTdn.portCode_name, Option.getD_some]
  rw [Tile.Construction.Seed.Inventory.runtimeLabel, hname]
  exact Tile.Construction.Prefix.ReaderCensus.render_tgt k

end Tile.Construction.Orientation.ResidueGate



end

-- source: Tile.Construction.Travel.TrvStationRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationRegistration

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym yp xm xp zm zp)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG allShapesT)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel inLab inOK inFace_some)

open Tile.Construction.Travel.TrvStationOrient (strTile strTile_eq rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir station_class char7_eq)

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- Actual source membership determines the full incoming spelling. -/
theorem incoming_face (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) :
    strTile p s b en en.ind = some (spellG (tag p s b (inLab en))) := by
  rw [strTile_eq]
  simp only [relabel, inFace_some ((allShapesT p b (written s b)).ent en hen).1,
    Option.map_some]

/-- The original receiving domain excludes reset and has the TRV marker. -/
theorem incoming_hasV (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) :
    'V' ∈ (spellG (tag p s b (inLab en))).toList := by
  rcases station_class _ (incoming_canonical p s b en hen) with
    ⟨g, hg⟩ | ⟨q, x, g, hg⟩ | ⟨_, q, x, hg⟩
  · rw [hg]; exact Tile.Construction.Family.FReceivingCompat.trv_north_hasV g
  · rw [hg]; exact Tile.Construction.Family.FReceivingCompat.trv_guide_hasV q x g
  · have hc := Tile.Construction.Travel.TrvLabelDir.reset_c7 q x
    rw [← hg] at hc
    rcases Tile.Construction.Passes.Lift.LftTravelReceiver.incoming_char7 p s b en hen with h | h | h <;>
      exact (absurd (char7_eq h hc) (by decide))

theorem framed_incoming_face (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (f : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f (strTile p s b en) (rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (spellG (tag p s b (inLab en)))) := by
  rw [Tile.Construction.Frames.Frozen.tile_apply]
  simp only [rot, Equiv.symm_apply_apply, incoming_face p s b en hen, Option.map_some]

namespace SourceGrammar

end SourceGrammar

namespace QueryHeads

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

namespace Z10Source

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10Source

end QueryHeads

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Family.Inventory.stock Tile.Construction.Family.Family.stock

namespace ResetReceiver

open Tile.Construction.Travel.TrvComponentOrient

open Tile.Construction.Family.FOrientCore

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

end ResetReceiver

namespace SourceRoute

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.Lift1J (LL stepOK stationCk readGuardC exitGuardC exitDir exitCell exitLab)

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P mv dirs)

open Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

end

end SourceRoute

end Tile.Construction.Travel.TrvStationRegistration



end

-- source: Tile.Construction.Orientation.Trv
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedVariables false

namespace Tile.Construction.Orientation.Trv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step finalKey initial)

open Tile.Construction.Travel.TrvKey (Key)

open Tile.Construction.Family.SelectKeyedRoute (Port Role)

open Tile.Construction.Passes.Lift.Lift1J (Ent)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem tileRaw_station (f : Fin 4) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : EnOk p s b en)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvStationOrient.strTile p s b en))) :
    tileRaw (.station f p s b en hen hmem) =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvStationOrient.strTile p s
          b en) := rfl

theorem tileRaw_role (f : Fin 4) (p : Parity) (k : Key) (r : Role)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.roleTile p k r))) :
    tileRaw (.role f p k r hmem) =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvComponentOrient.roleTile p
          k r) := rfl

theorem tileRaw_tail (f : Fin 4) (p : Parity) (k : Key)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k))) :
    tileRaw (.tail f p k hmem) =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvComponentOrient.tail0Tile
          p k) := rfl

theorem input_station (f : Fin 4) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : EnOk p s b en)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvStationOrient.strTile p s b en))) :
    input (.station f p s b en hen hmem) = Tile.Construction.Travel.TrvStationOrient.rot f en.ind :=
        rfl

theorem input_role (f : Fin 4) (p : Parity) (k : Key) (r : Role)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.roleTile p k r))) :
    input (.role f p k r hmem) = Tile.Construction.Travel.TrvStationOrient.rot f
        (Tile.Construction.Travel.TrvComponentOrient.inR r) :=
  rfl

theorem input_tail (f : Fin 4) (p : Parity) (k : Key)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k))) :
    input (.tail f p k hmem) = Tile.Construction.Travel.TrvStationOrient.rot f ym := rfl

/-- A frame sends the source face `d` to the framed face `rot f d`, with the framed label. -/
theorem frozen_face (f : Fin 4) (T : PhysicalTile 3 String) (d : Direction 3) :
    Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Travel.TrvStationOrient.rot f d) =
      (T d).map (Tile.Construction.Frames.Frozen.label f) := by
  change Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow f.val) d) = _
  rw [Tile.Construction.Frames.Frozen.tile_apply, Equiv.symm_apply_apply]

/-- Framing preserves nonblankness of a face. -/
theorem frozen_isSome (f : Fin 4) (T : PhysicalTile 3 String) (d : Direction 3) :
    (Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Travel.TrvStationOrient.rot f
        d)).isSome = (T d).isSome := by
  rw [frozen_face, Option.isSome_map]

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .station f p s b en hen _ => by
      rw [tileRaw_station, input_station, frozen_isSome]
      exact Tile.Construction.Travel.TrvStationOrient.in_some p s b en hen.out
  | .role f p k r _ => by
      rw [tileRaw_role, input_role, frozen_isSome,
          Tile.Construction.Travel.TrvComponentOrient.role_in p k r]
      rfl
  | .tail f p k _ => by
      rw [tileRaw_tail, input_tail, frozen_isSome,
          Tile.Construction.Travel.TrvComponentOrient.tail0_ym]
      rfl

theorem portLabel_noV : 'V' ∉ (Tile.Construction.Labels.DRPString.portLabel).toList := by decide

theorem suffix_noV (j : Fin 4) : 'V' ∉ (Tile.Construction.Frames.Frozen.suffix j).toList := by
  fin_cases j <;> decide

theorem label_noV {x : String} (h : 'V' ∉ x.toList) (j : Fin 4) :
    'V' ∉ (Tile.Construction.Frames.Frozen.label j x).toList := by
  unfold Tile.Construction.Frames.Frozen.label
  rw [String.toList_append, List.mem_append, not_or]
  exact ⟨h, suffix_noV j⟩

theorem label_hasV {x : String} (h : 'V' ∈ x.toList) (j : Fin 4) :
    'V' ∈ (Tile.Construction.Frames.Frozen.label j x).toList := by
  unfold Tile.Construction.Frames.Frozen.label
  rw [String.toList_append]
  exact List.mem_append_left _ h

/-- A seed port label never carries `V`. -/
theorem portP_noV {l : String} (h : Tile.Construction.Seed.RootedNative.portP l) : 'V' ∉
    l.toList := by
  obtain ⟨k, rfl⟩ := h
  rw [Tile.Construction.Orientation.ResidueGate.port_eq k]
  exact label_noV portLabel_noV k

theorem reset_hasV (p : Parity) (k : Key) :
    'V' ∈ (Tile.Construction.Travel.TrvRoute.resetStart p k).toList := by
  unfold Tile.Construction.Travel.TrvRoute.resetStart
  simp [Tile.Construction.Family.FReceivingCompat.trv_key_hasV k]

theorem port_hasV (p : Parity) (k : Key) (π : Port) (hπ : π ≠ .launch) :
    'V' ∈ (Tile.Construction.Travel.J.portSpell p k π).toList := by
  obtain ⟨base, hb⟩ := Tile.Construction.Travel.TrvLabelDir.port_keyed p k π hπ
  rw [hb]
  exact Tile.Construction.Family.FReceivingCompat.trv_keyed_hasV k base

/-- **No source input is a seed port face.** -/
theorem hinOK_proof : ∀ s : Src, ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw s) (input s)
  | .station f p s b en hen hmem => by
      rintro ⟨hz, l, hl, hport⟩
      rw [← hz, tileRaw_station, input_station,
        Tile.Construction.Travel.TrvStationRegistration.framed_incoming_face p s b en hen.out f]
            at hl
      have hlab : l = Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Travel.J.spellG (tag p s b (Tile.Construction.Passes.Lift.Lift1J.inLab
              en))) := (Option.some.inj hl).symm
      refine portP_noV hport ?_
      rw [hlab]
      exact label_hasV (Tile.Construction.Travel.TrvStationRegistration.incoming_hasV p s b en
          hen.out) f
  | .role f p k r hmem => by
      rintro ⟨hz, l, hl, hport⟩
      rw [← hz, tileRaw_role, input_role, frozen_face,
        Tile.Construction.Travel.TrvComponentOrient.role_in p k r] at hl
      have hlab : l = Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Travel.J.portSpell p k
              (Tile.Construction.Travel.TrvComponentOrient.inPort r)) :=
        (Option.some.inj hl).symm
      refine portP_noV hport ?_
      rw [hlab]
      exact label_hasV
        (port_hasV p k _ (Tile.Construction.Travel.TrvStationInverse.inPort_ne_launch r)) f
  | .tail f p k hmem => by
      rintro ⟨hz, l, hl, hport⟩
      rw [← hz, tileRaw_tail, input_tail, frozen_face,
        Tile.Construction.Travel.TrvComponentOrient.tail0_ym] at hl
      have hlab : l = Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Travel.TrvRoute.resetStart p k) :=
        (Option.some.inj hl).symm
      refine portP_noV hport ?_
      rw [hlab]
      exact label_hasV (reset_hasV p k) f

open Tile.Construction.Passes.Fan.StructuralGuide (thisPoint prevPoint nextPoint toward)

open Tile.Construction.Passes.Lift.Lft1Guide (incoming outgoing)

open Tile.Construction.Travel.TrvSpelling (resetStartSpell resetTokenSpell paritySpell)

open Tile.Construction.Family.OwnedCore (Sep StemIn StemGrammar HeadIn Free)

end Tile.Construction.Orientation.Trv



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.Trv in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Travel.TrvControl (State written step finalKey initial) in
open Tile.Construction.Travel.TrvKey (Key) in
open Tile.Construction.Family.SelectKeyedRoute (Port Role) in
open Tile.Construction.Passes.Lift.Lift1J (Ent) in
open Tile.Construction.Travel.J (GLab entsT tag dirG spellG) in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank) in
theorem solution :
    ∀ s : Src, ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw s) (input s) :=
  @Tile.Construction.Orientation.Trv.hinOK_proof
end
