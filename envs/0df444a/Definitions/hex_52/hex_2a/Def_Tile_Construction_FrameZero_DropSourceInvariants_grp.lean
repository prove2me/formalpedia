-- Prove2me | Definitions.hex_52.hex_2a.Def_Tile_Construction_FrameZero_DropSourceInvariants_grp
-- name    : Tile_Construction_FrameZero_DropSourceInvariants_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-24T16:48:16.339642+00:00
-- url     : https://prove2.me/theorems/522a649f-f60c-4f93-906f-1d9bb4fa3ef0
-- title:
--   FrameZero.DropSourceInvariants and 4 more modules
-- statement:
--   Definition layer of 5 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.FrameZero.ProbeTailRouteProbeChain`, `Tile.Construction.FrameZero.ProbeTailOwnFibre`, `Tile.Construction.FrameZero.ProbeTailProbeMappedCore`, `Tile.Construction.FrameZero.ProbeTailRepairFibre`, `Tile.Construction.FrameZero.DropSourceInvariants`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/ProbeTailRouteProbeChain.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/ProbeTailOwnFibre.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/ProbeTailProbeMappedCore.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/ProbeTailRepairFibre.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/DropSourceInvariants.lean

import Definitions.hex_22.hex_76.Def_Tile_Construction_Probe_TailRouteProbeDecoder
import Definitions.hex_b5.hex_df.Def_Tile_Construction_FrameZero_ApexSeamCatalog
import Definitions.hex_5b.hex_d8.Def_Tile_Construction_FrameZero_Drop
import Definitions.hex_eb.hex_1f.Def_Tile_Construction_Prefix_ProbeTailRouteProbeGeom
import Init.Data.String.Lemmas.Pattern.TakeDrop.String

-- source: Tile.Construction.FrameZero.ProbeTailRouteProbeChain
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailRouteProbeChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeTailRouteProbeGeom

open Tile.Construction.Probe.TailRouteProbeDecoder

open Tile.Construction.Prefix.ProbeState (State step)

open Tile.Construction.Prefix.ProbeReader (Parity Label NorthPort GuidePort Transition transition rawTile readerPiece readerPos)

open Tile.Construction.Prefix.ProbeStore (tile2 startTile startSecondTile bridgeStartTile northCornerTile northRunTile northRunCount sourceStartY sourceStoreY storeX evenTerminal oddTerminal rawStorePiece)

open Tile.Construction.Prefix.ProbeNativeReturn (returnPoints returnPoint returnTile evenLoTail oddLoTail)

open Tile.Construction.Prefix.ProbeStationShift (northShift storeBridge shiftedStoreTile shiftedStorePiece returnBridge crossesDown crossesIn shiftedReturnTile shiftedReturnPiece shiftedLoTail)

open Tile.Construction.Prefix.ProbeGuide (guideTile guidePiece incoming outgoing)

open Tile.Construction.Prefix.ProbeStation (nativeLoTile resetKey forkTile stationPiece nativePiece)

abbrev Move := PhysicalMove 3 Label

/-- The typed station stock. -/
abbrev TS : Finset T3 := Tile.Construction.Prefix.ProbeFamily.stationFamily.stock

/-- `v` is the decoded receiver of `l`, which it carries on face `f`. -/
def Recv (v : T3) (f : Direction 3) (l : Label) : Prop :=
  rcv l = some v ∧ rface l = f ∧ v f = some l

theorem flatMap_eq_map {α β : Type} (l : List α) (f : α → List β) (g : α → β)
    (h : ∀ a ∈ l, f a = [g a]) : l.flatMap f = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.flatMap_cons, h a List.mem_cons_self, List.map_cons,
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      rfl

theorem map_finRange_val {β : Type} (n : ℕ) (f : ℕ → β) :
    (List.finRange n).map (fun i => f i.val) = (List.range n).map f := by
  apply List.ext_getElem <;> simp

section Pieces

variable (p : Parity) (s : State) (b : Bool)

/-- Start of the store (three or four tiles), unchanged by the shift. -/
def startL : List Move :=
  if p then
    [(pos 0 (sourceStartY b) 0, startTile p s b),
     (pos (-1) (sourceStartY b) 0, startSecondTile p s b),
     (pos (-1) (sourceStartY b) 1, bridgeStartTile p s b),
     (pos (-1) (sourceStartY b) 2, northCornerTile p s b)]
  else
    [(pos 0 (sourceStartY b) 0, startTile p s b),
     (pos 0 (sourceStartY b) 1, bridgeStartTile p s b),
     (pos 0 (sourceStartY b) 2, northCornerTile p s b)]

/-- Cell of run tile `i`. -/
def runP (i : ℕ) : Position 3 := pos (storeX p) (sourceStartY b + 1 + (i : ℤ)) 2

/-- The north run. -/
def runL : List Move :=
  (List.range (kOf (transition p s b))).map fun i => (runP p b i, runNF (transition p s b) i)

/-- The terminal, shifted one step north. -/
def termL : List Move :=
  if p then
    [(pos (-1) (sourceStoreY (step s b).1 + 1) 2, termNF (transition p s b)),
     (pos (-1) (sourceStoreY (step s b).1 + 1) 1,
        tile2 zp (.north (.oddRepair (transition p s b) 0)) xp
          (.north (.oddRepair (transition p s b) 1))),
     (pos 0 (sourceStoreY (step s b).1 + 1) 1,
        tile2 xm (.north (.oddRepair (transition p s b) 1)) xp
          (.north (.oddRepair (transition p s b) 2))),
     (pos 1 (sourceStoreY (step s b).1 + 1) 1,
        tile2 xm (.north (.oddRepair (transition p s b) 2)) xp
          (.north (.oddRepair (transition p s b) 3))),
     (pos 2 (sourceStoreY (step s b).1 + 1) 1,
        tile2 xm (.north (.oddRepair (transition p s b) 3)) zm
          (.north (.oddRepair (transition p s b) 4))),
     (pos 2 (sourceStoreY (step s b).1 + 1) 0,
        tile2 zp (.north (.oddRepair (transition p s b) 4)) xp
          (.north (.returnPath (transition p s b) 0)))]
  else
    [(pos 0 (sourceStoreY (step s b).1 + 1) 2, termNF (transition p s b)),
     (pos 1 (sourceStoreY (step s b).1 + 1) 2,
        tile2 xm (.north (.evenJog (transition p s b) 0)) xp
          (.north (.evenJog (transition p s b) 1))),
     (pos 2 (sourceStoreY (step s b).1 + 1) 2,
        tile2 xm (.north (.evenJog (transition p s b) 1)) zm
          (.north (.evenDrop (transition p s b) 0))),
     (pos 2 (sourceStoreY (step s b).1 + 1) 1,
        tile2 zp (.north (.evenDrop (transition p s b) 0)) zm
          (.north (.evenDrop (transition p s b) 1))),
     (pos 2 (sourceStoreY (step s b).1 + 1) 0,
        tile2 zp (.north (.evenDrop (transition p s b) 1)) xp
          (.north (.returnPath (transition p s b) 0)))]

theorem northShift_at (y x z : ℤ) : northShift y (pos x y z) = pos x (y + 1) z := by
  simp [northShift, pos]

/-- **Normal form of the shifted store.** -/
theorem store_eq :
    shiftedStorePiece p s b = startL p s b ++ runL p s b ++ storeBridge p s b :: termL p s b := by
  have hlt := start_lt b (step s b).1
  have hk := run_count b (step s b).1
  have hrun : ((List.finRange (northRunCount b (step s b).1)).map fun i =>
      (pos (storeX p) (sourceStartY b + 1 + (i.val : ℤ)) 2, northRunTile p s b i)).flatMap
        (fun (qt : Position 3 × T3) =>
          if qt.1 = pos (storeX p) (sourceStoreY (step s b).1) 2 then
            [storeBridge p s b, (northShift (sourceStoreY (step s b).1) qt.1,
              shiftedStoreTile p s b qt.1 qt.2)]
          else [(northShift (sourceStoreY (step s b).1) qt.1,
              shiftedStoreTile p s b qt.1 qt.2)]) = runL p s b := by
    rw [List.flatMap_map, flatMap_eq_map _ _
      (fun i : Fin (northRunCount b (step s b).1) =>
        (runP p b i.val, runNF (transition p s b) i.val))]
    · exact map_finRange_val _ (fun i => (runP p b i, runNF (transition p s b) i))
    · intro i _
      have hi := i.isLt
      have hne : ¬ pos (storeX p) (sourceStartY b + 1 + (i.val : ℤ)) 2 =
          pos (storeX p) (sourceStoreY (step s b).1) 2 := by
        rw [pos_eq_iff]
        have : (i.val : ℤ) < northRunCount b (step s b).1 := by exact_mod_cast hi
        omega
      simp only [hne, ↓reduceIte, List.cons.injEq, and_true]
      rw [northShift_low _ _ _ _ (by
        have : (i.val : ℤ) < northRunCount b (step s b).1 := by exact_mod_cast hi
        omega), run_eq]
      rfl
  unfold shiftedStorePiece rawStorePiece
  simp only []
  rw [List.flatMap_append, List.flatMap_append, hrun]
  have hlt' : sourceStartY b < sourceStoreY (step s b).1 := by omega
  have hne1 : sourceStartY b ≠ sourceStoreY (step s b).1 - 1 := by omega
  have hne2 : sourceStartY b ≠ sourceStoreY (step s b).1 := by omega
  have hyy : ¬ sourceStoreY (step s b).1 = sourceStoreY (step s b).1 - 1 := by omega
  cases p
  · simp [evenTerminal, startL, termL, pos_eq_iff, storeX, hne1, hne2, hyy, northShift_at,
      northShift_low _ _ _ _ hlt', shifted_eq_self, term_first_eq false s b _ _ 0 rfl]
    rfl
  · simp [oddTerminal, startL, termL, pos_eq_iff, storeX, hne1, hne2, hyy, northShift_at,
      northShift_low _ _ _ _ hlt', shifted_eq_self, term_first_eq true s b _ _ (-1) rfl]
    rfl

/-- Return tile `i` with its shifted cell. -/
def retMove (i : ℕ) : Move := (rcell p (step s b).1 i, retNF (transition p s b) i)

/-- The return path up to the crossing tile. -/
def retA : List Move := (List.range (cDown p (step s b).1 + 1)).map (retMove p s b)

/-- The return path after the returning bridge. -/
def retB : List Move :=
  (List.range (rlen p (step s b).1 - (cDown p (step s b).1 + 1))).map
    fun j => retMove p s b (cDown p (step s b).1 + 1 + j)

/-- **Normal form of the shifted return path.** -/
theorem return_eq : shiftedReturnPiece p s b = retA p s b ++ returnBridge p s b :: retB p s b := by
  have hc := cDown_lt p (step s b).1
  let G : ℕ → List Move := fun i =>
    if i = cDown p (step s b).1 then [retMove p s b i, returnBridge p s b] else [retMove p s b i]
  have h1 : shiftedReturnPiece p s b = (List.range (rlen p (step s b).1)).flatMap G := by
    have hfin : List.range (rlen p (step s b).1) =
        (List.finRange (returnPoints p (step s b).1).length).map (fun i => i.val) := by
      apply List.ext_getElem <;> simp [rlen]
    rw [hfin, List.flatMap_map]
    unfold shiftedReturnPiece
    apply List.flatMap_congr
    intro i _
    simp only [G, crossesDown_iff, decide_eq_true_eq, rpt_eq]
    have hcell : northShift (sourceStoreY (step s b).1)
        (pos (rpt p (step s b).1 i).1 (rpt p (step s b).1 i).2.1 (rpt p (step s b).1 i).2.2) =
        rcell p (step s b).1 i.val := northShift_cp _ _
    rw [hcell, ret_eq]
    rfl
  have hA : (List.range (cDown p (step s b).1 + 1)).flatMap G =
      retA p s b ++ [returnBridge p s b] := by
    rw [List.range_succ, List.flatMap_append,
      flatMap_eq_map (List.range (cDown p (step s b).1)) G (retMove p s b) (by
        intro i hi
        have : i ≠ cDown p (step s b).1 := by rw [List.mem_range] at hi; omega
        simp [G, this])]
    simp [G, retA, List.range_succ]
  have hB : ((List.range (rlen p (step s b).1 - (cDown p (step s b).1 + 1))).map
      (fun j => cDown p (step s b).1 + 1 + j)).flatMap G = retB p s b := by
    rw [List.flatMap_map, flatMap_eq_map (List.range (rlen p (step s b).1 -
        (cDown p (step s b).1 + 1))) _ (fun j => retMove p s b (cDown p (step s b).1 + 1 + j))
      (by
        intro j _
        have : cDown p (step s b).1 + 1 + j ≠ cDown p (step s b).1 := by omega
        simp [G, this])]
    rfl
  have hsplit : List.range (rlen p (step s b).1) = List.range (cDown p (step s b).1 + 1) ++
      (List.range (rlen p (step s b).1 - (cDown p (step s b).1 + 1))).map
        (fun j => cDown p (step s b).1 + 1 + j) := by
    rw [← List.range_add]
    congr 1
    omega
  rw [h1, hsplit, List.flatMap_append, hA, hB]
  simp

/-- The LO tail, joined to the guide. -/
def loL : List Move :=
  if p then [(pos 7 1 0, loNF p (step s b).2 0)]
  else [(pos 5 1 0, loNF p (step s b).2 0), (pos 6 1 0, loNF p (step s b).2 1),
    (pos 7 1 0, loNF p (step s b).2 2)]

theorem native_other (q : Position 3) (t : T3) (h : q ≠ pos 7 1 0) :
    nativeLoTile p s b q t = t := by
  funext e
  simp [nativeLoTile, h]

theorem native_seven (g g' : Label) :
    nativeLoTile p s b (pos 7 1 0) (tile2 xm g zp g') =
      tile2 xm g xp (.guide p (step s b).2 .entrance) := by
  have hxz : (xp : Direction 3) ≠ zp := by decide
  have hxx : (xp : Direction 3) ≠ xm := by decide
  have hzx : (zp : Direction 3) ≠ xm := by decide
  have hzx' : (zp : Direction 3) ≠ xp := by decide
  funext e
  by_cases h1 : e = xm
  · subst h1; simp [nativeLoTile, tile2, Ne.symm hzx, Ne.symm hxx]
  · by_cases h2 : e = xp
    · subst h2; simp [nativeLoTile, tile2, hxz, hxx]
    · by_cases h3 : e = zp
      · subst h3; simp [nativeLoTile, tile2, hzx, hzx']
      · simp [nativeLoTile, tile2, h1, h2, h3]

/-- **Normal form of the LO tail.** -/
theorem lotail_eq :
    ((shiftedLoTail p s b).map fun (q, t) => (q, nativeLoTile p s b q t)) = loL p s b := by
  have hy := store_y_gt (step s b).1
  cases p
  · simp only [shiftedLoTail, evenLoTail, Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_nil, loL]
    rw [northShift_low _ _ _ _ (by omega), northShift_low _ _ _ _ (by omega),
      northShift_low _ _ _ _ (by omega), native_other _ _ _ _ _ (by simp [pos_eq_iff]),
      native_other _ _ _ _ _ (by simp [pos_eq_iff]), native_seven]
    rfl
  · simp only [shiftedLoTail, oddLoTail, ↓reduceIte, List.map_cons, List.map_nil, loL]
    rw [northShift_low _ _ _ _ (by omega), native_seven]
    rfl

/-- **The station in normal form.** -/
theorem station_eq : stationPiece p s b =
    readerPiece p s b ++ (startL p s b ++ (runL p s b ++ (storeBridge p s b :: (termL p s b ++
      (retA p s b ++ (returnBridge p s b :: (retB p s b ++ (loL p s b ++
        (guidePiece p (step s b).2 ++ [(pos 31 1 0, forkTile p s b)]))))))))) := by
  rw [stationPiece, nativePiece, store_eq, return_eq, lotail_eq]
  simp only [List.append_assoc, List.cons_append]

end Pieces

end Tile.Construction.FrameZero.ProbeTailRouteProbeChain



end

-- source: Tile.Construction.FrameZero.ProbeTailOwnFibre
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailOwnFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign (oldFork seamLabel outputDir Delete6)

open Tile.Construction.FrameZero.ApexSeamRepair (seamFork seamRepairAll)

open Tile.Construction.Frames.Frozen (label suffix tile)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Family.ProbeTailOwnStrings

/-- The direction turn of frame `j` (`Tile.Construction.Frames.Frozen.tile j` reads face `turn j e`
of the framed tile from face `e` of the source tile). -/
abbrev turn (j : Fin 4) : Equiv.Perm (Direction 3) := Tile.Construction.Race.Race55Source.rot j

/-- The installed image of a v7g family: tile by tile through the P5 seam repair (this is how
`Tile.Construction.FrameZero.ApexSeamRepair.mapInventory` installs every catalogue family). -/
abbrev installed (F : Tile.Construction.Family.Family String) :
    Tile.Construction.Family.Family String := F.map seamRepairAll

/-- The receivers of the label `m` on the face `d` inside the installed family. -/
abbrev Recv (F : Tile.Construction.Family.Family String) (d : Direction 3) (m : String) :
    Finset (PhysicalTile 3 String) :=
  (installed F).fibre d (some m)

/-- The side-zero reset-terminal label of a terminal fork (frame zero). -/
abbrev sideZeroLabel (p : Bool) : String :=
  Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++ "#side0"

/-- The labels of the class `Cls` presented by the frame-zero family `F0` are unframed. -/
def ClassShaped (F0 : Tile.Construction.Family.Family String) (Cls : String → Prop) : Prop :=
  ∀ y ∈ F0.stock, ∀ d m, y d = some m → Cls m → Unframed m

end Tile.Construction.FrameZero.ProbeTailOwnFibre



end

-- source: Tile.Construction.FrameZero.ProbeTailProbeMappedCore
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailProbeMappedCore

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Probe.TailRouteProbeDecoder (D)

open Tile.Construction.FrameZero.ProbeTailRouteProbeChain (TS Recv)

/-- The physical image used by the actual source station family. -/
def mapTile (t : PhysicalTile 3 Label) : PhysicalTile 3 String :=
  Tile.Construction.FrameZero.Probe.repair (physicalSpell t)

end Tile.Construction.FrameZero.ProbeTailProbeMappedCore



end

-- source: Tile.Construction.FrameZero.ProbeTailRepairFibre
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailRepairFibre

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (yp)

open Tile.Construction.Prefix.ProbeState (State)

open Tile.Construction.Prefix.ProbeReader

abbrev rawF : Tile.Construction.Family.Family String :=
    Tile.Construction.Prefix.ProbeFamily.stringFamily

abbrev repairedF : Tile.Construction.Family.Family String :=
    Tile.Construction.FrameZero.Probe.stationFamily

end Tile.Construction.FrameZero.ProbeTailRepairFibre



end

-- source: Tile.Construction.FrameZero.DropSourceInvariants
section

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

open Tile.Construction.Prefix.NativeReturn (Pt toward)

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

open Tile.Construction.Prefix.NativeReturn (Pt toward)

/-- The last original source tile after consuming a prefix. -/
def endpoint : Option TileAt → List TileAt → Option TileAt
  | p, [] => p
  | _, b :: bs => endpoint (some b) bs

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

open Tile.Construction.Prefix.NativeReturn (toward)

/-- Edge validity is decidable by reading the unique possible source wire;
there is no search through the unbounded String label type. -/
instance edgeOKDecidable (y : Int) (a b : TileAt) : Decidable (EdgeOK y a b) := by
  unfold EdgeOK
  let decCross : Decidable (∃ g : String,
      a.2 (toward a.1 b.1) = some g ∧ b.2 (toward b.1 a.1) = some g ∧
      ((lift y b.1).2.2 - (lift y a.1).2.2).natAbs = 7) := by
    cases hg : a.2 (toward a.1 b.1) with
    | none => exact isFalse (by rintro ⟨g, h, _⟩; simp at h)
    | some g =>
      by_cases h : b.2 (toward b.1 a.1) = some g ∧
          ((lift y b.1).2.2 - (lift y a.1).2.2).natAbs = 7
      · exact isTrue ⟨g, rfl, h⟩
      · exact isFalse (by
          rintro ⟨g', he, hb, hz⟩
          have hgg : g = g' := by simpa [hg] using he
          subst g'
          exact h ⟨hb, hz⟩)
  exact @instDecidableOr _ _ inferInstance decCross

/-- The chain decision follows source order and calls only the local edge
criterion; it does not construct a family or enumerate physical stock. -/
instance chainOKDecidable (y : Int) (previous : Option TileAt) (tiles : List TileAt) :
    Decidable (ChainOK y previous tiles) := by
  induction tiles generalizing previous with
  | nil => exact isTrue trivial
  | cons b bs ih =>
    cases previous with
    | none => exact ih (some b)
    | some a => exact @instDecidableAnd _ _ (edgeOKDecidable y a b) (ih (some b))

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

open Tile.Construction.Prefix.ProbeResetLN (Phase)

open Tile.Construction.Prefix.NativeReturn (Pt)

/-- First source position in each reset phase. -/
def resetFirst : Phase → Pt
  | .tail | .bridge => (0,2,0)
  | .lowerFirst | .lowerMiddle => (0,8,4)
  | .west => (-2,8,5)
  | .head => (0,8,6)

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

end Tile.Construction.FrameZero.Drop

end



end


