-- Prove2me | Definitions.hex_09.hex_a8.Def_Tile_Construction_Dispatch_Cube
-- name    : Tile_Construction_Dispatch_Cube
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:23:13.458035+00:00
-- url     : https://prove2.me/theorems/09a813ee-325b-5683-a357-ea6c20b5f680
-- title:
--   Tile.Construction.Dispatch.Cube
-- statement:
--   Every piece of an anchored dispatch root lies in the receiver cube.
--
--   Definition layer of module `Tile.Construction.Dispatch.Cube` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Dispatch/Cube.lean

import Definitions.hex_bf.hex_b0.Def_Tile_Construction_Dispatch_Anchor
import Definitions.hex_d4.hex_9f.Def_Tile_Construction_Select_Cube

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Dispatch.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Dispatch.Anchor (AnchoredRoot)

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render recsFrom recSyms segsOf segSyms flagSyms cbSyms preSyms postSyms Sym)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

theorem shift_place (f : NativeFrame) (v u : Position 3) :
    (f.shift v).place u = f.place (v + u) := by
  unfold NativeFrame.shift NativeFrame.place
  rw [QuarterTurn.rotatePosition_add]
  simp only [Position.translate]
  abel

section Lengths

theorem len_cbSyms (ss ss' : Option ℕ) : ∀ (i : ℕ) (cs : List (List (Bool × Bool))),
    (bits (cbSyms ss i cs)).length = (bits (cbSyms ss' i cs)).length
  | _, [] => rfl
  | i, c :: cs => by
    simp only [cbSyms, bits_cons, bits_append, List.length_append, len_cbSyms ss ss' (i + 1) cs]
    rfl

theorem len_flagSyms (L L' : Bool) (em t em' t' : Option ℕ) :
    ∀ (i : ℕ) (ms : List Tile.Construction.Encoding.SideEncoder.Mark),
      (bits (flagSyms L em t i ms)).length = (bits (flagSyms L' em' t' i ms)).length
  | _, [] => rfl
  | i, m :: ms => by
    simp only [flagSyms, bits_cons, List.length_append,
      len_flagSyms L L' em t em' t' (i + 1) ms]
    rfl

theorem len_segSyms (c : Content) (live live' : Option (ℕ × Fin 4)) (em t em' t' : Option ℕ)
    (r : ℕ) (s : Fin 4) :
    (bits (segSyms c live em t r s)).length = (bits (segSyms c live' em' t' r s)).length := by
  simp only [segSyms, bits_cons, List.length_append,
    len_flagSyms (decide (live = some (r, s))) (decide (live' = some (r, s))) em t em' t' 0]
  rfl

theorem len_segsOf (c : Content) (live live' : Option (ℕ × Fin 4)) (em t em' t' : Option ℕ)
    (r : ℕ) :
    (bits (segsOf c live em t r)).length = (bits (segsOf c live' em' t' r)).length := by
  simp only [segsOf, bits_append, List.length_append,
    len_segSyms c live live' em t em' t' r]

theorem len_recsFrom (c : Content) (mk mk' : Marks) : ∀ (r k : ℕ),
    (bits (recsFrom c mk r k)).length = (bits (recsFrom c mk' r k)).length
  | _, 0 => rfl
  | r, k + 1 => by
    simp only [recsFrom, recSyms, bits_append, bits_cons, List.length_append,
      len_segsOf c mk.live mk'.live mk.em mk.t mk'.em mk'.t r, len_recsFrom c mk mk' (r + 1) k]
    rfl

/-- **The bit length of a rendered carried word does not depend on its marks.** -/
theorem len_render (c : Content) (mk mk' : Marks) :
    (bits (render c mk)).length = (bits (render c mk')).length := by
  simp only [render, preSyms, bits_append, bits_cons, List.length_append,
    len_cbSyms mk.sstar mk'.sstar 0 c.cb, len_recsFrom c mk mk' 1 c.n]
  rfl

end Lengths

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Every phase word of a root has the root word's length. -/
theorem rawPhaseWord_length (root : Root) (k : ℕ) :
    (root.rawPhaseWord k).length = root.word.bits.length := by
  rw [root.word_eq]
  unfold Root.rawPhaseWord
  simp only [List.length_cons]
  rw [len_render]

/-- The root word of an anchored root has length `C + 2`. -/
theorem anchored_length {root : Root} (h : AnchoredRoot code hcode hseed root) :
    root.word.bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 := by
  obtain ⟨context, before, hw, -, -, -, hbits, -⟩ := h
  rw [hbits]
  unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.output
  rw [List.length_append, before.exit.trace.path.length, List.length_take, List.length_singleton]
  have hf := before.exit.final
  have hlen : before.word.bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
      2 := by
    rw [hw]; exact Tile.Construction.Select.Cube.selectWord_length context
  omega

section CBP

variable {root : Root} (h : AnchoredRoot code hcode hseed root)
  (phase : Fin (root.content.n+1))

include h

end CBP

theorem fanFrame_place (root : Root) (u : Position 3) :
    root.fanFrame.place u = root.frame.place
      (Tile.Checker.TreeStock.pos 0 (17 * ((root.content.n + 2 : ℕ) : ℤ)) 0 +
        (Tile.Construction.Passes.Fup.Stage.ofsAt 0 9 + u)) := by
  unfold Root.fanFrame Root.fupFirstFrame
  rw [shift_place, shift_place]

section FUP

variable {root : Root} (h : AnchoredRoot code hcode hseed root) (pass : Fin 9)

include h

end FUP

open Tile.Checker.FiniteSingletonTrace (PhysicalMove)

open Tile.Construction.Passes.Fan.Route (segmentPiece lowerCorners lowerPoints routeColumn point tailPoints tailPiece serialPiece headPoints)

section FAN

variable {root : Root} (h : AnchoredRoot code hcode hseed root)

include h

end FAN

/-- The remaining residuals of `finite_clean_and_root_ownership`, under exactly the field's
premises: the outgoing half of the registration envelope (static, given canonical roots),
canonical roots (`RootsCanonical`, history; owner: the sender induction), no fresh seed
centre, and the first-opening sponsor. The receiver, SELECT and dispatch envelopes are
proved. -/
def CleanRootResiduals : Prop :=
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
    Tile.Construction.Passes.Cbp.Adm0.BirthAuthentication code hcode hseed →
      Nonempty (Tile.Construction.Dispatch.Anchor.OutgoingFromDispatch code hcode hseed) ∧
        Tile.Construction.Dispatch.Anchor.RootsCanonical code hcode hseed ∧
        Tile.Construction.Invariant.RootOwnership.NoFreshSeedCentre code hcode hseed ∧
        Tile.Construction.Invariant.RootOwnership.FirstOpeningSponsor code hcode hseed

end Tile.Construction.Dispatch.Cube



end


