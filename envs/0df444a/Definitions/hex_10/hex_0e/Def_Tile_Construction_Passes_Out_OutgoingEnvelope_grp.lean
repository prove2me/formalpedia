-- Prove2me | Definitions.hex_10.hex_0e.Def_Tile_Construction_Passes_Out_OutgoingEnvelope_grp
-- name    : Tile_Construction_Passes_Out_OutgoingEnvelope_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:41:35.100024+00:00
-- url     : https://prove2.me/theorems/100ec926-52f1-534b-9e0a-268c00bb93e8
-- title:
--   Passes.Out.OutgoingEnvelope and 1 more modules
-- statement:
--   Definition layer of 2 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Passes.Out.OutgoingFrames`, `Tile.Construction.Passes.Out.OutgoingEnvelope`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/OutgoingFrames.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/OutgoingEnvelope.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Definitions.hex_e6.hex_88.Def_Tile_Construction_Passes_Lift_Word
import Definitions.hex_08.hex_0f.Def_Tile_Construction_Transport_BayWord
import Definitions.hex_09.hex_a8.Def_Tile_Construction_Dispatch_Cube
import Definitions.hex_b4.hex_98.Def_Tile_Construction_Intake_DispEnvTail

-- source: Tile.Construction.Passes.Out.OutgoingFrames
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingFrames

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Chain.RetentionHome (vec place Leg)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

/-- A position as a chain point. -/
def ptOf (p : Position 3) : Pt := (p 0, p 1, p 2)

/-- **The chain rotation is a native quarter turn.** -/
theorem vec_rot (u : Pt) (s : ℕ) :
    vec (Tile.Construction.Model.Scale.rot u s) = (Tile.Construction.Native.QT.rhoPow
        (s % 4)).rotatePosition (vec u) := by
  have h : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  obtain ⟨x, y, z⟩ := u
  unfold Tile.Construction.Model.Scale.rot
  rcases h with h | h | h | h <;> rw [h] <;> funext k <;> fin_cases k <;>
    simp [Tile.Construction.Model.Scale.rot1, Tile.Construction.Native.QT.rhoPow,
        Tile.Construction.Native.QT.comp, Tile.Construction.Native.QT.rho,
        QuarterTurn.rotatePosition, vec]

/-- The native frame of pass `i` of leg `ℓ` in block `b`, side `s`. -/
def legFrame (n : ℕ) (b : Position 3) (s : ℕ) (ℓ : Leg) (i : ℤ) : NativeFrame :=
  ⟨place n b s (ℓ.place i (0, 0, 0)), ⟨(ℓ.j + s) % 4, Nat.mod_lt _ (by omega)⟩⟩

section Root

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

/-- **An anchored root's frame is a centred frame of the sender block**: its origin is
`(-32C-81, -17h-39, 0)` (that is `(P_x, -a+18, 0)`), turned by some side. -/
theorem root_frame_place {root : Root} (h : Tile.Construction.Dispatch.Anchor.AnchoredRoot code
    hcode hseed root) :
    ∃ s : ℕ, root.frame.turn.val = s % 4 ∧ ∀ u : Position 3, root.frame.place u =
      place code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender) s
        (-(32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ)) - 81 + u 0,
          -(17 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ)) - 39 + u 1,
              u 2) := by
  obtain ⟨context, before, hw, -, -, hf, -, hsender, -, -, hframe⟩ := h
  refine ⟨(2 + context.side).val, ?_, fun u => ?_⟩
  · rw [hframe, hf, Nat.mod_eq_of_lt (2 + context.side).isLt]; rfl
  rw [hframe, hf, hsender, hw, Tile.Construction.Select.Cube.selectFrame_place,
    Tile.Construction.Intake.ReceiverCube.context_centre_at,
    show context.selectWord.sender = context.receiver from rfl]
  set w : Position 3 :=
    Tile.Construction.Return.CdNativeJ.cdOff (receiverC code.tiles.length -
        receiverM code.tiles.length) + 0 -
      Tile.Construction.Return.RetNativeJ.claimPos (receiverM code.tiles.length + 1)
          (receiverHeight code.tiles.length) +
        u with hw'
  have hCM := Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length
  have e0 : w 0 = -(32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ)) - 81 +
      u 0 := by
    rw [hw', Tile.Construction.Intake.ReceiverCube.receiverC_eq,
        Tile.Construction.Intake.ReceiverCube.receiverM_eq,
      Tile.Construction.Intake.ReceiverCube.receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
    omega
  have e1 : w 1 = -(17 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ)) - 39 +
      u 1 := by
    rw [hw', Tile.Construction.Intake.ReceiverCube.receiverC_eq,
        Tile.Construction.Intake.ReceiverCube.receiverM_eq,
      Tile.Construction.Intake.ReceiverCube.receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
    omega
  have e2 : w 2 = 14 + u 2 := by
    rw [hw', Tile.Construction.Intake.ReceiverCube.receiverC_eq,
        Tile.Construction.Intake.ReceiverCube.receiverM_eq,
      Tile.Construction.Intake.ReceiverCube.receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
  have hvec : vec (-(32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ)) - 81 +
      u 0,
      -(17 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ)) - 39 + u 1, u 2) =
          ![0, 0, -14] + w := by
    funext k; fin_cases k <;> simp [vec, e0, e1, e2]
  have hsum : Tile.Construction.Return.CdCoherence.rotHom (2 + context.side)
        (Tile.Construction.Return.CdNativeJ.cdOff (receiverC code.tiles.length -
            receiverM code.tiles.length) + 0) -
      Tile.Construction.Return.CdCoherence.rotHom (2 + context.side)
        (Tile.Construction.Return.RetNativeJ.claimPos (receiverM code.tiles.length + 1)
            (receiverHeight code.tiles.length)) +
      Tile.Construction.Return.CdCoherence.rotHom (2 + context.side) u =
          Tile.Construction.Return.CdCoherence.rotHom (2 + context.side) w := by
    rw [hw']; simp only [map_add, map_sub]
  rw [add_assoc, hsum, Tile.Construction.Chain.RetentionCommit.place_eq_at]
  funext k
  have hr := congrFun (vec_rot (-(32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length :
      ℤ)) - 81 + u 0,
      -(17 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ)) - 39 + u 1,
          u 2) (2 + context.side).val) k
  rw [hvec, Nat.mod_eq_of_lt (2 + context.side).isLt, QuarterTurn.rotatePosition_add] at hr
  have hz := congrFun (Tile.Construction.Return.CdCoherence.rot_z (2 + context.side)) k
  simp only [Tile.Construction.Return.CdCoherence.rotHom, AddMonoidHom.mk'_apply] at hz
  simp only [Tile.Construction.Chain.RetentionCommit.at_, Pi.add_apply,
      Tile.Construction.Return.CdCoherence.rotHom, AddMonoidHom.mk'_apply,
    hr, hz]
  fin_cases k <;> simp [vec] <;> ring

/-- The OUT leg of FAN bay `j`: leg 0 of chain `0, 1, 3` (`z = 63, 42, 21`). -/
def bayLeg (n : ℕ) (bay : Fin 3) : Leg :=
  ⟨Tile.Construction.Model.Scale.px (Tile.Construction.Chain.RetentionHome.Lz n),
      Tile.Construction.Chain.Footprint.yF n - 17, 63 + Tile.Construction.Passes.Fan.Core.bayZ bay,
    0, (0, 0, 0), 0, 0, 0⟩

theorem rotatePosition_zero' (r : QuarterTurn) : r.rotatePosition 0 = 0 := by
  cases r <;> funext k <;> fin_cases k <;> simp [QuarterTurn.rotatePosition]

theorem place_zero (f : NativeFrame) : f.place 0 = f.origin := by
  simp [NativeFrame.place, Position.translate, rotatePosition_zero']

theorem frame_ext {f g : NativeFrame} (ho : f.origin = g.origin) (ht : f.turn = g.turn) :
    f = g := by
  cases f; cases g; simp_all

/-- A frame with leg placement and leg turn is the leg frame. -/
theorem eq_legFrame {f : NativeFrame} {n : ℕ} {b : Position 3} {s : ℕ} {ℓ : Leg} {i : ℤ}
    (hp : ∀ p, f.place p = place n b s (ℓ.place i (ptOf p))) (ht : f.turn.val = (ℓ.j + s) % 4) :
    f = legFrame n b s ℓ i := by
  apply frame_ext
  · rw [← place_zero, hp]; rfl
  · exact Fin.ext ht

/-- **FanOutFrame**: the OUT frame of FAN bay `j` of an anchored canonical root is
leg 0 of chain `k(j)` in the sender block. -/
theorem bayFrame_eq {root : Root} (ha : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode
    hseed root)
    (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode root) (bay : Fin 3) :
    ∃ s : ℕ, root.bayFrame bay = legFrame code.tiles.length
      (Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender) s
          (bayLeg code.tiles.length bay) 0 := by
  obtain ⟨s, hturn, hs⟩ := root_frame_place ha
  refine ⟨s, eq_legFrame (fun p => ?_) ?_⟩
  · have hn : root.content.n = code.tiles.length := by
      obtain ⟨dig, hcont⟩ := hc
      exact hcont.1
    obtain ⟨f0, f1, f2⟩ := Tile.Construction.Intake.DispEnvTail.ofsAt_c 0 9
    have hC2 := Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.bayFrame
    rw [Tile.Construction.Dispatch.Cube.shift_place, Tile.Construction.Dispatch.Cube.fanFrame_place,
        hs, hn]
    congr 1
    simp only [Leg.place, bayLeg, ptOf, Tile.Construction.Model.Scale.rot, Nat.zero_mod,
        Function.iterate_zero, id,
      Pi.add_apply, f0, f1, f2]
    simp only [Tile.Checker.TreeStock.pos, Tile.Construction.Model.Scale.px,
        Tile.Construction.Chain.RetentionHome.Lz, Tile.Construction.Chain.Footprint.yF,
      Tile.Construction.Chain.RetentionHome.hz, Tile.Construction.Chain.Footprint.Rz,
          Tile.Construction.Model.Scale.passRows, ← hC2]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  · show root.frame.turn.val = (0 + s) % 4
    rw [hturn, Nat.zero_add]

section Seams

variable (n : ℕ)

local notation "L" => Tile.Construction.Chain.RetentionHome.Lz n

/-- The DELAY turn point `K = (32L+12, 32L-12, 0)` (`DelayRun.turnedFrame`). -/
def turnPoint : Position 3 := Tile.Checker.TreeStock.pos (32 * L + 12) (32 * L - 12) 0

end Seams

end Root

end Tile.Construction.Passes.Out.OutgoingFrames



end

end

-- source: Tile.Construction.Passes.Out.OutgoingEnvelope
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Select.Select (Framed)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt chainLegAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Travel.Word (stageWord stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

/-- The chain content `c_k`: the root content with the chain digits of the bay. -/
def cK (ρ : Root) (bay : Fin 3) : Content := { ρ.content with dig := chainDigits bay }

/-- The OUT marks `mk₀ = outMarks d c_k a`, `a = chosen + 1`. -/
def mk0 (ρ : Root) (bay : Fin 3) : Marks := outMarks ρ.side (cK ρ bay) (ρ.chosen.val + 1)

/-- The OUT word (W1). -/
def wOut (ρ : Root) (bay : Fin 3) : List Bool :=
  true :: bits (render (cK ρ bay) (stage ρ.live ρ.chosen.val ρ.content.n (ρ.content.n + 1)))

/-- The LIFT₁ word: the OUT output (W2). -/
def wLift0 (ρ : Root) (bay : Fin 3) : List Bool := true :: bits (render (cK ρ bay) (mk0 ρ bay))

/-- The LIFT₂/LIFT₃ word: the LIFT₁ output, star on the chain's first slot (W3). -/
def wLift (ρ : Root) (bay : Fin 3) : List Bool :=
  true :: bits (render (cK ρ bay) { mk0 ρ bay with sstar := some (sTarget (chainId bay)) })

/-- The TRAVEL word of pass `q` of stage `j` (W4). -/
def wTrv (n : ℕ) (ρ : Root) (bay : Fin 3) (j q : ℕ) : List Bool :=
  stageWord (cK ρ bay) (mk0 ρ bay) n (chainId bay) j q

/-- The delivered word `W_fin` (§1.6). -/
def wFin (ρ : Root) (bay : Fin 3) : List Bool :=
  true :: bits (render (Tile.Construction.Chain.Word.spentContent (chainId bay) (cK ρ bay))
    { mk0 ρ bay with sstar := none })

/-- The flipping handoffs of one leg. -/
def segFlips (n : ℕ) (bay : Fin 3) : Seg → ℕ
  | .out => 1
  | .lift => 3
  | .trv j => stageVal n (chainId bay) j + 1
  | .dly _ => 0
  | .tdm _ => 3
  | .tdn => 0

/-- The flipping handoffs before leg `idx`. -/
def phiBase (n : ℕ) (bay : Fin 3) (idx : ℕ) : ℕ :=
  (((segs bay).take idx).map (segFlips n bay)).sum

/-- The pass offset of `φ` inside a leg (DELAY generations do not flip). -/
def passFlips : Seg → ℕ → ℕ
  | .dly _, _ => 0
  | _, i => i

/-- `φ_k(row, i)`: the flipping handoffs before pass `i` of leg `idx` (§2.3 O7). -/
def phi (n : ℕ) (bay : Fin 3) (idx i : ℕ) : ℕ := phiBase n bay idx + passFlips (segAt bay idx) i

/-- The leg frame of pass `i` of leg `idx`. -/
def fr (n : ℕ) (ρ : Root) (bay : Fin 3) (s idx i : ℕ) : NativeFrame :=
  legFrame n (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) s (legAt n bay idx)
      (i : ℤ)

/-- The per-leg clause of `O` (O2–O4, O6). -/
def Clause (n : ℕ) (ρ : Root) (bay : Fin 3) (s idx i : ℕ) (ctx : RunContext) (frame : NativeFrame) :
    Seg → Prop
  | .out => i = 0 ∧ frame = fr n ρ bay s idx i ∧ ctx.kind = .out ρ.side (!ρ.fanParity) ∧
      ctx.word.bits = wOut ρ bay
  | .lift => frame = fr n ρ bay s idx i ∧
      ((i = 0 ∧ (∃ p, ctx.kind = .lift1 p) ∧ ctx.word.bits = wLift0 ρ bay) ∨
       (i = 1 ∧ (∃ p, ctx.kind = .copy p 0 false) ∧ ctx.word.bits = wLift ρ bay) ∨
       (i = 2 ∧ (∃ p, ctx.kind = .copy p 1 false) ∧ ctx.word.bits = wLift ρ bay))
  | .trv j => frame = fr n ρ bay s idx i ∧ i ≤ stageVal n (chainId bay) j ∧
      (∃ p, ctx.kind = .travel p (modeAt (stageVal n (chainId bay) j) i)) ∧
      ctx.word.bits = wTrv n ρ bay j i
  | .dly j => ∃ run : DelayRun, ctx = ⟨run.word, .delay run⟩ ∧ frame = run.frame ∧
      run.entryFrame = fr n ρ bay s idx 0 ∧ run.generation = i ∧ run.mode = .D ∧
      run.original.bits = wTrv n ρ bay j 0 ∧
      run.generation ≤ Tile.Construction.Passes.Delay.Generation.lastGeneration run.original.bits
  | .tdm j => frame = fr n ρ bay s idx i ∧ ∃ (h : i < 3) (p : Bool),
      ctx.kind = .tdm ⟨i, h⟩ false p ∧ ctx.word.bits = wTrv n ρ bay j 0
  | .tdn => frame = fr n ρ bay s idx i ∧ ∃ (h : tdnOff bay + i < 12) (p : Bool),
      ctx.kind = .tdn ⟨tdnOff bay + i, h⟩ p ∧ ctx.word.bits = wFin ρ bay

/-- **`At`**: `ctx` at `frame` is pass `i` of leg `idx` of the chain of bay `bay` of `ρ`. -/
def At (n : ℕ) (ρ : Root) (bay : Fin 3) (s idx i : ℕ) (ctx : RunContext) (frame : NativeFrame) :
    Prop :=
  idx < len bay ∧ ctx.word.sender = ρ.word.sender ∧
    ctx.word.bits.length = Tile.Construction.Model.Scale.wordLengthR5 n ∧
    runBit ctx.kind = xor (!ρ.fanParity) (oddB (phi n bay idx i)) ∧
    Clause n ρ bay s idx i ctx frame (segAt bay idx)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **`O[ρ,bay]`** (§2.3, O0–O7) on an outgoing occurrence. -/
def O_at (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
    (ρ : Root) (bay : Fin 3) (x : Occurrence) : Prop :=
  Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed ρ ∧
    Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ ∧
    ∃ s : ℕ, ρ.frame.turn.val = s % 4 ∧
      ∃ idx i, At code.tiles.length ρ bay s idx i x.source.context x.frame

/-- `O x := ∃ ρ bay, O[ρ,bay] x`. -/
def O (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
    (x : Occurrence) : Prop :=
  ∃ ρ bay, O_at code hcode hseed ρ bay x

/-- **FirstModeD** (§1.3): the first counter of every chain has a working digit set. -/
theorem firstModeD (n : ℕ) (bay : Fin 3) :
    ((Tile.Construction.Seed.MacroSeedWord.seedCB n).getD (sTarget (chainId bay)) []).any Prod.snd =
        true := by
  have hj : 0 < (chainVals n (chainId bay)).length := by
    rcases Tile.Construction.Travel.Word.chain_shape n (chainId bay) with h | h | h <;> omega
  have hs : slot (chainId bay) 0 < 15 := Tile.Construction.Travel.Word.slot_lt n _ 0 hj
  have hslot : slot (chainId bay) 0 = sTarget (chainId bay) := by simp [slot]
  have hany : ∀ c : List (Bool × Bool), c.any Prod.snd =
      Tile.Construction.Travel.RouteOK.anyW c := by
    intro c; induction c with
    | nil => rfl
    | cons x c ih => simp [Tile.Construction.Travel.RouteOK.anyW, ih]
  have hfit : stageVal n (chainId bay) 0 < 2 ^ (Tile.Construction.Travel.Word.pbOf n (chainId bay)
      0).length :=
    (Tile.Construction.Travel.Word.stageOK_canonical ρc mkc n _ 0 hj).fits
  rw [← hslot, Tile.Construction.Travel.Word.seedCB_slot n _ 0 hs, hany,
      Tile.Construction.Travel.RouteOK.anyW_ctrOf _ _ hfit]
  simpa using (Tile.Construction.Travel.Word.stageVal_pos n _ 0 hj).ne'
where
  ρc : Content := ⟨0, (false, false), [], fun _ _ => [], []⟩
  mkc : Marks := ⟨none, none, none, none, none, none⟩

/-- **W3 (Lift1Word), output half** (`docs/r5-transport-proof.md` §1.3, TWB's
`Tile.Construction.Passes.Lift.Word`): LIFT₁ stars the chain's first slot. -/
def Lift1Output : Prop :=
  ∀ (c : Content) (mk : Marks), Framed c → mk.sstar = none →
    (digVal c.dig = 0 ∨ digVal c.dig = 1 ∨ digVal c.dig = 3) →
    Engine.output .lift1 (true :: bits (render c mk)) =
      true :: bits (render c { mk with sstar := some (sTarget (digVal c.dig)) })

/-- **W3 (Lift1Word), key half**: LIFT₁ ends in route key `D` iff the chain's first counter has
a working digit. -/
def Lift1Key : Prop :=
  ∀ (c : Content) (mk : Marks), Framed c → mk.sstar = none →
    (digVal c.dig = 0 ∨ digVal c.dig = 1 ∨ digVal c.dig = 3) →
    Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 (true :: bits (render c mk))) =
      some (if (c.cb.getD (sTarget (digVal c.dig)) []).any Prod.snd then .D else .T)

/-- The bay word has the root word's length. -/
theorem fanRun_length : ∀ (st : Tile.Construction.Passes.Fan.Core.State) (w : List Bool),
    (Tile.Construction.Passes.Fan.StructuralWord.fanRun st w).1.length = w.length
  | _, [] => rfl
  | st, b :: w => by simp [Tile.Construction.Passes.Fan.StructuralWord.fanRun, fanRun_length _ w]

theorem bayWord_length (ρ : Root) (bay : Fin 3) (fork :
    Tile.Construction.Passes.Out.OutgoingSource.EntryRef) :
    (ρ.bayWord bay fork).bits.length = ρ.word.bits.length := by
  show ((Tile.Construction.Passes.Fan.StructuralWord.fanRun
      Tile.Construction.Passes.Fan.StructuralWord.fanInit ρ.fanWord.bits).1.map
    (Tile.Construction.Passes.Fan.StructuralWord.bayBit bay)).length = _
  rw [List.length_map, fanRun_length]
  exact Tile.Construction.Dispatch.Cube.rawPhaseWord_length ρ _

open Tile.Construction.Chain.Footprint (chain0 chain1 chain3) in
theorem legAt_zero (n : ℕ) (bay : Fin 3) : legAt n bay 0 =
    Tile.Construction.Passes.Out.OutgoingFrames.bayLeg n bay := by
  fin_cases bay <;>
    simp [legAt, chainLegAt, Tile.Construction.Passes.Out.OutgoingLegs.chainOf, chain0, chain1,
        chain3,
      Tile.Construction.Passes.Out.OutgoingFrames.bayLeg,
          Tile.Construction.Passes.Fan.Core.bayZ] <;> norm_num

theorem phi_zero (n : ℕ) (bay : Fin 3) : phi n bay 0 0 = 0 := by
  simp [phi, phiBase, passFlips, Tile.Construction.Passes.Out.OutgoingLegs.seg_zero]

/-- **Entry**: the OUT occurrence started by an `OutgoingSuccessor` of an anchored canonical
root is pass `0` of leg `0` of the bay's chain. -/
theorem o_entry {before : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence}
    {after : Occurrence}
    (h : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingSuccessor before after)
    (ha : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed before.source.root)
    (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode before.source.root) :
    ∃ bay, O_at code hcode hseed before.source.root bay after := by
  have hg := h.graph
  unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingJoin at hg
  split at hg
  next root live bay word side odd column trace hb ha' =>
    obtain ⟨hw, hside, hodd, -, -, hframe, -⟩ := hg
    have hroot : before.source.root = root := by rw [hb]; rfl
    rw [hroot] at ha hc ⊢
    refine ⟨bay, ha, hc, ?_⟩
    obtain ⟨s, hs⟩ := Tile.Construction.Passes.Out.OutgoingFrames.bayFrame_eq ha hc bay
    have hturn : root.frame.turn.val = s % 4 := by
      have := congrArg (fun f : NativeFrame => f.turn.val) hs
      simp only [legFrame, Tile.Construction.Passes.Out.OutgoingFrames.bayLeg, Nat.zero_add] at this
      exact this
    have hctx : after.source.context = ⟨root.bayWord bay before.parent, .out root.side
        (!root.fanParity)⟩ := by
      rw [ha']; show (⟨word, .out side odd⟩ : RunContext) = _; rw [hw, hside, hodd]
    refine ⟨s, hturn, 0, 0, ?_⟩
    rw [hctx]
    refine ⟨by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge bay; omega, rfl, ?_, ?_, ?_⟩
    · show (root.bayWord bay before.parent).bits.length = _
      rw [bayWord_length, Tile.Construction.Dispatch.Cube.anchored_length ha,
          Tile.Construction.Model.PayloadScale.r5C_add_two]
    · rw [phi_zero]; simp [runBit, oddB]
    · rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_zero]
      refine ⟨rfl, ?_, rfl, Tile.Construction.Transport.BayWord.bayWord_bits root bay _⟩
      rw [hframe, hs]
      unfold fr; rw [legAt_zero]; rfl
  next => exact hg.elim

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

end Handoff

/-- The box-valued crossing templates: every point of the R1 pass box. -/
def boxTpl (n : ℕ) : Tile.Construction.Chain.RetentionHome.PassTemplates n :=
  ⟨fun _ _ => {u | Tile.Construction.Chain.Footprint.stdBox n u}, fun _ _ _ h => h⟩

theorem dig_ne (d : Bool × Bool) (hd : digVal d = 0 ∨ digVal d = 1 ∨ digVal d = 3) :
    d ≠ (true, false) := by
  rintro rfl; simp [digVal] at hd

theorem sTarget_lt (c : Content) (hc : Framed c) (hd : digVal c.dig = 0 ∨ digVal c.dig = 1 ∨
    digVal c.dig = 3) :
    sTarget (digVal c.dig) < c.cb.length := by
  rw [hc.1]; rcases hd with h | h | h <;> rw [h] <;> decide

/-- **W3, output half** (`Tile.Construction.Passes.Lift.Word.lift1_word`). -/
theorem lift1Output : Lift1Output := fun c mk hc hs hd =>
  (Tile.Construction.Passes.Lift.Word.lift1_word c mk hs (dig_ne _ hd) (sTarget_lt c hc hd)).1

/-- **W3, key half** (`Tile.Construction.Passes.Lift.Word.lift1_routeKey`). -/
theorem lift1Key : Lift1Key := fun c mk hc hs hd =>
  Tile.Construction.Passes.Lift.Word.lift1_routeKey c mk hs (dig_ne _ hd) (sTarget_lt c hc hd)

end Tile.Construction.Passes.Out.OutgoingEnvelope



end

end


