-- Prove2me | Definitions.hex_30.hex_68.Def_ChachaPolyCt_DrvTok_v2
-- name    : ChachaPolyCt_DrvTok_v2
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-13T21:02:57.869776+00:00
-- url     : https://prove2.me/theorems/3068e981-2cdc-5927-a3b7-b6df446eca7d
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, M17 v2 by command — one driver token from a command's entry
-- statement:
--   Definitions for proving milestone M17 of the BoringSSL ChaCha20-Poly1305 constant-time mission in its second form (`ChachaPolyCt.drvOk_of_families_v2`, which states `DrvOk_v2`: one token of the driver's loop runs in constant time, with standard input's position at most its length) one command at a time. They restate the token contract of `Def_ChachaPolyCt_DrvTok` over `Def_ChachaPolyCt_Driver_v2`:
--
--   - `TokEntry_v2` and `TokGoal_v2`: `DrvOk_v2`'s admissible entry pairs (`TokPre_v2`: `TokPre` with standard input's position `p.pos` at most its length) and its conclusion (`TokPost_v2`: `TokPost`, and while the process runs, the next position `p'.pos` at most standard input's length), unfolded from `CtRun` for the token's two runs.
--   - `Cmd_v2 k H E C env p s T M`: the token's contract from the instruction `T`, given the dispatch's match `M`. Every pair in the dispatch's invariant `DAt p s (slot p) T` runs in lockstep (`TReach`) to the token's stop (`TokStop`) and reaches `TokGoal_v2`. `CmdS_v2` is the same with the loop index also stored in its slot at `sp + 0x70`, which holds for the commands the dispatch reaches after its `stur` at `0x10018bc`.
--
--   `TReach`, `DAt`, `slot`, `tokStr`, `Pre` and the command literals are those of `Def_ChachaPolyCt_DrvTok`. The first form of this cut (`ChachaPolyCt.DrvTok.cmd_*`) was stated over `DrvOk`, whose entry pairs do not bound standard input's position; its commands that read standard input are false there.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), main's token loop, command by command, with standard input's position bounded (a step of the proof of ChachaPolyCt.drvOk_of_families_v2)

import Definitions.hex_ce.hex_30.Def_ChachaPolyCt_DrvTok
import Definitions.hex_44.hex_d8.Def_ChachaPolyCt_Driver_v2

/-!
# One driver token, command by command, with standard input's position bounded

The token contract of `Def_ChachaPolyCt_DrvTok` (`TokEntry`, `TokGoal`, `Cmd`, `CmdS`) restated
over `Def_ChachaPolyCt_Driver_v2`'s `DrvOk_v2`: the entry pairs satisfy `TokPre_v2` and the
reached pairs `TokPost_v2`.
-/

open Arm64 ChachaPolyCt

namespace ChachaPolyCt.DrvTok

/-- `DrvOk_v2`'s conclusion for the token's runs from the entry pair `s`: both final states have
the image loaded, and for some public result `w` they are low-equivalent for `drvSecOut w` and each
satisfies `TokPost_v2` from its entry state. -/
def TokGoal_v2 (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (s S' : Bool → State) : Prop :=
  ImageLoaded (S' false) ∧ ImageLoaded (S' true) ∧
  ∃ w, LowEq (drvSecOut w (S' false)) (S' false) (S' true) ∧
    TokPost_v2 H E C env p w (s false) (S' false) ∧ TokPost_v2 H E C env p w (s true) (S' true)

/-- `DrvOk_v2`'s admissible entry pairs: both at the loop head, running, image loaded, not yet
stopped, satisfying `TokPre_v2`, and low-equivalent for the token's secrets. -/
def TokEntry_v2 (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (s : Bool → State) : Prop :=
  (∀ b, (s b).pc = loopHead) ∧ (∀ b, (s b).status = .Running) ∧ (∀ b, ImageLoaded (s b)) ∧
  (∀ b, ¬ TokStop (s b) (s b)) ∧ (∀ b, TokPre_v2 H E C env p (s b)) ∧
  LowEq (drvSec p false) (s false) (s true)

/-- The token's contract from a command's first instruction `T`, given the dispatch's match `M`:
every pair `V` in the dispatch's invariant at `T` (with `main`'s loop-index slot possibly
written) runs in lockstep to the token's stop and reaches `TokGoal_v2`. -/
def Cmd_v2 (k : State → State) (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (s : Bool → State) (T : BitVec 64) (M : Prop) : Prop :=
  ∀ V : Bool → State, DAt p s (slot p) T V → M →
    TReach k (fun b => TokStop (s b)) V (TokGoal_v2 H E C env p s)

/-- `Cmd_v2` for the commands entered after the dispatch has stored the loop index `i` in its
slot (`stur x24, [x29, #-0x30]` at `0x10018bc`): the pair `V` also holds `i` at `sp + 0x70`. -/
def CmdS_v2 (k : State → State) (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (s : Bool → State) (T : BitVec 64) (M : Prop) : Prop :=
  ∀ V : Bool → State, DAt p s (slot p) T V →
    (∀ b, (V b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i) → M →
    TReach k (fun b => TokStop (s b)) V (TokGoal_v2 H E C env p s)

end ChachaPolyCt.DrvTok


