-- Prove2me | Definitions.hex_44.hex_d8.Def_ChachaPolyCt_Driver_v2
-- name    : ChachaPolyCt_Driver_v2
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-13T20:07:42.14824+00:00
-- url     : https://prove2.me/theorems/44d80571-7ea8-5c48-8bab-33bea82709a0
-- title:
--   One token of the driver's loop as a constant-time run, standard input's position bounded (DrvOk_v2)
-- statement:
--   The token contract of bundle `ChachaPolyCt_Driver` with one more condition: standard input's position is at most its length.
--   - **`StdinPos p s`**: the public parameter's standard-input position `p.pos` (which `DrvMem` ties to the offset of file descriptor 0) is at most the length of standard input.
--   - **`TokPre_v2`** is `TokPre` and `StdinPos` at the entry; **`TokPost_v2`** is `TokPost` and, while the process runs, `StdinPos` for the next parameter at the stop.
--   - **`DrvOk_v2 prog HInv EInv CInv`** is `DrvOk` with `TokPre_v2` and `TokPost_v2` in place of `TokPre` and `TokPost`: the same loop head, stops, secrets and public result.
--
--   Why: `TokPre` admits loop-head states with the position past the end of standard input, which no run of the driver reaches (`main` starts at offset 0, and `read` advances the offset only by the bytes it returns). From such a state a token whose reads all have length 0, such as `new:c:0:0`, makes no `read` and returns to the loop head, but the script interpreter refuses the step (`take?` is `none` past the end), so `TokPost` cannot hold and `DrvOk` is false for that token. This bundle excludes those states and asks each token to keep the bound.
-- source:
--   the mission's driver, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), main's loop over the script tokens (read_all advances standard input's position only by the bytes read)

import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver

/-!
# One token of the driver's loop, with standard input's position bounded (milestone M17, second form)

`Def_ChachaPolyCt_Driver`'s token contract `DrvOk` admits loop-head states whose standard-input
position `p.pos` (the offset of file descriptor 0) lies past the end of standard input. No run of
the driver reaches such a state: `main` starts at offset 0, and `read` advances the offset only by
the bytes it returns. From such a state a token whose reads all have length 0 makes no `read` and
returns to the loop head, while the script interpreter's step refuses it (`take?` is `none` past
the end), so that contract cannot hold.

This bundle adds the bound to the token's precondition and asks every running stop to keep it:
`DrvOk_v2` is `DrvOk` with `TokPre_v2` and `TokPost_v2` in place of `TokPre` and `TokPost`.
-/

namespace ChachaPolyCt

open Arm64 Arm64.Process

/-- Standard input's position `p.pos` is at most its length. -/
def StdinPos (p : DrvArgs) (s : State) : Prop :=
  p.pos ≤ s.os.fs.stdin.length

/-- `TokPre`, with standard input's position at most its length. -/
def TokPre_v2 (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (CInv : HeapEnv → BitVec 64 → Ctx → State → Prop)
    (env : HeapEnv) (p : DrvArgs) (s : State) : Prop :=
  TokPre HInv EInv CInv env p s ∧ StdinPos p s

/-- `TokPost`, and while the process runs, standard input's position `p'.pos` is at most its
length. -/
def TokPost_v2 (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (CInv : HeapEnv → BitVec 64 → Ctx → State → Prop)
    (env : HeapEnv) (p p' : DrvArgs) (s₀ s : State) : Prop :=
  TokPost HInv EInv CInv env p p' s₀ s ∧ (s.status = .Running → StdinPos p' s)

/-- The driver's token contract over the representations `HInv`, `EInv`, `CInv`: `DrvOk` with
`TokPre_v2` and `TokPost_v2`. -/
def DrvOk_v2 (prog : Program)
    (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (CInv : HeapEnv → BitVec 64 → Ctx → State → Prop) : Prop :=
  ∀ env, CtRun prog loopHead TokStop (P := DrvArgs) (W := DrvArgs)
    (TokPre_v2 HInv EInv CInv env) (fun p => drvSec p false)
    (fun _ p' _ s => drvSecOut p' s)
    (TokPost_v2 HInv EInv CInv env)

end ChachaPolyCt


