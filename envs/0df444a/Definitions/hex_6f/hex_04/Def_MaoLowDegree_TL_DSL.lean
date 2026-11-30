-- Prove2me | Definitions.hex_6f.hex_04.Def_MaoLowDegree_TL_DSL
-- name    : MaoLowDegree_TL_DSL
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T05:54:53.537066+00:00
-- url     : https://prove2.me/theorems/6f04e4f7-0c7e-4fca-ad45-74ddb17b4c8c
-- title:
--   Structured programs for the bit RAM
-- statement:
--   A structured programming language for the bit RAM of the mission (`BitProgram`, `bitStep`), used to write and verify concrete programs.
--
--   Statements are basic instructions (all bit-RAM instructions except `jump`, `zeroJump`, `halt`), sequential composition, a conditional "if register $r$ is zero then $p$ else $q$", a while loop "while register $r\ne0$ do $b$", and `skip`. `Stmt.compile p o` lays out the code of $p$ at absolute address $o$, translating conditionals and loops into `zeroJump`/`jump` instructions; `mkProgram q p` is the compiled body followed by `halt`, with word factor $q$.
--
--   The big-step relation `Exec M input advice coins p t d t' d'` says that $p$, started at global time $t$ in data state $d$ (registers, bit memory, output list), finishes at time $t'$ in state $d'$, where every executed instruction (including each conditional and loop test and each backward jump) costs exactly one time step and the coin instruction executed at time $u$ reads `coins u`. Register arithmetic is taken modulo $M$, matching `bitStep` with `addressModulus`. `runFrom` iterates `bitStep` for a given number of steps from a given machine state and global time.
--
--   **Formalization Note** The semantics is chosen so that compiled code reproduces it step for step; this is proved separately as a theorem about `runFrom` and `runBits`.
-- source:
--   Mao, STOC 2027 submission #509, pp.14-15 (running time on the bit RAM); mission definition MaoLowDegree_Counterexample_bitRAM

import Definitions.hex_0b.hex_84.Def_MaoLowDegree_Counterexample_bitRAM

open Classical
noncomputable section
set_option autoImplicit false

namespace MaoLowDegree.Counterexample
namespace DSL

/-- Instructions allowed in straight-line position (everything except control flow). -/
def isBasic : BitInstr → Bool
  | .jump _ => false
  | .zeroJump _ _ => false
  | .halt => false
  | _ => true

/-- Structured programs over the bit RAM. -/
inductive Stmt where
  | ins (i : BitInstr)
  | seq (p q : Stmt)
  /-- `if reg r = 0 then p else q` -/
  | ite (r : ℕ) (p q : Stmt)
  /-- `while reg r ≠ 0 do body` -/
  | loop (r : ℕ) (body : Stmt)
  | skip

def Stmt.len : Stmt → ℕ
  | .ins _ => 1
  | .seq p q => p.len + q.len
  | .ite _ p q => p.len + q.len + 2
  | .loop _ b => b.len + 2
  | .skip => 0

/-- Compilation at absolute code offset `o`. -/
def Stmt.compile : Stmt → ℕ → List BitInstr
  | .ins i, _ => [i]
  | .seq p q, o => p.compile o ++ q.compile (o + p.len)
  | .ite r p q, o =>
      [BitInstr.zeroJump r (o + q.len + 2)] ++ q.compile (o + 1) ++
        [BitInstr.jump (o + q.len + 2 + p.len)] ++ p.compile (o + q.len + 2)
  | .loop r b, o => [BitInstr.zeroJump r (o + b.len + 2)] ++ b.compile (o + 1) ++ [BitInstr.jump o]
  | .skip, _ => []

/-- Well-formed: every straight-line instruction is basic. -/
def Stmt.WF : Stmt → Prop
  | .ins i => isBasic i = true
  | .seq p q => p.WF ∧ q.WF
  | .ite _ p q => p.WF ∧ q.WF
  | .loop _ b => b.WF
  | .skip => True

/-- Data state of the machine (no program counter, never halted inside a block). -/
structure DState where
  reg : ℕ → ℕ := fun _ => 0
  mem : ℕ → Bool := fun _ => false
  output : List Bool := []

def DState.init : DState := {}

def DState.toBit (d : DState) (pc : ℕ) : BitState :=
  { pc := pc, reg := d.reg, mem := d.mem, output := d.output, halted := false }

/-- Register word modulus for word-factor `q` (equals `addressModulus` of any program with
word factor `q`). -/
def modQ (q n : ℕ) : ℕ := 2 ^ (q * (Nat.log2 (n + 2) + 1))

/-- Effect of one basic instruction (mirrors `bitStep`). -/
def basicEff (M : ℕ) (input advice : List Bool) (coin : Bool) (d : DState) : BitInstr → DState
  | .constant dst value => { d with reg := Function.update d.reg dst (value % M) }
  | .copy dst src => { d with reg := Function.update d.reg dst (d.reg src % M) }
  | .add dst u v => { d with reg := Function.update d.reg dst ((d.reg u + d.reg v) % M) }
  | .sub dst u v => { d with reg := Function.update d.reg dst ((d.reg u + M - d.reg v) % M) }
  | .inc dst => { d with reg := Function.update d.reg dst ((d.reg dst + 1) % M) }
  | .dec dst => { d with reg := Function.update d.reg dst ((d.reg dst + M - 1) % M % M) }
  | .band dst u v => { d with reg := Function.update d.reg dst ((if (d.reg u % 2 == 1) && (d.reg v % 2 == 1) then 1 else 0) % M) }
  | .bxor dst u v => { d with reg := Function.update d.reg dst ((if xor (d.reg u % 2 == 1) (d.reg v % 2 == 1) then 1 else 0) % M) }
  | .load dst addr => { d with reg := Function.update d.reg dst ((if d.mem (d.reg addr) then 1 else 0) % M) }
  | .store addr src => { d with mem := Function.update d.mem (d.reg addr) (d.reg src % 2 == 1) }
  | .input dst addr => { d with reg := Function.update d.reg dst ((if input.getD (d.reg addr) false then 1 else 0) % M) }
  | .advice dst addr => { d with reg := Function.update d.reg dst ((if advice.getD (d.reg addr) false then 1 else 0) % M) }
  | .coin dst => { d with reg := Function.update d.reg dst ((if coin then 1 else 0) % M) }
  | .emit src => { d with output := d.output ++ [d.reg src % 2 == 1] }
  | .jump _ => d
  | .zeroJump _ _ => d
  | .halt => d

/-- Big-step semantics with global time (the coin read at time `t` is `coins t`). -/
inductive Exec (M : ℕ) (input advice : List Bool) (coins : ℕ → Bool) :
    Stmt → ℕ → DState → ℕ → DState → Prop
  | ins (i : BitInstr) (t : ℕ) (d : DState) :
      Exec M input advice coins (.ins i) t d (t + 1) (basicEff M input advice (coins t) d i)
  | skip (t : ℕ) (d : DState) : Exec M input advice coins .skip t d t d
  | seq {p q : Stmt} {t t₁ t₂ : ℕ} {d d₁ d₂ : DState} :
      Exec M input advice coins p t d t₁ d₁ → Exec M input advice coins q t₁ d₁ t₂ d₂ →
      Exec M input advice coins (.seq p q) t d t₂ d₂
  | iteZ {r : ℕ} {p q : Stmt} {t t' : ℕ} {d d' : DState} :
      d.reg r = 0 → Exec M input advice coins p (t + 1) d t' d' →
      Exec M input advice coins (.ite r p q) t d t' d'
  | iteNZ {r : ℕ} {p q : Stmt} {t t' : ℕ} {d d' : DState} :
      d.reg r ≠ 0 → Exec M input advice coins q (t + 1) d t' d' →
      Exec M input advice coins (.ite r p q) t d (t' + 1) d'
  | loopExit {r : ℕ} {b : Stmt} {t : ℕ} {d : DState} :
      d.reg r = 0 → Exec M input advice coins (.loop r b) t d (t + 1) d
  | loopStep {r : ℕ} {b : Stmt} {t t₁ t₂ : ℕ} {d d₁ d₂ : DState} :
      d.reg r ≠ 0 → Exec M input advice coins b (t + 1) d t₁ d₁ →
      Exec M input advice coins (.loop r b) (t₁ + 1) d₁ t₂ d₂ →
      Exec M input advice coins (.loop r b) t d t₂ d₂

/-- The bit program: compiled body followed by `halt`. -/
def mkProgram (q : ℕ) (p : Stmt) : BitProgram :=
  { code := p.compile 0 ++ [BitInstr.halt], wordFactor := q }

/-- Run `k` machine steps starting from state `s` at global time `t₀`. -/
def runFrom (A : BitProgram) (n : ℕ) (input advice : List Bool) (coins : ℕ → Bool) :
    ℕ → BitState → ℕ → BitState
  | _, s, 0 => s
  | t₀, s, k + 1 => runFrom A n input advice coins (t₀ + 1) (bitStep A n input advice (coins t₀) s) k

end DSL
end MaoLowDegree.Counterexample


