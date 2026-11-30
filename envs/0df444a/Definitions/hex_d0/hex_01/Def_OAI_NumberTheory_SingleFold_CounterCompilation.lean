-- Prove2me | Definitions.hex_d0.hex_01.Def_OAI_NumberTheory_SingleFold_CounterCompilation
-- name    : OAI_NumberTheory_SingleFold_CounterCompilation
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T16:37:45.678085+00:00
-- url     : https://prove2.me/theorems/d001f6cc-a1b9-4780-9709-00122b89c617
-- title:
--   Variables for compiling the counter-machine system
-- statement:
--   For finite types $Q$ of states and $J$ of counters:
--
--   1. The witness variables are $w,B,b,k,H,\mathrm{last},\mathrm{mask}$, the per-state variables $\mathrm{state}_q,\mathrm{zero}_q,\mathrm{dec}_q,\mathrm{comp}_q$, and the per-counter variables $\mathrm{counter}_j,\mathrm{final}_j,\mathrm{rem}_j$ for $j\in J\sqcup\{\text{clock}\}$.
--   2. Encoding a witness as a vector of these variables and decoding back are mutually inverse:
--   $$
--   \mathrm{decode}\circ\mathrm{encode}=\mathrm{id},\qquad\mathrm{encode}\circ\mathrm{decode}=\mathrm{id}.
--   $$
--   3. The full input type is $J\sqcup\mathrm{Var}$, split into the machine input and the witness.
--
--   This finite set of natural-number variables is what the single-fold compiler quantifies over.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/NumberTheory/SingleFold/CounterCompilation.lean

-- Generated from openai/math@1581d4c lean/OAI/NumberTheory/SingleFold/CounterCompilation.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the SingleFold mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_5c.hex_db.Def_SingleFold
import Definitions.hex_67.hex_10.Def_OAI_NumberTheory_SingleFold_PolynomialCompiler
import Definitions.hex_2e.hex_ce.Def_OAI_NumberTheory_SingleFold_RationalCodes
import Definitions.hex_7a.hex_75.Def_OAI_NumberTheory_SingleFold_EllipticCoordinates
import Definitions.hex_9b.hex_3c.Def_OAI_NumberTheory_SingleFold_FunctionalCompiler
import Definitions.hex_ff.hex_f3.Def_OAI_NumberTheory_SingleFold_DescentMap
import Definitions.hex_1c.hex_92.Def_OAI_NumberTheory_SingleFold_SquareSupport
import Definitions.hex_3c.hex_a8.Def_OAI_NumberTheory_SingleFold_LocalDescent
import Definitions.hex_24.hex_2d.Def_OAI_NumberTheory_SingleFold_EllipticHeight
import Definitions.hex_bd.hex_5a.Def_OAI_NumberTheory_SingleFold_QuadraticHeight
import Definitions.hex_4f.hex_47.Def_OAI_NumberTheory_SingleFold_FiniteGeneration
import Definitions.hex_b6.hex_d8.Def_OAI_NumberTheory_SingleFold_Rank
import Definitions.hex_94.hex_62.Def_OAI_NumberTheory_SingleFold_Duplication
import Definitions.hex_2f.hex_81.Def_OAI_NumberTheory_SingleFold_Torsion
import Definitions.hex_93.hex_d5.Def_OAI_NumberTheory_SingleFold_EllipticGrowth
import Definitions.hex_3c.hex_2c.Def_OAI_NumberTheory_SingleFold_Pell
import Definitions.hex_f1.hex_75.Def_OAI_NumberTheory_SingleFold_Power
import Definitions.hex_ae.hex_40.Def_OAI_NumberTheory_SingleFold_Binary
import Definitions.hex_6a.hex_8d.Def_OAI_NumberTheory_SingleFold_Packed
import Definitions.hex_2e.hex_3d.Def_OAI_NumberTheory_SingleFold_CounterMachine
import Definitions.hex_0c.hex_41.Def_OAI_NumberTheory_SingleFold_CounterBounds

-- Lean 4.33.1 equivalents of the upstream Lean 4.34 theorem names.
namespace OAI

namespace SingleFold.Compiler.ScalarSF
variable {α ι : Type} {f g : (α → ℕ) → ℕ}
end SingleFold.Compiler.ScalarSF

namespace SingleFold.CounterCompilation
open Compiler Counter
inductive Var (Q J : Type)
  | w | B | b | k | H | last | mask
  | state (q : Q) | zeroBranch (q : Q) | decBranch (q : Q) | complement (q : Q)
  | counter (j : Option J) | final (j : Option J) | rem (j : Option J)
  deriving DecidableEq, Fintype

def encode {Q J : Type} (v : Witness Q J) : Var Q J → ℕ
  | .w=>v.w | .B=>v.B | .b=>v.b | .k=>v.k | .H=>v.H | .last=>v.last | .mask=>v.mask
  | .state q=>v.state q | .zeroBranch q=>v.zeroBranch q | .decBranch q=>v.decBranch q
  | .complement q=>v.complement q | .counter j=>v.counter j | .final j=>v.final j | .rem j=>v.rem j

def decode {Q J : Type} (v : Var Q J → ℕ) : Witness Q J :=
  ⟨v .w,v .B,v .b,v .k,v .H,v .last,v .mask,
    fun q=>v (.state q),fun q=>v (.zeroBranch q),fun q=>v (.decBranch q),fun q=>v (.complement q),
    fun j=>v (.counter j),fun j=>v (.final j),fun j=>v (.rem j)⟩
@[simp] lemma decode_encode {Q J : Type} (v : Witness Q J) : decode (encode v)=v := rfl
@[simp] lemma encode_decode {Q J : Type} (v : Var Q J → ℕ) : encode (decode v)=v := by
  funext i; cases i <;> rfl
variable {Q J : Type} [Fintype Q] [Fintype J] [DecidableEq Q] [DecidableEq J]
variable (M : Machine Q J)
abbrev Input (Q J : Type) := J ⊕ Var Q J
abbrev inp (z : Input Q J → ℕ) : J → ℕ := z ∘ Sum.inl
abbrev wit (z : Input Q J → ℕ) : Witness Q J := decode (z ∘ Sum.inr)
end SingleFold.CounterCompilation

end OAI


