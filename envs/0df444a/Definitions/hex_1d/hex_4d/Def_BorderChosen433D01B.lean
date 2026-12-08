-- Prove2me | Definitions.hex_1d.hex_4d.Def_BorderChosen433D01B
-- name    : BorderChosen433D01B
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T18:03:43.044724+00:00
-- url     : https://prove2.me/theorems/1d4d353c-f638-5a42-970b-7c5c1a148fb1
-- title:
--   Scanning packed words and ordering the emitted records
-- statement:
--   The definitions describe scans and arithmetic on packed words, the ordering of records in a batch and the labels of geometry outputs. They specify how table events, cable positions and transmitted pins enter these records. Adapted from OpenAI’s Lean development under Apache 2.0.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/PackedScan.lean

import Definitions.hex_ed.hex_ba.Def_BorderChosen433D01A

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.BorderVNP.Cube.Physical.VertexIndex
end OAI.Computability.BorderVNP.Cube.Physical.VertexIndex
namespace OAI.Computability.BorderVNP.Diagonal.ExternalSew.FieldExport
end OAI.Computability.BorderVNP.Diagonal.ExternalSew.FieldExport
namespace OAI.Computability.BorderVNP.Diagonal.ExternalSew.Fragments
end OAI.Computability.BorderVNP.Diagonal.ExternalSew.Fragments
namespace OAI.Computability.BorderVNP.Packing.BankSite
end OAI.Computability.BorderVNP.Packing.BankSite
namespace OAI.Computability.BorderVNP.Packing.CellAddressCircuit
end OAI.Computability.BorderVNP.Packing.CellAddressCircuit
namespace OAI.Computability.BorderVNP.Packing.CellAddressPhysical
end OAI.Computability.BorderVNP.Packing.CellAddressPhysical
namespace OAI.Computability.BorderVNP.Packing.GridPlacement
end OAI.Computability.BorderVNP.Packing.GridPlacement
namespace OAI.Computability.BorderVNP.RoutingISA.TypedTaskBuilder
end OAI.Computability.BorderVNP.RoutingISA.TypedTaskBuilder
namespace OAI.Computability.VPVNP.BooleanTranscript
end OAI.Computability.VPVNP.BooleanTranscript
namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
namespace OAI.Computability.BorderVNP.GeometryFrameEncoding
end OAI.Computability.BorderVNP.GeometryFrameEncoding
namespace OAI.Computability.BorderVNP.GridPlacement
end OAI.Computability.BorderVNP.GridPlacement
namespace OAI.Computability.BorderVNP.Crossing.Profile.Cell
end OAI.Computability.BorderVNP.Crossing.Profile.Cell
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Source
end OAI.Computability.BorderVNP.CellSparse.Packet.Source
namespace OAI.Computability.BorderVNP.Crossing.CellBox
end OAI.Computability.BorderVNP.Crossing.CellBox
namespace OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
end OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
-- OAI.Computability.BorderVNP.DiagonalTallyRAMCompare
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- The current local word and the corresponding proposed broadcast word. -/
def readPair : Code := .block [.load 54 48, .load 55 50]

/-- Advance the local and broadcast cursors. Register 63 holds one. -/
def advancePair : Code := .block [.binary .add 48 48 63, .binary .add 50 50 63]

/-- One pair of word probes, followed by the equality guard. -/
def checkPair : Code := .seq readPair (.ifEq 54 55 advancePair .reject)

/-- Compare a contiguous local counter array to the team's row in the shared broadcast.
Registers 48,49 are the start and end of the local array, and 50 is the broadcast cursor. -/
def verifyRow : Code := .whileLt 48 49 checkPair

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelISAEdge
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

def bins : Code :=
  .ifEq 5 11 (.seq (.copy 12 3) (.copy 13 4)) (.seq (.copy 12 4) (.copy 13 3))

def before : Code :=
  .ifLt 6 1 (.ifEq 7 13 (.binary .mul 9 8 0) (.copy 9 11)) (.seq (.copy 9 8) .nop)

def after : Code :=
  .ifEq 2 12 (.binary .mul 10 9 0) (.copy 10 11)

/-- Fixed table for one incident descriptor. Registers 9 and 10 receive the two
scaled means, register 11 holds zero, and registers 12 and 13 hold the oriented bins. -/
def edgeContrib : Code := .block [.constant 11 0, bins, before, after]

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelISASelect
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

def saveBest : Code := .seq (.copy 17 2) (.copy 18 16)

def compareBest : Code := .ifLt 16 18 saveBest .nop

def selectBody (candidate : Code) : Code :=
  .seq candidate (.seq compareBest (.binary .add 2 2 20))

/-- Fixed label scan. Register 0 holds the positive alphabet size, 20 holds one,
and 23 holds zero. A candidate fragment receives its label in 2 and returns its
score in 16. The final least minimizing label and score are left in 17 and 18. -/
def select (candidate : Code) : Code :=
  .block [.copy 2 23, candidate, saveBest, .copy 2 20, .whileLt 2 0 (selectBody candidate)]

variable {w z : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}
  {candidate : Code} {cost : ℕ} {f : Fin (z+1) → ℕ} {Ready : Bank w → Prop}

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BinPacking.CookLevin.OutputOrder
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

end BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

namespace BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch

open StatementCircuit

namespace Batch

variable {ι : Type*}

theorem cost_ofFn {n : Nat} (es : Fin n → Expr ι) :
    cost (List.ofFn es) = ∑ i, (es i).size := by
  simp [cost, List.map_ofFn, List.sum_ofFn]

end Batch

namespace Fragment

variable {inputs : Nat}

end Fragment

namespace Frame

variable {inputs width oldWidth newWidth : Nat}

theorem step_gate_count_sum (f : Frame inputs oldWidth)
    (es : Fin newWidth → Expr (Fin oldWidth)) :
    (f.step es).fragment.gates.length = f.fragment.gates.length + ∑ i, (es i).size := by
  rw [step_gate_count, Batch.cost_ofFn]

end Frame

end BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch

namespace BinPackingGames.Foundations.Complexity.CookLevin.PositionMachine

open Turing MachineComposition TransitionTemplate

section Statements

variable {K Λ σ : Type} [DecidableEq K]

end Statements

end BinPackingGames.Foundations.Complexity.CookLevin.PositionMachine

namespace BinPackingGames.Foundations.Complexity.CookLevin.PostfixAlignment

open StatementCircuit CircuitBatch PostfixModel

variable {ι : Type*}

end BinPackingGames.Foundations.Complexity.CookLevin.PostfixAlignment

namespace BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

open Turing StatementCircuit

variable {K : Type} (Γ : K → Type) (σ : Type)

variable {Γ σ} [∀ k, DecidableEq (Γ k)]

variable {Λ : Type} [DecidableEq K] [Fintype σ] [DecidableEq σ]
variable [∀ k, Fintype (Γ k)] [DecidableEq Λ]

variable [Fintype Λ]

end BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

namespace BinPackingGames.Foundations.Complexity.CookLevin.OutputOrder

open StatementCircuit

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

end BinPackingGames.Foundations.Complexity.CookLevin.OutputOrder

end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchSortCompare
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP.VerifierNetwork

/-- Comparison costs a linear number of AND/OR/NOT expression nodes. -/
theorem leExpr_size {ι : Type*} {w : ℕ} (x y : Fin w → ι) :
    (leExpr x y).size = 15 * w + 1 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [leExpr, sameBit, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.size,
      ih, Nat.mul_succ]
    omega

/-- Evaluating the comparison gives the exact numerical order of the bit records. -/
theorem leExpr_eval {ι : Type*} {w : ℕ} (x y : Fin w → ι) (z : ι → Bool) :
    (leExpr x y).eval z = decide (value (z ∘ x) ≤ value (z ∘ y)) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have hx := value_lt (fun i : Fin w => z (x i.succ))
    have hy := value_lt (fun i : Fin w => z (y i.succ))
    cases ax : z (x 0) <;> cases ay : z (y 0) <;>
      simp [leExpr, sameBit, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
        ax, ay, ih, value, Function.comp_def] <;> omega

/-- The two alternative fields of a multiplexer are selected by the comparator's decision. -/
theorem mux_eval {ι : Type*} (flag yes no : Expr ι) (x : ι → Bool) :
    (mux flag yes no).eval x = if flag.eval x then yes.eval x else no.eval x := by
  cases h : flag.eval x <;>
    simp [mux, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval, h]

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryFrameEncoding
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryFrameEncoding

open VPVNP VerifierNetwork

variable {σ τ : Type*} {o w : ℕ}

/-- Output words, indexed by word and bit, together with the validity flag. -/
abbrev Outputs (o w : ℕ) := (Fin o × Fin w) ⊕ Unit

/-- One AND/NOT program and references to all outputs of its geometry frame. -/
structure Table (σ : Type*) (o w : ℕ) where
  /-- Number of shared AND/NOT gates. -/
  size : ℕ
  /-- Ordered program containing the gates. -/
  program : BooleanTranscript.Program σ size
  /-- Reference to the validity flag. -/
  valid : Ref Bool σ size
  /-- References to the bits of all output words, in frame order. -/
  bit : Fin o → Fin w → Ref Bool σ size

variable [Fintype σ]

noncomputable def selected (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool)
    (i : Outputs o w) : BooleanTranscript.Circuit τ (f.circuitSize i) :=
  CookCircuit.toTranscriptWith (f.core.toCircuit (Fintype.equivFin _ i))
    (pins ∘ (Fintype.equivFin σ).symm)

/-- Compile the gate list once and select all live outputs. The same primary input
can occur at several pins, and a pin can instead be a fixed constant. -/
noncomputable def compile (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool) : Table τ o w where
  size := f.circuitSize (.inr ())
  program := (selected f pins (.inr ())).program
  valid := (selected f pins (.inr ())).output
  bit i j := (selected f pins (.inl (i, j))).output

end GeometryFrameEncoding

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSitePrivate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM TeamPrivateTape TeamPrivateFragment TeamSiteChoices

variable {Q Γ : Type} {m g w r k : ℕ}

/-- A signed RAM result uses exactly the bits on a bounded native path. -/
theorem Macro.eval_iff (M : Macro Q Γ m g) (fuel : ℕ) (vs : List (Word w)) (bits : List Bool)
    (result : TeamRAM.Sign) :
    M.eval fuel vs bits = some result ↔
      ∃ n < fuel, ∃ out u, Run (trackTable M.alphabet M.table) n M.start (M.initial vs) bits out u ∧
        TeamPrivateCall.sign out = result := by
  constructor
  · intro h
    obtain ⟨⟨out,u⟩, hn, hs⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n,hf,run⟩ := TeamPrivateCall.evaluate_spec hn
    exact ⟨n,hf,out,u,run,hs⟩
  · rintro ⟨n, hf, out, u, run, h⟩
    simp [Macro.eval, TeamPrivateCall.evaluate_of_run run hf, h]

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteTimedMacro
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Macro

open VPVNP.RAMTape VPVNP.BurstRAM TeamPrivateTape TeamPrivateFragment TeamSiteChoices
open TeamPrivateTimeout TeamPrivateCall

variable {Q Γ : Type} {m g w : ℕ} (M : TeamSite.Macro Q Γ m g) (mark : Γ)

/-- The true symbol tapes loaded from the burst, extended by the independently
prepared unary meter on tape zero. -/
def timedSymbols (n : ℕ) (vs : List (Word w)) :=
  timedTapes M.alphabet.blank mark [] n
    (input M.alphabet.blank M.digit M.inputTape (inputBits vs))

/-- The private tracks after data loading and trusted timer installation. -/
noncomputable def timedInitial (n : ℕ) (vs : List (Word w)) :=
  tracks M.alphabet (M.timedSymbols mark n vs)

/-- The transition table in the actual native bit-track control. -/
noncomputable def timedTable :=
  trackTable M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table)

/-- Signed result of the native timed call, with the exact private path bits. -/
noncomputable def timedEval (n : ℕ) (vs : List (Word w)) (bits : List Bool) : Option TeamRAM.Sign :=
  (evaluate (M.timedTable mark) (n+1) M.start (M.timedInitial mark n vs) bits).map (fun z => sign z.1)

end TeamSite.Macro

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyRAMSum
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- One probe of the current team subtotal. Advance by one row's width. -/
def sumOne : Code := .block [.load 54 48, .binary .add 52 52 54,
  .binary .add 48 48 49, .binary .add 51 51 63]

/-- The column loop. Registers 48–52 carry the pointer, stride, team limit,
current team, and sum. Register 63 holds one. -/
def sumColumn : Code := .whileLt 51 50 sumOne

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyRAMTotals
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Select the current column and zero the accumulator and team counter. -/
def startColumn : Code := .block [.binary .add 48 59 56, .constant 51 0, .constant 52 0]

/-- Write the completed global sum at its own coordinate. -/
def finishColumn : Code := .block [.binary .add 54 58 56, .store 54 52, .binary .add 56 56 63]

/-- Scan one complete team column, store it and advance the coordinate index. -/
def columnBody : Code := .seq startColumn (.seq sumColumn finishColumn)

/-- Collect all parameter exponents and gadget multiplicities. -/
def aggregate : Code := .whileLt 56 49 columnBody

/-- Addresses and dimensions for a common broadcast and its totals. -/
structure TotalsFrame where
  /-- Number of parameter and gadget coordinates combined. -/
  dim : ℕ
  /-- Number of teams. -/
  teams : ℕ
  /-- Word address of the first decoded subtotal. -/
  claims : ℕ
  /-- Word address of the first global total. -/
  totals : ℕ

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyRAMCode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

/-- Slots 32–35 give the local tally base, dimension, record base and record count. -/
def scatterSetup : Code := .block [
  readFrame 48 60 61 32, readFrame 49 60 61 33, readFrame 50 60 61 34,
  readFrame 52 60 61 35, .binary .add 51 52 52, .binary .add 51 50 51,
  .constant 63 1]

/-- Slots 36–38,40 give the input bit address, decoded base, team count, and bit width. -/
def packSetup : Code := .block [
  readFrame 50 60 61 36, readFrame 53 60 61 37, readFrame 51 60 61 38,
  readFrame 54 60 61 33, .binary .mul 51 51 54, readFrame 52 60 61 40, .constant 63 1]

/-- Compute the beginning of the current team's row using its public number in slot 39. -/
def verifySetup : Code := .block [
  readFrame 48 60 61 32, readFrame 49 60 61 33, readFrame 50 60 61 37,
  readFrame 54 60 61 39, .binary .mul 54 54 49, .binary .add 50 50 54,
  .binary .add 49 48 49, .constant 63 1]

/-- Start the column scan at coordinate zero. The final output bank is in slot 41. -/
def aggregateSetup : Code := .block [
  readFrame 49 60 61 33, readFrame 50 60 61 38, readFrame 58 60 61 41,
  readFrame 59 60 61 37, .constant 56 0, .constant 63 1]

/-- The complete fixed native subprogram for the two subtotal vectors. -/
def stage : Code := .block [
  scatterSetup, DiagonalTallyScatter.scatter, packSetup, DiagonalTallyBits.pack,
  verifySetup, verifyRow, aggregateSetup, aggregate]

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchSort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP VPVNP.VerifierNetwork VPVNP.RAMSort
open BinPackingGames.Foundations.Complexity.CookLevin

variable {σ : Type*} [Fintype σ] {b w : ℕ}

theorem step_size {τ ρ : Type*} [Fintype τ] [Fintype ρ]
    (f : Frame σ τ) (es : ρ → Expr τ) :
    (f.step es).size = f.size + ∑ j, (es j).size := by
  simp only [Frame.step, Frame.size, CircuitBatch.Frame.step_gate_count_sum,
    StatementCircuit.Expr.size_rename]
  congr 1
  exact (Fintype.equivFin ρ).symm.sum_comp (fun j => (es j).size)

theorem flags_size (f : Frame σ (Pins b w)) (j : ℕ) (hj : j < b) :
    (f.step (flags j hj)).size = f.size + 2 ^ b * (16 * w + 1) := by
  rw [step_size, Fintype.sum_sum_type]
  simp only [flags, StatementCircuit.Expr.size, leExpr_size, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  ring

theorem move_size (j : ℕ) (hj : j < b) (dir : ℕ → Bool) (i : Pins b w) :
    (move j hj dir i).size = 8 := by
  dsimp only [move]
  split <;> split <;> rfl

/-- Exact gate count of a layer in the AND/OR/NOT fragment. -/
theorem layer_size (f : Frame σ (Pins b w)) (j : ℕ) (hj : j < b) (dir : ℕ → Bool) :
    (layer f j hj dir).size = f.size + 2 ^ b * (24 * w + 1) := by
  simp only [layer, step_size (f.step (flags j hj)), flags_size, move_size, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  ring

theorem layer_row (f : Frame σ (Pins b w)) (j : ℕ) (hj : j < b)
    (dir : ℕ → Bool) (x : σ → Bool) (i : Fin (2 ^ b)) :
    (fun k => (layer f j hj dir).eval x (i, k)) =
      let p := mate j hj i
      let own := fun k => f.eval x (i, k)
      let other := fun k => f.eval x (p, k)
      let up := if i.val < p.val then dir i.val else !(dir i.val)
      if up then (if value own ≤ value other then own else other)
      else (if value own ≤ value other then other else own) := by
  dsimp only
  funext k
  simp only [layer, Frame.step_eval, move, apply_ite]
  split <;> simp [mux_eval, StatementCircuit.Expr.eval, flags, leExpr_eval, Function.comp_def, ite_apply]

/-- Bitwise routing realizes the integer compare-exchange layer at each occupied
and padding slot. -/
theorem represents_layer {f : Frame σ (Pins b w)} {x : σ → Bool} {a : ℕ → ℕ}
    (h : Represents f x a) (j : ℕ) (hj : j < b) (dir : ℕ → Bool) :
    Represents (layer f j hj dir) x (comparatorLayer j dir a) := by
  intro i
  rw [layer_row]
  dsimp only
  have hi' := h i
  have hp' := h (mate j hj i)
  simp only [hi', hp']
  cases hd : dir i.val <;> by_cases hi : i.val < (mate j hj i).val <;>
    by_cases hl : a i.val ≤ a (mate j hj i).val <;>
    simp only [mate] at hi hl hp' ⊢ <;>
    simp [hi, hl, hd, comparatorLayer, lower, upper, min_def, max_def, hi', hp']
  all_goals omega

theorem strides_size (dir : ℕ → Bool) (k : ℕ) (hk : k ≤ b) (f : Frame σ (Pins b w)) :
    (strides dir k hk f).size = f.size + k * (2 ^ b * (24 * w + 1)) := by
  induction k generalizing f with
  | zero => simp [strides]
  | succ k ih => rw [strides, ih, layer_size]; ring

theorem represents_strides (dir : ℕ → Bool) (k : ℕ) (hk : k ≤ b)
    {f : Frame σ (Pins b w)} {x : σ → Bool} {a : ℕ → ℕ} (h : Represents f x a) :
    Represents (strides dir k hk f) x (runStrides k dir a) := by
  induction k generalizing f a with
  | zero => exact h
  | succ k ih => exact ih _ (represents_layer h k (by omega) dir)

theorem represents_phases (k : ℕ) (hk : k ≤ b) {f : Frame σ (Pins b w)}
    {x : σ → Bool} {a : ℕ → ℕ} (h : Represents f x a) :
    Represents (phases k hk f) x (runPhases k a) := by
  induction k with
  | zero => exact h
  | succ k ih => exact represents_strides _ _ hk (ih (by omega))

/-- A sort uses at most a quadratic number of addressed layers. -/
theorem phases_size (k : ℕ) (hk : k ≤ b) (f : Frame σ (Pins b w)) :
    (phases k hk f).size ≤ f.size + k ^ 2 * (2 ^ b * (24 * w + 1)) := by
  induction k with
  | zero => simp [phases]
  | succ k ih =>
    rw [phases, strides_size]
    have hh := ih (by omega)
    calc
      _ ≤ (f.size + k ^ 2 * (2 ^ b * (24 * w + 1))) + (k + 1) * (2 ^ b * (24 * w + 1)) :=
        Nat.add_le_add_right hh _
      _ ≤ _ := by rw [Nat.add_assoc, ← Nat.add_mul]; gcongr; nlinarith

/-- The outputs of the Boolean DAG are the records of the ascending Batcher sort.
The earlier gates of an incoming frame remain shared by all outputs. -/
theorem phases_correct (f : Frame σ (Pins b w)) (x : σ → Bool) :
    (fun i : Fin (2 ^ b) => value (fun k => (phases b le_rfl f).eval x (i, k))) =
      sort b true (fun i => value (fun k => f.eval x (i, k))) := by
  let a (j : ℕ) := if h : j < 2 ^ b then value (fun k => f.eval x (⟨j,h⟩, k)) else 0
  have ha : Represents f x a := fun i => by simp [a, i.isLt]
  have he := represents_phases b le_rfl ha
  have hs := block_runPhases b 0 a
  simp only [Nat.zero_mod, decide_true] at hs
  have hab : block b 0 a = fun i => value (fun k => f.eval x (i, k)) := by
    funext i
    simp [block, a, i.isLt]
  rw [hab] at hs
  funext i
  exact (he i).trans (by simpa [block, a, i.isLt] using congrFun hs i)

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchLookup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup

open BorderVNP.ParseBatchSort

/-- The numeric sort key of concatenated fields has the high field in the high bits. -/
theorem value_prepend {a w : ℕ} (head : Fin a → Bool) (tail : Fin w → Bool) :
    value (prepend head tail) = value head * 2 ^ w + value tail := by
  induction a with
  | zero => simp [prepend, value]
  | succ a ih =>
    simp only [prepend, value, Fin.cons_zero, Fin.cons_succ]
    change (head 0).toNat * 2 ^ (w + a) + value (prepend (fun i => head i.succ) tail) = _
    rw [ih, pow_add]
    ring

/-- The numeric address/tag key is recovered by discarding exactly the low field. -/
theorem bits_key {a w : ℕ} (address : Fin a → Bool) (request : Bool) (tail : Fin w → Bool) :
    value (bits address request tail) / 2 ^ w = 2 * value address + request.toNat := by
  have hval : value (bits address request tail) =
      value tail + (2 * value address + request.toNat) * 2 ^ w := by
    rw [bits, value_prepend]
    simp only [value, Fin.cons_zero, Fin.cons_succ, pow_succ]
    ring
  rw [hval, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (value_lt _), zero_add]

end ParseBatchLookup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACallInversion
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- The equality test consumes exactly one tick and runs its actual branch. -/
theorem eq_split {x y : Reg} {a b : Code} {s m es t mt}
    (h : Runs pub macros (.ifEq x y a b) s m es t mt) :
    ∃ gs, es = tick w :: gs ∧ Runs pub macros (if s x = s y then a else b) s m gs t mt := by
  cases h with
  | atom ha _ _ => cases ha
  | ifEq hr => exact ⟨_,rfl,hr⟩

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchWordArithmetic
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ : Type*} {w : ℕ}

theorem bitSum (z : σ → Bool) (a b c : Expr σ) :
    2 * ((nextCarry a b c).eval z).toNat + ((xorBit (xorBit a b) c).eval z).toNat =
      (a.eval z).toNat + (b.eval z).toNat + (c.eval z).toNat := by
  cases ha : a.eval z <;> cases hb : b.eval z <;> cases hc : c.eval z <;>
    simp [nextCarry, xorBit, StatementCircuit.Expr.eval, ha, hb, hc]

/-- Including the carry bit gives the exact sum of the two input values. -/
theorem sumWord_value_carry (z : σ → Bool) (cin : Bool) (a b : Fin w → Expr σ) :
    ((carryWord cin a b).eval z).toNat * 2^w + wordValue z (sumWord cin a b) =
      wordValue z a + wordValue z b + cin.toNat := by
  induction w with
  | zero => simp [carryWord, wordValue, value, StatementCircuit.Expr.eval]
  | succ w ih =>
    let atail := fun (i : Fin w) => a i.succ
    let btail := fun (i : Fin w) => b i.succ
    let c := carryWord cin atail btail
    have ht := ih atail btail
    change ((nextCarry (a 0) (b 0) c).eval z).toNat * 2^(w+1) +
      (((xorBit (xorBit (a 0) (b 0)) c).eval z).toNat * 2^w +
        wordValue z (sumWord cin atail btail)) =
      ((a 0).eval z).toNat * 2^w + wordValue z atail +
        (((b 0).eval z).toNat * 2^w + wordValue z btail) + cin.toNat
    calc
      _ = (2 * ((nextCarry (a 0) (b 0) c).eval z).toNat +
        ((xorBit (xorBit (a 0) (b 0)) c).eval z).toNat) * 2^w +
          wordValue z (sumWord cin atail btail) := by rw [pow_succ]; ring
      _ = ((a 0).eval z).toNat * 2^w + ((b 0).eval z).toNat * 2^w +
          ((c.eval z).toNat * 2^w + wordValue z (sumWord cin atail btail)) := by
        rw [bitSum]
        ring
      _ = _ := by dsimp only [c]; rw [ht]; ring

/-- The value of a sum when it fits in the record width. -/
theorem addWord_value (z : σ → Bool) (a b : Fin w → Expr σ)
    (h : wordValue z a + wordValue z b < 2^w) :
    wordValue z (addWord a b) = wordValue z a + wordValue z b := by
  have hsum := sumWord_value_carry z false a b
  cases hc : (carryWord false a b).eval z <;> simp [hc, addWord] at hsum ⊢ <;> omega

theorem complement_value (z : σ → Bool) (a : Fin w → Expr σ) :
    wordValue z (fun i => StatementCircuit.Expr.not (a i)) + wordValue z a + 1 = 2^w := by
  induction w with
  | zero => simp [wordValue, value]
  | succ w ih =>
    have ht := ih (fun i => a i.succ)
    cases h : (a 0).eval z <;>
      simp only [wordValue, value, StatementCircuit.Expr.eval, h, Bool.not_true, Bool.not_false,
        Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, zero_add, pow_succ] at ht ⊢ <;> omega

/-- Exact value of subtraction for a non-underflowing pair of unsigned operands. -/
theorem subWord_value (z : σ → Bool) (a b : Fin w → Expr σ) (h : wordValue z b ≤ wordValue z a) :
    wordValue z (subWord a b) = wordValue z a - wordValue z b := by
  let neg := fun i => StatementCircuit.Expr.not (b i)
  have hc := complement_value z b
  have hs := sumWord_value_carry z true a neg
  have hl := value_lt (fun i => ((sumWord true a neg) i).eval z)
  change wordValue z (sumWord true a neg) < 2^w at hl
  change wordValue z neg + wordValue z b + 1 = 2^w at hc
  change wordValue z (sumWord true a neg) = _
  cases he : (carryWord true a neg).eval z <;> simp only [he, Bool.toNat_false, Bool.toNat_true,
    zero_mul, one_mul, zero_add] at hs <;> omega

/-- The carry grows linearly with the word width when each input bit has bounded cost. -/
theorem carryWord_size_le (cin : Bool) (a b : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (hb : ∀ i, (b i).size ≤ D) :
    (carryWord cin a b).size ≤ 1 + (4*D+4)*w := by
  induction w with
  | zero => simp [carryWord, StatementCircuit.Expr.size]
  | succ w ih =>
    have ht := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => ha i.succ) (fun i => hb i.succ)
    have := ha 0
    have := hb 0
    simp only [carryWord, nextCarry, StatementCircuit.Expr.size, Nat.mul_succ]
    omega

/-- Each output bit has linear expression cost in the width. -/
theorem sumWord_size_le (cin : Bool) (a b : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (hb : ∀ i, (b i).size ≤ D) (i : Fin w) :
    (sumWord cin a b i).size ≤ (8*D+8)*w + 8*D + 14 := by
  induction w with
  | zero => exact i.elim0
  | succ w ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have ht := carryWord_size_le cin (fun i => a i.succ) (fun i => b i.succ) D
        (fun i => ha i.succ) (fun i => hb i.succ)
      have := ha 0
      have := hb 0
      simp only [sumWord, Fin.cons_zero, xorBit, StatementCircuit.Expr.size, Nat.mul_succ]
      nlinarith
    · have ht := ih (fun i => a i.succ) (fun i => b i.succ)
        (fun i => ha i.succ) (fun i => hb i.succ) j
      simp only [sumWord, Fin.cons_succ, Nat.mul_succ]
      omega

/-- Subtraction's complement costs one extra NOT per input-bit occurrence. -/
theorem subWord_size_le (a b : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (hb : ∀ i, (b i).size ≤ D) (i : Fin w) :
    (subWord a b i).size ≤ (8*(D+1)+8)*w + 8*(D+1) + 14 :=
  sumWord_size_le true a (fun j => .not (b j)) (D+1) (fun j => (ha j).trans (Nat.le_succ _))
    (fun j => Nat.succ_le_succ (hb j)) i

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchExprSubstitution
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin

variable {ι κ : Type*} {w : ℕ}

/-- The interpreted plugged expression is the original expression on the computed inputs. -/
theorem plugExpr_eval (f : ι → Expr κ) (e : Expr ι) (x : κ → Bool) :
    (plugExpr f e).eval x = e.eval (fun i => (f i).eval x) := by
  induction e <;> simp_all [plugExpr, StatementCircuit.Expr.eval]

/-- Replacing input pins by expressions of size at most `D` multiplies total size by at
most `D`, even if every occurrence is copied. -/
theorem plugExpr_size (f : ι → Expr κ) (e : Expr ι) {D : ℕ} (hd : 1 ≤ D)
    (hf : ∀ i, (f i).size ≤ D) : (plugExpr f e).size ≤ e.size * D := by
  induction e <;> simp_all [plugExpr, StatementCircuit.Expr.size, Nat.add_mul] <;> omega

/-- Comparison tests the mathematical order on the unsigned values. -/
theorem wordLE_eval (a b : Fin w → Expr ι) (x : ι → Bool) :
    (wordLE a b).eval x = decide (wordValue x a ≤ wordValue x b) := by
  rw [wordLE, plugExpr_eval, leExpr_eval]
  rfl

/-- Explicit cost of comparing two computed words with a common per-bit expression bound. -/
theorem wordLE_size (a b : Fin w → Expr ι) {D : ℕ} (hd : 1 ≤ D)
    (ha : ∀ k, (a k).size ≤ D) (hb : ∀ k, (b k).size ≤ D) :
    (wordLE a b).size ≤ (15*w+1)*D := by
  simpa only [wordLE, leExpr_size] using
    plugExpr_size (Sum.elim a b) (leExpr (fun k => Sum.inl k) (fun k => Sum.inr k)) hd
      (fun i => Sum.recOn i ha hb)

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedScan

open ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ : Type*} {k w : ℕ}

theorem equalKey_eval {ι : Type*} (a b : Fin k → ι) (x : ι → Bool) :
    (equalKey a b).eval x = decide (value (x ∘ a) = value (x ∘ b)) := by
  simp only [equalKey, StatementCircuit.Expr.eval, leExpr_eval]
  by_cases h : value (x ∘ a) = value (x ∘ b)
  · simp [h]
  · simp [h]
    omega

theorem row_size (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (t : ℕ) (b : Fin w) :
    (rowExpr key width t b).size ≤ 60*k+16*w+33 := by
  cases t with
  | zero => simp [rowExpr, StatementCircuit.Expr.size]
  | succ t =>
    have h := sumWord_size_le false
      (fun i : Fin w => (StatementCircuit.Expr.input (.inl (width (t+1) i)) : Expr (Previous σ (t+1) w)))
      (fun i : Fin w => StatementCircuit.Expr.input (.inr (Fin.last t,i))) 1
      (fun _ => le_rfl) (fun _ => le_rfl) b
    simp only [rowExpr, mux, equalKey, StatementCircuit.Expr.size, leExpr_size, addWord]
    omega

variable [Fintype σ]

theorem scan_old (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ)
    (t : ℕ) (x : σ → Bool) (i : Fin t) (b : Fin w) :
    (scan key width (t+1)).eval x (i.castSucc,b) = (scan key width t).eval x (i,b) := by
  simp only [scan, Frame.subst_eval, advance, Frame.select_eval, retain, Fin.lastCases_castSucc,
    Frame.withInput_eval_inl, Frame.withInput_eval_inr]

theorem scan_new (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ)
    (t : ℕ) (x : σ → Bool) (b : Fin w) :
    (scan key width (t+1)).eval x (Fin.last t,b) =
      (rowExpr key width t b).eval ((scan key width t).withInput.eval x) := by
  simp only [scan, Frame.subst_eval, advance, Frame.select_eval, retain, Fin.lastCases_last,
    Frame.withInput_eval_inr, Frame.step_eval]
  congr 1
  funext p
  exact Frame.initial_eval id _ p

/-- A table of `rows` wire records needs only `rows*w*(60*k+16*w+33)` Boolean gates. -/
theorem scan_size (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ) :
    (scan key width rows).size ≤ rows * (w*(60*k+16*w+33)) := by
  induction rows with
  | zero => simp [scan]
  | succ t ih =>
    have h := Frame.step_size_le (Frame.initial (id : Previous σ t w → _))
      (rowExpr key width t) _ (row_size key width t)
    simp only [Frame.initial_size, zero_add, Fintype.card_fin] at h
    simpa only [scan, Frame.subst_size, Frame.withInput_size, advance, Frame.select_size,
      Nat.succ_mul] using Nat.add_le_add ih h

/-- When run totals fit in the output word, every row gives its exact inclusive run total.
No assumption on sorting is needed for this contiguous-run version. -/
theorem scan_value (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ)
    (x : σ → Bool) (fits : ∀ j < rows, segmentTotal (read x key) (read x width) j < 2^w)
    (i : Fin rows) : value (fun b => (scan key width rows).eval x (i,b)) =
      segmentTotal (read x key) (read x width) i.val := by
  induction rows with
  | zero => exact i.elim0
  | succ t ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.val_last, scan_new]
      cases t with
      | zero => simp [rowExpr, segmentTotal, StatementCircuit.Expr.eval, read, Function.comp_def]
      | succ t =>
        let f := scan key width (t+1)
        let z := f.withInput.eval x
        let flag : Expr (Previous σ (t+1) w) := equalKey (Sum.inl ∘ key (t+1)) (Sum.inl ∘ key t)
        let cur := fun i : Fin w => (StatementCircuit.Expr.input (.inl (width (t+1) i)) : Expr (Previous σ (t+1) w))
        let prev := fun i : Fin w => (StatementCircuit.Expr.input (.inr (Fin.last t, i)) : Expr (Previous σ (t+1) w))
        have hf : flag.eval z = decide (read x key (t+1) = read x key t) := by
          simp [flag, z, equalKey_eval, read, Function.comp_def]
          rfl
        have hc : wordValue z cur = read x width (t+1) := by
          simp [wordValue, z, cur, StatementCircuit.Expr.eval, read, Function.comp_def]
        have hp : wordValue z prev = segmentTotal (read x key) (read x width) t := by
          simpa [wordValue, z, prev, StatementCircuit.Expr.eval, f] using
            ih (fun j hj => fits j (by omega)) (Fin.last t)
        change value (fun b => (mux flag (addWord cur prev b) (cur b)).eval z) = _
        by_cases he : read x key (t+1) = read x key t
        · simp only [mux_eval, hf, he, decide_true, ite_true, segmentTotal]
          have hfit := fits (t+1) (by omega)
          rw [segmentTotal, ite_eq_left he, ← hc, ← hp] at hfit
          exact (addWord_value z cur prev hfit).trans (congrArg₂ Nat.add hc hp)
        · simp only [mux_eval, hf, he, decide_false, Bool.false_eq_true, ite_false,
            segmentTotal, Nat.add_zero]
          exact hc
    · simpa only [scan_old, Fin.val_castSucc] using ih (fun j hj => fits j (by omega)) j

/-- Reading exclusive offsets adds only one subtraction per row. -/
theorem offsetScan_size (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ) :
    (offsetScan key width rows).size ≤ rows * (w*(60*k+40*w+63)) := by
  have h := Frame.step_size_le (scan key width rows).withInput (offsetBits width rows)
    (24*w+30) (fun i => subWord_size_le _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) i.2)
  simp only [Frame.withInput_size, Fintype.card_prod, Fintype.card_fin] at h
  have hs := scan_size key width rows
  change (offsetScan key width rows).size ≤ _ at h
  calc
    _ ≤ (scan key width rows).size + rows*w*(24*w+30) := h
    _ ≤ rows*(w*(60*k+16*w+33)) + rows*w*(24*w+30) := Nat.add_le_add_right hs _
    _ = _ := by ring

/-- For a sorted table the exclusive offset sums precisely the widths of earlier rows
in the same bucket. -/
theorem offsetScan_value (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ)
    (x : σ → Bool) (fits : ∀ j < rows, segmentTotal (read x key) (read x width) j < 2^w)
    (sorted : ∀ i j, i ≤ j → j < rows → read x key i ≤ read x key j) (i : Fin rows) :
    value (fun b => (offsetScan key width rows).eval x (i,b)) =
      ∑ j ∈ Finset.range i.val, if read x key j = read x key i then read x width j else 0 := by
  let z := (scan key width rows).withInput.eval x
  let total := fun b : Fin w => (StatementCircuit.Expr.input (.inr (i,b)) : Expr (Previous σ rows w))
  let cur := fun b : Fin w => (StatementCircuit.Expr.input (.inl (width i b)) : Expr (Previous σ rows w))
  have ht : wordValue z total = segmentTotal (read x key) (read x width) i := by
    simpa [wordValue, z, total, StatementCircuit.Expr.eval] using scan_value key width rows x fits i
  have hc : wordValue z cur = read x width i := by
    simp [wordValue, z, cur, StatementCircuit.Expr.eval, read, Function.comp_def]
  have hle : wordValue z cur ≤ wordValue z total := by
    rw [hc, ht]
    exact width_le_total _ _ _
  simp only [offsetScan, Frame.step_eval, offsetBits]
  change wordValue z (subWord total cur) = _
  rw [subWord_value _ _ _ hle, hc, ht]
  exact total_sub_eq_sum _ _ _ (fun a b hab hbi => sorted a b hab (lt_of_le_of_lt hbi i.isLt))

end PackedScan

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePairDirectoryKernel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Initialize the local counters and decode source and destination from the row-major key. -/
def start : Code := .block [.copy 20 0,.copy 21 1,.copy 22 1,.copy 23 1,.copy 24 1,
  .copy 25 0,.copy 26 0,.copy 27 0,.binary .div 28 9 5,.binary .mod 29 9 5]

def sortDigits : Code := .ifLt 31 30 (.block [.copy 32 31,.copy 33 30,.copy 34 1])
  (.block [.copy 32 30,.copy 33 31,.copy 34 0])

def updateFlag : Code := .ifEq 30 31 (.copy 24 0) .nop

def updateVertex : Code := .ifEq 20 0 (.copy 26 34)
  (.block [.binary .mul 35 34 23,.binary .add 27 27 35,.binary .add 23 23 23])

def prepare : Code := .block [.binary .div 30 28 21,.binary .mod 30 30 3,
  .binary .div 31 29 21,.binary .mod 31 31 3,sortDigits,
  .binary .mul 32 32 3,.binary .add 32 32 33]

def accumulate : Code := .block [updateFlag,.binary .mul 35 32 22,.binary .add 25 25 35,
  updateVertex,.binary .mul 22 22 10,.binary .mul 21 21 3,.binary .add 20 20 1]

/-- One complete native digit iteration. Registers 30 through 35 are temporary. -/
def body : Code := .seq prepare accumulate

/-- The complete digit scan, before writing the result to the output directory. -/
def kernel : Code := .seq start (.whileLt 20 4 body)

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePairDirectoryPass
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

def storeFields : Code := .block [.constant 35 3,.binary .mul 36 9 35,.binary .add 36 7 36,
  .store 36 24,.binary .add 36 36 1,.binary .mul 35 25 2,.binary .add 35 35 26,
  .binary .mul 35 35 6,.store 36 35,.binary .add 36 36 1,.store 36 27]

/-- Store the kind, first packet ordinal and vertex ordinal, then increment the row counter. -/
def commit : Code := .seq storeFields (.binary .add 9 9 1)

/-- Complete native per-key operation. -/
def writeRow : Code := .seq kernel commit

/-- Directory construction, with exactly one digit scan for each ordered pair. -/
def pass : Code := .seq (.copy 9 0) (.whileLt 9 8 writeRow)

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATableModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- Addresses and dimensions carried by the packed scheduling frame. -/
structure TableLayout where
  /-- Base of the public frame. -/
  frame : ℕ
  /-- Number of physical teams. -/
  teams : ℕ
  /-- Number of transmission records. -/
  count : ℕ
  /-- Base of the array of seven-word transmission records. -/
  records : ℕ
  /-- Base of the square table of pair widths. -/
  widths : ℕ
  /-- Base of the cubic table of partner offsets. -/
  offsets : ℕ
  /-- Base of the square table of oriented leg totals. -/
  used : ℕ
  /-- Base of the transmission record prefix ordinals. -/
  ordinals : ℕ

/-- Public transmission columns accessed during schedule construction. -/
structure TableRow where
  /-- Kind zero or one. -/
  kind : ℕ
  /-- First team endpoint. -/
  first : ℕ
  /-- Second team endpoint. -/
  second : ℕ
  /-- The number of wire bits carried by this record. -/
  width : ℕ

/-- Row-major unordered pair key, always in the upper triangle. -/
def TableLayout.pairKey (l : TableLayout) (u v : ℕ) : ℕ := min u v*l.teams+max u v

/-- Width contributed to a specific pair by a prefix of the descriptor table. -/
def TableLayout.pairWidth (l : TableLayout) (row : ℕ → TableRow) (i key : ℕ) : ℕ :=
  ∑ j ∈ range i, if (row j).first ≠ (row j).second ∧ l.pairKey (row j).first (row j).second = key
    then (row j).width else 0

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAScheduledLength
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

def quotientWord : Code := .block [
  .binary .sub 28 18 1, .binary .sub 28 28 29, .binary .div 28 28 5, .binary .add 28 28 1]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATableAddressImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- The unordered pair-width array as the matrix required by the round-robin layout. -/
def TableLayout.widthMatrix (l : TableLayout) (row : ℕ → TableRow) (u v : Fin l.teams) : ℕ :=
  l.pairWidth row l.count (u.val*l.teams+v.val)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PrivatePlacementPass
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.PrivatePlacement

open VPVNP.BurstRAM

/-- Read public configuration, calculate the two count-array pointers, and clear the row index. -/
def setup : Code := .block [
  .constant 1 1, .constant 2 2, readFrame 3 62 63 64, readFrame 4 62 63 66,
  readFrame 5 62 63 69, readFrame 6 62 63 87, readFrame 7 62 63 11,
  readFrame 8 62 63 7, .binary .mul 8 2 8, .binary .add 6 6 8,
  .binary .add 7 6 7, readFrame 9 62 63 92, .constant 8 8, .binary .add 9 9 8,
  .load 9 9, .constant 10 0]

/-- Read the original cell, write its new private slot, and add one description
width to that cell's running count. -/
def step : Code := .block [
  .binary .mul 11 2 10, .binary .add 11 3 11, .load 12 11, .binary .add 11 11 1,
  .binary .add 13 6 12, .load 14 13, .binary .add 15 7 12, .load 16 15,
  .binary .add 17 14 9, .binary .add 17 17 16, .store 11 17, .binary .add 16 16 5, .store 15 16,
  .binary .add 10 10 1]

/-- The pass traverses the original sites exactly once. -/
def program : Code := .seq setup (.whileLt 10 4 step)

end RoutingISA.PrivatePlacement

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATableEvents
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- An ordinary unsigned fragment has no private calls, binary choices, or sign operations. -/
def Code.unsigned : Code → Bool
  | .sign .. | .call .. | .choose .. => false
  | .seq a b | .ifLt _ _ a b | .ifEq _ _ a b => a.unsigned && b.unsigned
  | .whileLt _ _ a => a.unsigned
  | _ => true

theorem atom_positive {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {bs : List Bool} {v : List (Word w)} {z : TeamRAM.Sign}
    (hc : c.unsigned = true) (ha : (c.atom pub macros s).advance bs v = some (t,z)) :
    bs = [] ∧ z = .plus := by
  cases c with
  | binary op d x y =>
    by_cases h : (op = .div ∨ op = .mod) ∧ s y = 0
    · simp only [Code.atom, ite_eq_left h, TeamRAM.Instr.advance, reduceCtorEq] at ha
    · simp only [Code.atom, ite_eq_right h] at ha
      cases bs <;> cases v <;> simp_all [TeamRAM.Instr.advance]
  | load | store =>
    cases bs <;> cases v with
    | nil => simp_all [Code.atom, TeamRAM.Instr.advance]
    | cons v vs => cases vs <;> simp_all [Code.atom, TeamRAM.Instr.advance]
  | _ => cases bs <;> cases v <;> simp_all [Code.unsigned, Code.atom, TeamRAM.Instr.advance]

/-- Every recorded event in a successfully executed unsigned program consumes no
choices and contributes positive sign. This includes all loop guards. -/
theorem Runs.unsigned_events {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (r : Runs pub macros c s m es t mt) (hc : c.unsigned = true) :
    ∀ e ∈ es, e.choices = [] ∧ e.sign = .plus := by
  induction r with
  | atom _ _ ha =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact atom_positive hc ha
  | seq _ _ ih ih' =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
    exact fun e he => (List.mem_append.mp he).elim (ih hl e) (ih' hr e)
  | ifLt _ ih | ifEq _ ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨rfl,rfl⟩
    · exact ih (by split <;> assumption) e he
  | choose => contradiction
  | whileDone =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨rfl,rfl⟩
  | whileStep _ _ _ ih ih' =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨rfl,rfl⟩
    · exact (List.mem_append.mp he).elim (ih hc e) (ih' hc e)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterDigits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

/-- Origin of a bit in the owned part of the fixed packet reservation. -/
inductive Mode
  | selector | crossing | privateBit | unused
  deriving DecidableEq

/-- Realization of a position. A private position supplies exactly one Boolean choice. -/
inductive Digit
  | selector | crossing | privateBit (bit : Bool) | unused
  deriving DecidableEq

/-- Instruction kind determined before guessing a local bit. -/
def Digit.mode : Digit → Mode
  | .selector => .selector | .crossing => .crossing | .privateBit _ => .privateBit | .unused => .unused

/-- The fixed code for one locally guessed bit once its branch is selected. -/
def writeLocal (b : Bool) : Code := .block [
  .constant 60 (if b then 1 else 0), .store 38 60, .binary .add 38 38 59]

/-- One physical source word is loaded at the source cursor and stored at the packet cursor. -/
def copyDigit (src : Reg) : Code := .block [
  .load 60 src, .store 38 60, .binary .add src src 59, .binary .add 38 38 59]

/-- Read cursors are 36 and 37, the destination cursor is 38, and 59 contains one. -/
def Mode.code : Mode → Code
  | .selector => copyDigit 36 | .crossing => copyDigit 37
  | .privateBit => .choose (writeLocal true) (writeLocal false)
  | .unused => .binary .add 38 38 59

/-- A fixed packet layout compiles into actual byte-ISA statements, one per reserved word. -/
def program : List Mode → Code
  | [] => .nop
  | a::«as» => .seq a.code (program «as»)

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterDispatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

def scan (key : Reg) (advance : Code) : {k : ℕ} → (Fin k → Code) → Code
  | 0, _ => .reject
  | _+1, branches => .ifEq key 58 (branches 0) (.seq advance (scan key advance (branches ∘ Fin.succ)))

inductive Indexing where
  | selector | coordinate

def Indexing.key : Indexing → Reg | .selector => 43 | .coordinate => 44

def Indexing.advance : Indexing → Code
  | .selector => .binary .add 58 58 59
  | .coordinate => .binary .add 58 58 58

def Indexing.initial : Indexing → Word 8 | .selector => 0 | .coordinate => 1

def Indexing.lookup {k : ℕ} (idx : Indexing) (branches : Fin k → Code) : Code :=
  .seq (.constant 58 idx.initial) (scan idx.key idx.advance branches)

def ownerCode (branches : Bool → Code) : Code :=
  .seq (.constant 58 0) (.ifEq 45 58 (branches false) (.ifEq 45 59 (branches true) .reject))

/-- Finite length-independent layout selection on selector, coordinate, and owner. -/
def dispatch {count a : ℕ} (branch : Fin count → Fin a → Bool → Code) : Code :=
  Indexing.selector.lookup fun k => Indexing.coordinate.lookup fun i => ownerCode (branch k i)

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.LabelIndex
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

/-- Addressed input and output arrays of the chooser. -/
structure Layout where
  /-- Oriented cable triples. -/
  cables : ℕ
  /-- Cable count. -/
  cableCount : ℕ
  /-- Seven-word delivery rows. -/
  deliveries : ℕ
  /-- Delivery count. -/
  deliveryCount : ℕ
  /-- Number of cells in public order. -/
  cells : ℕ
  /-- Per-cell incidence heads. -/
  heads : ℕ
  /-- Four-word incidence nodes. -/
  nodes : ℕ
  /-- Per-cell total delivery width. -/
  data : ℕ
  /-- Ordered-pair cable mean numerators. -/
  cableMean : ℕ
  /-- Per-label data mean numerators. -/
  dataMean : ℕ
  /-- Number of labels. -/
  labels : ℕ

/-- A persistent sparse-list insertion in the natural memory model. -/
def push (m : ℕ → ℕ) (heads nodes ordinal cell dir other width : ℕ) : ℕ → ℕ :=
  let b := nodes+ordinal*4
  let h := heads+cell
  Function.update (Function.update (Function.update (Function.update
    (Function.update m b (m h)) (b+1) dir) (b+2) other) (b+3) width) h (ordinal+1)

/-- Working memory and the two original total volumes. -/
structure Acc where
  /-- Sparse directory in ordinary addressed memory. -/
  mem : ℕ → ℕ
  /-- Cumulative cable volume. -/
  cableTotal : ℕ
  /-- Cumulative data volume. -/
  dataTotal : ℕ

/-- The five passes of the directory builder. -/
inductive Phase where
  | clear | cable | delivery | cableBins | dataBins
  deriving DecidableEq

/-- Number of rows scanned in each pass. -/
def Phase.count (l : Layout) : Phase → ℕ
  | .clear => l.cells
  | .cable => l.cableCount
  | .delivery => l.deliveryCount
  | .cableBins => l.labels*l.labels
  | .dataBins => l.labels

/-- One reference row, reading its actual input columns and writing only its
heads, nodes, demand, or initial means. -/
def Phase.step (p : Phase) (l : Layout) (i : ℕ) (a : Acc) : Acc :=
  let m := a.mem
  match p with
  | .clear => { a with mem := Function.update (Function.update m (l.heads+i) 0) (l.data+i) 0 }
  | .cable =>
    let b := l.cables+i*3
    let x := m b
    let y := m (b+1)
    let d := m (b+2)
    let m' := push m l.heads l.nodes (i*2) x 0 y d
    if x = y then a else { a with mem := push m' l.heads l.nodes (i*2+1) y 1 x d, cableTotal := a.cableTotal+d }
  | .delivery =>
    let b := l.deliveries+i*7
    let dest := l.data+m (b+4)
    let d := m (b+6)
    { a with mem := Function.update m dest (m dest+d), dataTotal := a.dataTotal+d }
  | .cableBins => { a with mem := Function.update m (l.cableMean+i) a.cableTotal }
  | .dataBins => { a with mem := Function.update m (l.dataMean+i) (a.dataTotal*l.labels) }

/-- Memory and volumes after a prefix of a pass. -/
def Phase.prefix (p : Phase) (l : Layout) (a : Acc) : ℕ → Acc
  | 0 => a
  | i+1 => p.step l i (p.prefix l a i)

/-- Registers 0–17 hold the constants, addresses and dimensions during all passes. -/
def Layout.param (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 7
  | 6 => l.cables | 7 => l.cableCount | 8 => l.deliveries | 9 => l.deliveryCount
  | 10 => l.cells | 11 => l.heads | 12 => l.nodes | 13 => l.data
  | 14 => l.cableMean | 15 => l.dataMean | 16 => l.labels | 17 => l.labels*l.labels | _ => 0

/-- The physical registers and memory agree with the sparse directory and its totals. -/
def Ready (l : Layout) (a : Acc) (z : NatState) : Prop :=
  (∀ j : Reg, j.val < 18 → z.reg j = l.param j.val) ∧
    z.reg 18 = a.cableTotal ∧ z.reg 19 = a.dataTotal ∧ z.mem = a.mem

/-- Load the actual public frame and initialize both volumes. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 3,.constant 4 4,.constant 5 7,
  readFrame 6 62 63 6,readFrame 7 62 63 7,readFrame 8 62 63 8,readFrame 9 62 63 9,
  readFrame 10 62 63 11,readFrame 11 62 63 49,readFrame 12 62 63 50,readFrame 13 62 63 51,
  readFrame 14 62 63 52,readFrame 15 62 63 53,readFrame 16 62 63 56,.binary .mul 17 16 16,
  .copy 18 0,.copy 19 0]

/-- Prepend the node with ordinal in register 25 to the incidence list of `cell`. -/
def insertNode (cell other dir : Reg) : Code := .block [
  .binary .add 26 11 cell,.load 27 26,.binary .mul 28 25 4,.binary .add 28 12 28,
  .store 28 27,.binary .add 28 28 1,.store 28 dir,.binary .add 28 28 1,.store 28 other,
  .binary .add 28 28 1,.store 28 24,.binary .add 29 25 1,.store 26 29]

/-- Native calculation for one compressed descriptor or initial bin. -/
def Phase.row : Phase → Code
  | .clear => .block [.binary .add 21 11 20,.store 21 0,.binary .add 21 13 20,.store 21 0]
  | .cable => .block [
    .binary .mul 21 20 3,.binary .add 21 6 21,.load 22 21,.binary .add 21 21 1,
    .load 23 21,.binary .add 21 21 1,.load 24 21,.ifEq 22 23 .nop (.block [.binary .mul 25 20 2,
      insertNode 22 23 0,.binary .add 25 25 1,insertNode 23 22 1,.binary .add 18 18 24])]
  | .delivery => .block [
    .binary .mul 21 20 5,.binary .add 21 8 21,.binary .add 21 21 4,.load 22 21,
    .binary .add 21 21 2,.load 24 21,.binary .add 26 13 22,.load 27 26,
    .binary .add 27 27 24,.store 26 27,.binary .add 19 19 24]
  | .cableBins => .block [.binary .add 21 14 20,.store 21 18]
  | .dataBins => .block [.binary .add 21 15 20,.binary .mul 24 19 16,.store 21 24]

/-- Register that holds a pass's length. -/
def Phase.boundReg : Phase → Reg
  | .clear => 10 | .cable => 7 | .delivery => 9 | .cableBins => 17 | .dataBins => 16

/-- One pass is a zero-initialized counted loop with a single cursor advance per row. -/
def Phase.scan (p : Phase) : Code := .seq (.constant 20 0)
  (.whileLt 20 p.boundReg (.seq p.row (.binary .add 20 20 1)))

/-- Fixed program that initializes the adjacency, per-cell loads and means. -/
def program : Code := .block [setup,Phase.clear.scan,Phase.cable.scan,Phase.delivery.scan,
  Phase.cableBins.scan,Phase.dataBins.scan]

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelISANodes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

/-- Registers 24 and 25 are the linked-list cursor and address scratch. Each row
loads its successor before fetching its orientation, opposite endpoint and width. -/
def readNode : Code := .block [
  .binary .sub 25 24 20, .binary .mul 25 30 25, .binary .add 25 29 25,
  .load 24 25, .binary .add 25 25 20, .load 5 25,
  .binary .add 25 25 20, .load 6 25, .binary .add 25 25 20, .load 8 25,
  .binary .add 25 21 6, .load 7 25]

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelISAScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Add both contributions returned by the single-row kernel. -/
def addWeights : Code := .seq (.binary .add 26 26 9) (.binary .add 27 27 10)

/-- Read, evaluate, and add one actual incidence node. -/
def scanStep : Code := .seq readNode (.seq edgeContrib addWeights)

/-- Follow physical successor links to the first null pointer. -/
def scan : Code := .whileLt 23 24 scanStep

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedAddress
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Cube.Physical.Owned

/-- Prepare the packet index and bank address from the current owned-row cursor. -/
def preparePacket : Code := .block [
  .binary .mod 28 18 13, .binary .div 29 18 13,
  .binary .mod 25 29 2, .binary .div 29 29 2,
  .binary .mul 30 14 10, .binary .add 30 30 15,
  .binary .mod 31 29 12, .binary .div 32 29 12,
  .binary .mul 32 11 32, .binary .add 32 30 32, .binary .mul 32 12 32,
  .binary .add 26 31 32, .binary .mul 26 26 2, .binary .add 26 26 25,
  .binary .mul 26 26 13, .binary .add 26 26 28, .binary .mul 24 26 16,
  .binary .add 24 17 24]

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedEndpoints
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

end Cube.Physical.Owned

namespace RoutingISA.Owned

open VPVNP.BurstRAM Cube.Physical.Owned

/-- Insert each fixed grouping symbol into the corresponding quotient or remainder
tail. Outputs 24 and 25 are the public labels, 29 and 30 their unmodified tails. -/
def prepareSingle : Code := .block [
  .binary .div 29 18 11, .binary .mod 30 18 11,
  .binary .mod 31 29 12, .binary .div 32 29 12, .binary .mul 32 10 32,
  .binary .add 32 14 32, .binary .mul 32 12 32, .binary .add 24 31 32,
  .binary .mod 31 30 12, .binary .div 32 30 12, .binary .mul 32 10 32,
  .binary .add 32 15 32, .binary .mul 32 12 32, .binary .add 25 31 32]

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedFilter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Cube.Physical.Owned

def packetStep : Code := .block [
  .binary .mod 41 29 11, .binary .div 29 29 11, .binary .div 42 41 10, .binary .mod 43 41 10]

/-- Set register 40 to one iff every remaining packet symbol pair increases. -/
def packetFilter : ℕ → Code
  | 0 => .copy 40 1
  | n+1 => .seq packetStep (.ifLt 42 43 (packetFilter n) (.copy 40 0))

def singleStep : Code := .block [
  .binary .mod 41 29 10, .binary .mod 42 30 10, .binary .div 29 29 10, .binary .div 30 30 10]

def singleTail : ℕ → Code
  | 0 => .copy 40 0
  | n+1 => .seq singleStep (.ifEq 41 42 (.copy 40 1) (singleTail n))

/-- Set register 40 to one iff the endpoint labels share a coordinate. -/
def singleFilter (n : ℕ) : Code := .ifEq 14 15 (.copy 40 1) (singleTail n)

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedPrepare
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Cube Cube.Physical.Owned

/-- Decode the row counter, compute its global packet address, and test its
other-coordinate symbol digits. -/
def packetCandidate (n : ℕ) : Code := .seq preparePacket (packetFilter n)

/-- Prepare both endpoint addresses and test whether the pair is a singleton. -/
def singleCandidate (n : ℕ) : Code := .seq prepareSingle (singleFilter n)

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Address of bit `x` in the actual secondary pin fields, flattened in processor order. -/
def livePinAddress (teams literal link x : ℕ) : ℕ :=
  (x/literal)*(2*literal+(teams-1)*link) + (literal+(teams-1)*link) + x%literal

/-- Register initialization shared by the two branches. Registers 3, 4 and 5 contain
the literal width, the processor stride and the extra-field offset. Registers 6, 7
and 8 hold the flat cursor, its full limit, and the real index width. -/
def pinSetup : Code := .block [
  readFrame 0 62 63 0, .constant 1 1, .constant 2 0,
  readFrame 3 62 63 3, readFrame 17 62 63 1, readFrame 18 62 63 4,
  .binary .sub 17 17 1, .binary .mul 17 17 18,
  .binary .add 5 3 17, .binary .add 4 5 3,
  .copy 6 2, readFrame 7 62 63 2, .binary .mul 7 7 3,
  readFrame 8 62 63 23, readFrame 9 62 63 21, readFrame 10 62 63 22, readFrame 11 62 63 24]

/-- Read the live bit from the second field of its processor. -/
def fetchLivePin : Code := .block [
  .binary .div 12 6 3, .binary .mul 12 12 4, .binary .add 12 12 5,
  .binary .mod 13 6 3, .binary .add 12 12 13, .load 14 12]

/-- Copy a real live bit to H, then choose the independently substituted bit for I. -/
def chooseRealPin : Code := .block [
  fetchLivePin, .binary .add 16 10 6, .store 16 14,
  .choose (.copy 15 1) (.copy 15 2)]

/-- The loop writes each substituted position once. Only team zero may choose a bit,
and it does so only before the index width. -/
def preparePinStep : Code := .block [
  .ifEq 0 2 (.ifLt 6 8 chooseRealPin (.copy 15 2)) (.copy 15 2),
  .binary .add 16 9 6, .store 16 15, .binary .add 6 6 1]

/-- The evaluation branch's preparation of the entire substituted pin array. -/
def preparePins : Code := .seq pinSetup (.whileLt 6 7 preparePinStep)

/-- Compare one physical input bit with the corresponding bit of the advised H*. -/
def identityPinStep : Code := .block [
  fetchLivePin, .binary .add 16 11 6, .load 15 16, requireEq 14 15, .binary .add 6 6 1]

/-- Unit-branch check after `unitLinks`. The other teams skip the index comparison.
The team holding the index checks H=H* directly against the true input, without guesses. -/
def checkIdentityPins : Code := .seq pinSetup
  (.ifEq 0 2 (.whileLt 6 8 identityPinStep) .nop)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISARowAccum
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RowAccum

open RoutingISA VPVNP.BurstRAM VPVNP.MotifBase Physical
open scoped BigOperators

/-- A fixed packet step. Registers 45–49 contain row base, dimension, selector base,
slot count and width. The cursor is 50, and 55 holds one. -/
def packetStep : RoutingISA.Code := .block [
  .binary .add 51 47 50, .load 52 51, .binary .mod 52 52 46,
  .binary .add 53 45 52, .load 54 53, .binary .add 54 54 49, .store 53 54,
  .binary .add 50 50 55]

/-- Initialize the two private loop registers and tally every selected slot. -/
def packetLoop : RoutingISA.Code := .seq (.block [.constant 50 0,.constant 55 1])
  (.whileLt 50 48 packetStep)

end Cube.RowAccum

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISARowAccumSingleton
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RowAccum

open RoutingISA VPVNP.BurstRAM Physical

/-- Registers 45–47 hold the row base, dimension and radix. Registers 51,52 are
successive quotients of the input labels. -/
def singleStep : RoutingISA.Code := .block [
  .binary .mod 53 51 47, .binary .mod 54 52 47,
  .ifEq 53 54 (.constant 54 0) (.copy 54 55),
  .binary .add 53 45 50, .load 56 53, .binary .add 56 56 54, .store 53 56,
  .binary .div 51 51 47, .binary .div 52 52 47, .binary .add 50 50 55]

/-- Tally all singleton cuts, taking the ordered packed labels from registers 24 and 25. -/
def singleLoop : RoutingISA.Code := .seq (.block [.constant 50 0,.constant 55 1,.copy 51 24,.copy 52 25])
  (.whileLt 50 46 singleStep)

end Cube.RowAccum

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionStraight
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A bounded single-bit fragment may branch and probe shared words, but has no loops
and no private burst. -/
def Code.unitCostPath : Code → Bool
  | .whileLt .. | .call .. => false
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b | .choose a b => a.unitCostPath && b.unitCostPath
  | _ => true

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FragmentBucketLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA

/-- Bases of the source quadruples, two-word cell headers, output triples and
one writable cursor per cell. All counts are in words or records as indicated. -/
structure Layout where
  /-- Base address of the four-word input records, each carrying a cell index and three payload words. -/
  quads : ℕ
  /-- Number of input records to distribute among the cells. -/
  rows : ℕ
  /-- Number of cell buckets in the directory. -/
  cells : ℕ
  /-- Base address of the two-word headers holding each cell’s start and record count. -/
  pairs : ℕ
  /-- Base address of the three-word payload records after stable grouping by cell. -/
  triples : ℕ
  /-- Base address of the writable cursor for each cell during the distribution pass. -/
  cursors : ℕ

/-- Half-open disjoint address ranges, allowing either physical order. -/
def apart (a width b size : ℕ) : Prop := a+width ≤ b ∨ b+size ≤ a

end FragmentBucket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelISAProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

def storeLabel : Code := .block [
  .binary .add 22 21 1, .store 22 17, .binary .add 1 1 20]

/-- Select the first minimum, commit its bin cache, and write the label to memory. -/
def step (candidate commit : Code) : Code :=
  .block [select candidate,.copy 2 17,commit,storeLabel]

/-- Iterate from the current cell ordinal in register 1 to the exclusive bound in 19. -/
def assign (candidate commit : Code) : Code := .whileLt 1 19 (step candidate commit)

variable {w z cells base : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
  {a b : Code} {trialCost commitCost : ℕ → ℕ} {f : ℕ → Fin (z+1) → ℕ}
  {Ready : Bank w → Prop} {Image Committed : ℕ → Memory w → Prop}

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeCableHostScatter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Cached descriptor of one cable at one owned endpoint and its bank layout. -/
structure BitFields where
  /-- Width of this cable. -/
  width : ℕ
  /-- Directed bin index. -/
  key : ℕ
  /-- First physical ordinal of this cable in its bin. -/
  start : ℕ
  /-- Zero for a singleton bin, nonzero for a packet bin. -/
  kind : ℕ
  /-- First packet number of this oriented bin. -/
  first : ℕ
  /-- Cube vertex at this endpoint. -/
  vertex : ℕ
  /-- Zero or one for the selected port at this vertex. -/
  side : ℕ
  /-- First destination bit of this cable's incident port. -/
  dest : ℕ
  /-- Base of the singleton banks. -/
  singletonBase : ℕ
  /-- Base of the packet banks. -/
  packetBase : ℕ
  /-- Number of blocks in each bin. -/
  blocks : ℕ
  /-- Number of bits in one block. -/
  bc : ℕ
  /-- Width of one packet bank. -/
  bankWidth : ℕ
  /-- Size of the selector prefix of one packet bank. -/
  selectorWidth : ℕ

/-- Decode the actual cached words of the native row-stage ABI. -/
def BitFields.read (r : Reg → ℕ) : BitFields :=
  ⟨r 15,r 16,r 17,r 18,r 19,r 20,r 21,r 22,r 12,r 24,r 25,r 26,r 27,r 28⟩

/-- The cached row fields and the three arithmetic constants have been loaded. -/
def BitFields.Ready (f : BitFields) (z : NatState) : Prop :=
  z.reg 0 = 0 ∧ z.reg 1 = 1 ∧ z.reg 2 = 2 ∧ read z.reg = f

/-- All row and configuration registers, including the outer cable cursor, survive. -/
def Kept (r t : Reg → ℕ) := ∀ i : Reg, i.val < 30 → i ≠ 23 → t i = r i

/-- Computing one singleton bit address uses the full directed-bin capacity. -/
def singletonSource : Code := .block [.binary .mul 31 25 26,.binary .mul 31 16 31,
  .binary .add 31 12 31,.binary .add 31 31 30]

/-- Compute the packet number, the endpoint's port and its lane within the block. -/
def packetSource : Code := .block [.binary .div 31 30 26,.binary .add 31 19 31,
  .binary .mul 31 31 27,.binary .add 31 24 31,.binary .add 31 31 28,
  .binary .mul 32 2 20,.binary .add 32 32 21,.binary .mul 32 32 26,
  .binary .add 31 31 32,.binary .mod 32 30 26,.binary .add 31 31 32]

/-- Read one source bit and write it to its cable-relative port position. -/
def copyBit : Code := .block [.binary .add 30 17 23,.ifEq 18 0 singletonSource packetSource,
  .load 32 31,.binary .add 33 22 23,.store 33 32]

/-- Advance only the within-cable cursor after the source read and destination store. -/
def scatterStep : Code := copyBit.seq (.binary .add 23 23 1)

/-- Scatter all real bits of this owned cable; zero-width cables only pay setup and the guard. -/
def scatterBits : Code := .seq (.copy 23 0) (.whileLt 23 15 scatterStep)

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeCableHostScatterRun
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

theorem ready_of_kept {f : BitFields} {z t : NatState} (ready : f.Ready z)
    (keep : Kept z.reg t.reg) : f.Ready t := by
  refine ⟨(keep 0 (by decide) (by decide)).trans ready.1,
    (keep 1 (by decide) (by decide)).trans ready.2.1,
    (keep 2 (by decide) (by decide)).trans ready.2.2.1,?_⟩
  rw [← ready.2.2.2]
  simp only [BitFields.read]
  congr 1 <;> exact keep _ (by decide) (by decide)

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderInstallWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderInstall

open VPVNP.BurstRAM

def widthSetup : Code := .block [
  .constant 46 0, .constant 47 0, .constant 48 1, .constant 49 2,
  .ifLt 47 45 (.binary .sub 45 45 48) .nop]

def widthStep : Code := .seq (.binary .div 45 45 49) (.binary .add 46 46 48)

/-- Read the field cardinality from register 45 and return its ceiling binary
logarithm in register 46. Registers 47 through 49 hold zero, one and two. -/
def width : Code := .seq widthSetup (.whileLt 47 45 widthStep)

end RoutingISA.HeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamNativeMinimum
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Initialize the incumbent at team zero. -/
def minimumStart : Code := .block [.copy 10 0, .load 11 6, .copy 9 1]

/-- Read one candidate, update the incumbent on a strict decrease and advance. -/
def minimumStep : Code := .block [
  .binary .add 12 6 9, .load 13 12,
  .ifLt 13 11 (.block [.copy 10 9, .copy 11 13]) .nop,
  .binary .add 9 9 1]

/-- Read the full team-load array, returning its first minimizer in 10
and the minimum itself in 11. -/
def teamMinimum : Code := minimumStart.seq (.whileLt 9 3 minimumStep)

end Cube.TeamNative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamNativeLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Public counts and the three array base addresses. There are `r+1` teams. -/
structure Layout where
  /-- Team count minus one. -/
  r : ℕ
  /-- Number of symbol groups in the selected coordinate. -/
  groups : ℕ
  /-- Input joint weight of each group. -/
  weights : ℕ
  /-- Writable total for each team. -/
  totals : ℕ
  /-- Writable selected team for each group. -/
  owners : ℕ

end Cube.TeamNative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACompactWriteModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactWrite

/-- Zero the cursor and accumulator and initialize the binary place and word address. -/
def setup : Code := .block [.constant 0 0, .constant 1 1, .copy 6 0, .copy 7 5,
  .copy 8 0, .copy 9 0, .copy 10 1]

/-- Write a completed word, advance the output address and reset the binary place. -/
def flush : Code := .block [.store 7 9, .binary .add 7 7 1, .copy 8 0, .copy 9 0, .copy 10 1]

/-- Append a bit to the current little-endian word. Only the last bit triggers a store. -/
def emit (bit : Reg) : Code := .block [.ifEq bit 0 .nop (.binary .add 9 9 10),
  .binary .add 8 8 1, .ifEq 8 2 flush (.binary .add 10 10 10)]

/-- Read and check a Boolean payload word, emit the marker and digit, and advance the input cursor. -/
def step : Code := .block [.binary .add 12 3 6, .load 11 12,
  .ifEq 11 0 .nop (requireEq 11 1), emit 1, emit 11, .binary .add 6 6 1]

/-- The packed descriptor writer, including the single store for the terminator and padding. -/
def writer : Code := .seq setup (.seq (.whileLt 6 4 step) (.store 7 9))

end RoutingISA.CompactWrite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderDecodeTotals
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderTotals

open VPVNP.BurstRAM Finset

/-- Setup for scanning the dense table in column order. -/
def init : Code := .block [.constant 36 1, .constant 37 0]

/-- Reset the row cursor and the column accumulator. -/
def beginColumn : Code := .block [.constant 38 0, .constant 39 0]

/-- Read a single claimed row word and add it to the running column sum. -/
def entry : Code := .block [.binary .mul 40 38 32, .binary .add 40 30 40,
  .binary .add 40 40 37, .load 41 40, .binary .add 39 39 41, .binary .add 38 38 36]

/-- Write a completed column and advance the coordinate cursor. -/
def endColumn : Code := .block [.binary .add 40 31 37, .store 40 39, .binary .add 37 37 36]

/-- One column visits exactly the row count stored in register 33. -/
def column : Code := .seq beginColumn (.seq (.whileLt 38 33 entry) endColumn)

/-- Native table pass, given claimed and total bases in 30 and 31, dimension in
32, and row count in 33. -/
def program : Code := .seq init (.whileLt 37 32 column)

end RoutingISA.HeaderTotals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelISAPass
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- After a bin query, consume its old and new contributions in registers 26 and 27
and the cache address in register 31. Register 9 is scratch and 37 is the cursor. -/
def passUpdate : Bool → Code
  | false => .block [.load 9 31, .binary .mul 9 9 27, .binary .add 16 16 9,
      .binary .add 37 37 20]
  | true => .block [.load 9 31, .binary .sub 9 9 26, .binary .add 9 9 27,
      .store 31 9, .binary .add 37 37 20]

/-- Reset the bin ordinal and traverse exactly the directory size in register 39. -/
def pass (commit : Bool) (bin : Code) : Code := .seq (.constant 37 0)
  (.whileLt 37 39 (.seq bin (passUpdate commit)))

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP BurstRAM

namespace ProcessorFields

variable {L : Layout} (r : ProcessorFields L)

/-- The actual concatenation of the processor segments in memory address order. -/
def header : List Bool := (List.ofFn r.row).flatten

/-- The consecutive additional pins obtained by omitting each literal and exterior block. -/
def pinBits : List Bool := (List.ofFn r.pins).flatten

/-- The genuine input segment agrees word for word with the initialized processor tapes. -/
def ContainsInput {w : ℕ} (m : Memory w) : Prop :=
  ∀ a < r.header.length, m a = TeamTapeInputEmit.headerWord w r.header a

end ProcessorFields

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionExteriorInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP BurstRAM

/-- Processor containing a flat bit position of an exterior link. -/
def Layout.exteriorProcessor (L : Layout) (pos : ℕ) (hpos : pos < L.processors * L.link) :
    Fin L.processors :=
  ⟨pos / L.link, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (by
    intro h
    simp [h] at hpos))).2 hpos⟩

namespace ProcessorFields

variable {L : Layout} (r : ProcessorFields L)

/-- The processor's exterior string for the designated partner. Its slot in the
input tape skips the calling team. -/
def exteriorBlock (i : Fin L.processors) (partner : ℕ) : List Bool :=
  (r.exterior i)[if partner < L.team then partner else partner - 1]?.getD []

end ProcessorFields

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionExteriorSlots
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.Layout

open VPVNP BurstRAM

variable {R r link d : ℕ} {Edge : Type}

/-- Position of a partner among the teams other than the caller. -/
def partnerRank (u v : Fin (R + 1)) (hd : u ≠ v) : Fin R :=
  ⟨if v.val < u.val then v.val else v.val - 1, by
    have hv := v.isLt
    have hu := u.isLt
    have hn : u.val ≠ v.val := fun h => hd (Fin.ext h)
    split <;> omega⟩

end Diagonal.Layout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdviceStripe
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Fixed table, independent of the graph, its profiles and its Boolean circuit. -/
def readStripe : Code := .seq beginStripe (.whileLt 13 12 copyStripeBit)

end GeometryAdvice

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteWideBoot
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteBoot

open GeometryAdvice RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Compute the real stripe width, processor stride, and loop bounds solely
from initial frame fields 1–4 and 26–28. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 17 2,
  readFrame 2 62 63 1,readFrame 3 62 63 2,readFrame 4 62 63 3,readFrame 5 62 63 4,
  readFrame 6 62 63 26,readFrame 12 62 63 27,readFrame 8 62 63 28,
  .binary .sub 11 2 1,.binary .mul 11 11 5,.binary .mul 16 4 17,.binary .add 11 16 11,
  .binary .sub 7 12 1,.binary .div 7 7 3,.binary .add 7 7 1,.copy 13 0]

end FiniteBoot

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryOutputModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP VPVNP.BurstRAM GeometryFrameEncoding DiagonalResidueRAM

variable {σ : Type*} {o b w u v : ℕ}

/-- Output references grouped by word, in the order consumed by the RAM packer. -/
def refChunks (t : Table σ o b) : List (List (Ref Bool σ t.size)) :=
  List.ofFn fun i => (List.ofFn (t.bit i)).reverse

/-- Read a geometry reference after executing the one shared gate program. -/
def readBit (t : Table σ o b) (x : σ → Bool) (r : Ref Bool σ t.size) : Bool :=
  r.read id x (t.program.run x)

/-- Actual low-to-high output digits, with a separate list for each word. -/
def chunks (t : Table σ o b) (x : σ → Bool) : List (List Bool) :=
  (refChunks t).map (List.map (readBit t x))

@[simp] theorem chunks_length (t : Table σ o b) (x : σ → Bool) : (chunks t x).length = o := by
  simp [chunks,refChunks]

/-- Address/bit pairs expected by the native indirect-gather loop, excluding the validity flag. -/
def outputPairs (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b) (x : Fin u ⊕ Fin v → Bool) :
    List (ℕ × Bool) :=
  (refChunks t).flatten.map fun r => (address base r, readBit t x r)

/-- Literal address table. Its contents depend only on the compiled circuit and its base. -/
def referenceWords (w base : ℕ) (t : Table (Fin u ⊕ Fin v) o b) : List (Word w) :=
  word w (address base t.valid) :: (refChunks t).flatten.map (word w ∘ address base)

theorem ref_count (t : Table σ o b) : (refChunks t).flatten.length = o*b := by
  rw [List.length_flatten]
  simp [refChunks, List.map_ofFn, Function.comp_def,List.ofFn_const]

@[simp] theorem referenceWords_length (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b) :
    (referenceWords w base t).length = o*b+1 := by simp only [referenceWords,List.length_cons,List.length_map,ref_count]

@[simp] theorem outputPairs_length (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u ⊕ Fin v → Bool) : (outputPairs base t x).length = o*b := by
  simp only [outputPairs,List.length_map,ref_count]

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyRAMFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

/-- The fixed directory positions supplying the tally kernels. -/
structure Frame extends TotalsFrame where
  /-- Base of this team's local count array. -/
  localBase : ℕ
  /-- Start of the sparse coordinate/increment record stream. -/
  records : ℕ
  /-- Number of sparse records. -/
  count : ℕ
  /-- First input bit of the subtotal part of the common prefix. -/
  rawBits : ℕ
  /-- Number of this team in the common team order. -/
  team : ℕ
  /-- Number of binary places in each broadcast subtotal. -/
  width : ℕ

/-- Public argument zero identifies the directory. Its ten physical words encode
the addresses and dimensions used by all four fixed fragments. -/
def Frame.resident (f : Frame) {w : ℕ} (pub : Arg → Word w) (m : Memory w) : Prop :=
  let a := (pub 0).val
  (m (a+32)).val = f.localBase ∧ (m (a+33)).val = f.dim ∧ (m (a+34)).val = f.records ∧
  (m (a+35)).val = f.count ∧ (m (a+36)).val = f.rawBits ∧ (m (a+37)).val = f.claims ∧
  (m (a+38)).val = f.teams ∧ (m (a+39)).val = f.team ∧ (m (a+40)).val = f.width ∧
  (m (a+41)).val = f.totals

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (m : Memory w)
  (s : Bank w) (f : Frame)

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyUnpack
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyUnpack

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

/-- Select the source word and digit corresponding to the current output offset. -/
def selectBit : Code := .block [.binary .div 54 52 49, .binary .mod 55 52 49,
  .binary .add 54 48 54, .load 56 54, .binary .add 57 50 52]

/-- Read the selected bit using one shift and one mask, then write it. -/
def storeBit : Code := .block [.binary .shiftRight 56 56 55, .binary .bitAnd 56 56 63,
  .store 57 56, .binary .add 52 52 63]

/-- One iteration has a fixed instruction count. -/
def body : Code := .seq selectBit storeBit

/-- Flatten the coordinate-major, little-endian bit array. Registers 48,49,50,51,52
hold the source base, bit width, destination base, total bit count, and current offset. -/
def unpack : Code := .whileLt 52 51 body

variable {w : ℕ}

/-- The chosen word, its bit width, and both physical memory intervals. -/
structure Frame where
  /-- Word address of the first input tally. -/
  src : ℕ
  /-- Bit width to be supplied per coordinate. -/
  width : ℕ
  /-- Word address of the first Boolean output bit. -/
  dst : ℕ
  /-- Number of coordinates times the bit width. -/
  total : ℕ

end DiagonalTallyUnpack

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALengthCode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeLengths

open VPVNP.BurstRAM

/-- Read a secondary header field. The two scratch registers carry real addresses. -/
def field (dst : Reg) (offset : Word 8) : Code := .block [
  readFrame 62 62 63 63, .constant 63 offset, .binary .add 62 62 63, .load dst 62]

/-- Compare the two addressed entries and advance one position. -/
def rowBody : Code := .block [
  .binary .add 62 58 56, .load 62 62, .binary .add 63 59 56, .load 63 63,
  requireEq 62 63, .binary .add 56 56 60]

/-- Read the base of the totals, the number of coordinates and the raw coordinate claim. -/
def minSetup : Code := .block [field 58 3, field 57 4, field 59 5,
  .constant 56 0, .constant 60 1, .constant 61 0]

/-- Load the candidate's width once after the range check. -/
def pivot : Code := .block [.binary .add 62 58 59, .load 61 62]

/-- The comparison at one coordinate, using a strict test only before the claimed index. -/
def minGuard : Code := .ifLt 56 59 (requireLt 61 62) (.ifLt 62 61 .reject .nop)

/-- Test strict minimality against all earlier indices and weak minimality against
the declared coordinate and later indices. -/
def minBody : Code := .block [
  .binary .add 62 58 56, .load 62 62,
  minGuard, .binary .add 56 56 60]

/-- Native coordinate verifier. An out-of-range claim rejects before the pivot load. -/
def minimum : Code := .seq minSetup
  (.ifLt 59 57 (.seq pivot (.whileLt 56 57 minBody)) .reject)

end RoutingISA.CubeLengths

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALengthImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeLengths

open VPVNP.BurstRAM VPVNP.MotifBase Cube Cube.Physical

variable {n d : ℕ}

/-- Row-major ordinal, with the coordinate varying fastest. -/
def entryOrder (d a : ℕ) : (Fin d × Fin d) × Fin a ≃ Fin (d*d*a) :=
  (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

variable {blocks K h : ℕ}

end RoutingISA.CubeLengths

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamNativeFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Read the group count and its three arrays from fields 74–77.
Field 1 is the common physical team count. -/
def loadTeamLayout : Code := .block [
  .constant 0 0, .constant 1 1, readFrame 3 62 63 1, readFrame 4 62 63 74,
  readFrame 5 62 63 75, readFrame 6 62 63 76, readFrame 7 62 63 77]

/-- Initialize all team totals before the public traversal of the group table. -/
def clearTotals : Code := .seq (.copy 9 0) (.whileLt 9 3 (.block [
  .binary .add 12 6 9, .store 12 0, .binary .add 9 9 1]))

end Cube.TeamNative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamBudgetFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamBudget

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Start the two budget tests from the actual allocated frame.
Register 5 holds the remaining aggregate allowance. -/
def setup : Code := .block [.constant 0 0,.constant 1 1,
  readFrame 2 62 63 1, readFrame 3 62 63 76, readFrame 7 62 63 31,
  .constant 8 100,.binary .mul 9 8 8,.binary .mul 9 9 8,.binary .mul 9 9 7,
  .constant 10 128,.binary .add 10 10 10,.binary .div 4 9 10,
  .binary .add 10 10 10,.binary .add 10 10 10,.binary .mul 9 9 2,.binary .div 5 9 10]

end Cube.TeamBudget

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM CubeLengths

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- Clear the addressed coordinate and advance the local cursor. -/
def clearBody : Code := .block [.binary .add 62 58 56, .store 62 0, .binary .add 56 56 1]

/-- Clear one incident row of the true subtotal array before tallying it. -/
def clear : Code := .whileLt 56 57 clearBody

/-- Compare this row's local subtotal to the saved declaration at all coordinates. -/
def compare : Code := .whileLt 56 57 rowBody

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FragmentBucketLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Start the actual loop index at zero; the pass body advances it by one. -/
def forEach (idx limit : Reg) (step : Code) : Code :=
  (Code.constant idx 0).seq (.whileLt idx limit step)

end FragmentBucket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISARelayProof
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- One iteration of the actual compiled relay comparison. -/
def relayBody : Code := .block [
  .copy 32 21, .copy 33 22, .copy 34 23, .copy 35 16, legAddress, .load 17 48,
  .copy 32 23, .copy 33 22, .copy 34 21, .copy 35 16, legAddress, .load 14 48,
  requireEq 17 14, requireLt 17 2, .binary .add 16 16 1]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeSequence
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Two halted prefixes of one event history agree, including the registers and memory
at the halt. The individual instructions may call private machines. -/
theorem NativePrefix.eq_of_shared_events {S : Type*} {P : S → TeamRAM.Instr w S}
    {s m es t mt fs z mz} (a : NativePrefix P s m es t mt) (ha : P t = .accept)
    (b : NativePrefix P s m fs z mz) (hb : P z = .accept)
    {tail tail' : List (TeamRAM.Event w)} (shared : es ++ tail = fs ++ tail') :
    es = fs ∧ t = z ∧ mt = mz := by
  induction a generalizing fs z mz tail tail' with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons h _ _ => simp [ha,TeamRAM.Instr.action] at h
  | @cons s m act bits next sign rs t mt actA stepA _ ih =>
    cases b with
    | nil => simp [hb,TeamRAM.Instr.action] at actA
    | @cons _ _ act' bits' next' sign' rs' _ _ actB stepB restB =>
      obtain rfl := Option.some.inj (actA.symm.trans actB)
      have headTail := List.cons.inj shared
      obtain rfl := congrArg TeamRAM.Event.choices headTail.1
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (stepA.symm.trans stepB))
      obtain ⟨rfl,rfl,rfl⟩ := ih ha restB hb headTail.2
      exact ⟨rfl,rfl,rfl⟩

/-- Two normal returns of the same structured fragment cannot give distinct prefixes
of a common event history. -/
theorem Runs.eq_of_shared_events {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt fs z mz} (a : Runs pub macros c s m es t mt)
    (b : Runs pub macros c s m fs z mz) {tail tail' : List (TeamRAM.Event w)}
    (shared : es ++ tail = fs ++ tail') : es = fs ∧ t = z ∧ mt = mz := by
  obtain ⟨he, hs, hm⟩ := (DiagonalResidueRAM.at_last a).eq_of_shared_events
    (c.fetch_finish pub macros t) (DiagonalResidueRAM.at_last b) (c.fetch_finish pub macros z) shared
  exact ⟨he,congrArg TeamOpcode.State.reg hs,hm⟩

namespace Evaluator

/-- Normal returning executions with their chronological events, final register bank
and final shared memory. -/
def Returns (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :=
  {z : List (TeamRAM.Event w) × Bank w × Memory w // Runs pub macros c s m z.1 z.2.1 z.2.2}

variable (a b : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)

end Evaluator
end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistogramWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchLookup ParseBatchSort

variable {α β : Type*} {k b w : ℕ}

/-- The high and low bit fields commute with evaluating or renaming every bit. -/
theorem prepend_map (f : α → β) (a : Fin k → α) (v : Fin w → α) :
    f ∘ prepend a v = prepend (f ∘ a) (f ∘ v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simpa [prepend, Function.comp_def] using congrFun (ih (fun i => a i.succ)) j

/-- Evaluating a physical record evaluates each field separately. -/
theorem record_map (f : α → β) (a : Fin k → α) (q : α) (o : Fin b → α) (v : Fin w → α) :
    f ∘ record a q o v = record (f ∘ a) (f q) (f ∘ o) (f ∘ v) := by
  simp only [record, bits, prepend_map, Fin.comp_cons]

/-- Every pin belongs to one of the original fields, including the tag. -/
theorem record_const (x : α) :
    record (fun _ : Fin k => x) x (fun _ : Fin b => x) (fun _ : Fin w => x) = fun _ => x :=
  (record_map (fun _ : Unit => x) (fun _ => ()) () (fun _ => ()) (fun _ => ())).symm

/-- The high field of a return record is its original ordinal. -/
theorem ordinal_of_return (o : Fin b → Bool) (v : Fin w → Bool) :
    value (prepend o v) / 2^w = value o := by
  rw [value_prepend, Nat.mul_comm (value o), Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (value_lt _), Nat.add_zero]

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAPaddingProof
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Native completeness and soundness of a read-only physical link check. -/
structure NativeLinkCheck (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (c : Code) (s : Bank w) (m : Memory w) (budget : ℕ) (condition : Prop) : Prop where
  /-- A valid physical image returns with unchanged memory within the tick bound. -/
  complete : condition → ∃ es t, Runs pub macros c s m es t m ∧ traceCost es ≤ budget
  /-- Every returning trace validates the image and preserves memory. -/
  sound : ∀ {es t mt}, Runs pub macros c s m es t mt → mt = m ∧ condition

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Finset

/-- The scalar offset loop used inside one accepted singleton pair. -/
def bitLoop (body : Code) : Code :=
  .seq (.copy 20 0) (.whileLt 20 21 (.seq body (.binary .add 20 20 1)))

/-- Fixed-control scan of the candidate interval in registers 18 and 19.
The address calculation returns its `0`/`1` flag in register 40. -/
def rowLoop (candidate body : Code) : Code :=
  .whileLt 18 19 (.seq candidate (.seq (.ifEq 40 1 body .nop) (.binary .add 18 18 1)))

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderInstallModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

/-- The scalar values supplied by the primary routing frame. -/
structure Inputs where
  /-- Address of the first secondary word. -/
  header : ℕ
  /-- Alphabet size. -/
  d : ℕ
  /-- Number of directions. -/
  a : ℕ
  /-- Number of packet blocks. -/
  blocks : ℕ
  /-- Length of the geometry profile preceding the declaration. -/
  profile : ℕ
  /-- Largest legal declaration. -/
  cap : ℕ

/-- Number of words in one dense array, including the zero lower triangle. -/
def Inputs.entries (l : Inputs) : ℕ := l.d*l.d*l.a

/-- First packet-bank address after both dense arrays and the directional totals. -/
def Inputs.packetBase (l : Inputs) : ℕ := l.header+13+2*l.entries+l.a

/-- Number of selector bits per complete packet row. -/
def Inputs.volume (l : Inputs) (n bits : ℕ) : ℕ := 2*l.blocks*(l.d.choose 2)^n*bits

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderInstallSetup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM

/-- Load every primary input before modifying shared memory. Registers 21–33 hold the
thirteen output fields, in address order. The widths and volume are filled later. -/
def setup : Code := .block [readFrame 20 62 63 63, readFrame 34 62 63 59,
  readFrame 25 62 63 60, readFrame 28 62 63 109, readFrame 30 62 63 110,
  readFrame 33 62 63 111, .constant 1 1, .constant 26 0, .constant 37 2,
  .binary .mul 35 34 34, .binary .mul 23 35 25, .constant 21 13,
  .binary .add 21 20 21, .binary .add 22 21 23, .binary .add 24 22 23,
  .binary .add 29 24 25, .binary .sub 36 35 34, .binary .div 36 36 37,
  .binary .mul 40 37 28, .constant 27 0, .copy 45 25]

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderInstallVolume
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A fixed number of accumulator instructions. The second source is unchanged. -/
def repeatOp (op : BinaryOp) (x y : Reg) : ℕ → Code
  | 0 => .nop
  | k+1 => .seq (repeatOp op x y k) (.binary op x x y)

/-- Power by the alphabet-pair radix followed by fixed selector-width scaling. -/
def volumeCode (n bits : ℕ) : Code := .seq (repeatOp .mul 40 36 n) (repeatOp .add 27 40 bits)

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderInstallWriter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM Packing.Directory.ISA

/-- Registers in the order used by the decoder of the secondary header. -/
def columns : List Reg := [21,22,23,24,25,26,27,28,29,30,31,32,33]

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACellBanks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellBanks

open VPVNP.BurstRAM

/-- Load all static and dynamically produced words before any directory writes. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,
  readFrame 3 62 63 11,readFrame 4 62 63 74,readFrame 5 62 63 48,
  readFrame 6 62 63 77,readFrame 7 62 63 72,readFrame 17 62 63 92,
  .constant 18 9,.binary .add 17 17 18,.load 8 17,
  .binary .add 17 17 1,.load 9 17,
  readFrame 17 62 63 63,.constant 18 5,.binary .add 17 17 18,.load 18 17,
  readFrame 17 62 63 62,.binary .add 17 17 18,.load 10 17,
  requireLt 0 4,requireLt 0 10,.copy 11 0]

/-- Compute one group digit, fetch its true owner, and emit the two destination
words before advancing the cell cursor. -/
def step : Code := .block [
  .binary .add 13 5 11,.load 12 13,.binary .div 12 12 10,.binary .mod 12 12 4,
  .binary .add 13 6 12,.load 14 13,.binary .mul 15 11 2,.binary .add 15 7 15,
  .store 15 14,.binary .add 15 15 1,.binary .mul 16 11 9,.binary .add 16 8 16,
  .store 15 16,.binary .add 11 11 1]

/-- Complete native construction of the two-word cell receiving directory. -/
def install : Code := .seq setup (.whileLt 11 3 step)

end RoutingISA.CellBanks

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinSlots
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA.Pins

variable {R r t d link inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

/-- Actual bit occupying position `x` of the flattened secondary fields. Only
the first `d` positions of team zero carry a live index bit. -/
def liveBit (u : Fin (R+1)) (pin : Fin d → Bool) (x : ℕ) : Bool :=
  if u = 0 then if h : x < d then pin ⟨x,h⟩ else false else false

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierKeys
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP ParseRecords ParseBatchCounts ParseBatchSort ParseBatch

/-- Position `j` in little-endian order reads position `rev j` of a big-endian word. -/
theorem value_testBit {b : ℕ} (v : Fin b → Bool) (j : Fin b) :
    (value v).testBit j.val = v j.rev := by
  induction b with
  | zero => exact j.elim0
  | succ b ih =>
    have hv := value_lt (fun i : Fin b => v i.succ)
    simp only [value, Nat.mul_comm (v 0).toNat, Nat.testBit_two_pow_mul_add _ hv]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · cases hx : v 0 <;> simp [hx]
    · simp only [Fin.val_castSucc, Fin.is_lt, ite_true, Fin.rev_castSucc]
      exact ih _ i

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedWordCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Word

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

theorem zero_value (w : ℕ) : value (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa only [value, Bool.toNat_false, zero_mul, zero_add] using ih

theorem eval_formula (w : ℕ) (op : Op) (x : Fin w ⊕ Fin w → Bool)
    (fits : op.apply (value (x ∘ Sum.inl)) (value (x ∘ Sum.inr)) < 2^w) :
    value (fun j => (formula w op j).eval x) =
      op.apply (value (x ∘ Sum.inl)) (value (x ∘ Sum.inr)) := by
  let a : Fin w → Expr (Fin w ⊕ Fin w) := fun i => .input (.inl i)
  let b : Fin w → Expr (Fin w ⊕ Fin w) := fun i => .input (.inr i)
  cases op with
  | add => exact addWord_value x a b fits
  | sub =>
    by_cases h : value (x ∘ Sum.inr) ≤ value (x ∘ Sum.inl)
    · simp only [Op.apply, formula, mux_eval, leExpr_eval, h, decide_true, ite_true]
      exact subWord_value x a b h
    · simp only [formula, mux_eval, leExpr_eval, h, decide_false, Bool.false_eq_true, ite_false,
        StatementCircuit.Expr.eval, zero_value, Op.apply, Nat.sub_eq_zero_of_le (le_of_not_ge h)]
  | minimum =>
    by_cases h : value (x ∘ Sum.inl) ≤ value (x ∘ Sum.inr)
    · simp only [formula, mux_eval, leExpr_eval, h, decide_true, ite_true, StatementCircuit.Expr.eval,
        Op.apply, min_eq_left h]; rfl
    · simp only [formula, mux_eval, leExpr_eval, h, decide_false, Bool.false_eq_true, ite_false,
        StatementCircuit.Expr.eval, Op.apply, min_eq_right (le_of_not_ge h)]; rfl
  | maximum =>
    by_cases h : value (x ∘ Sum.inl) ≤ value (x ∘ Sum.inr)
    · simp only [formula, mux_eval, leExpr_eval, h, decide_true, ite_true, StatementCircuit.Expr.eval,
        Op.apply, max_eq_right h]; rfl
    · simp only [formula, mux_eval, leExpr_eval, h, decide_false, Bool.false_eq_true, ite_false,
        StatementCircuit.Expr.eval, Op.apply, max_eq_left (le_of_not_ge h)]; rfl

theorem formula_size (w : ℕ) (op : Op) (j : Fin w) :
    (formula w op j).size ≤ 100 * (w + 1) := by
  let a : Fin w → Expr (Fin w ⊕ Fin w) := fun i => .input (.inl i)
  let b : Fin w → Expr (Fin w ⊕ Fin w) := fun i => .input (.inr i)
  have ha (i : Fin w) : (a i).size ≤ 1 := le_rfl
  have hb (i : Fin w) : (b i).size ≤ 1 := le_rfl
  have hsum := sumWord_size_le false a b 1 ha hb j
  have hsub := subWord_size_le a b 1 ha hb j
  cases op <;> simp only [formula, addWord, mux, StatementCircuit.Expr.size, leExpr_size] <;>
    dsimp [a,b] at hsum hsub <;> omega

namespace WidthExpr

variable {I : Type*}

variable [Fintype I]

/-- The evaluator implements natural-number arithmetic on every well-sized record. -/
theorem frame_value (w : ℕ) (e : WidthExpr I) (x : I × Fin w → Bool)
    (h : e.Fits w (fun i => value (fun j => x (i,j)))) :
    value (fun j => (e.frame w).eval x j) = e.eval (fun i => value (fun j => x (i,j))) := by
  induction e with
  | field i => simp [frame, eval]
  | const n =>
    change n < 2^w at h
    simp only [frame, Frame.step_eval, StatementCircuit.Expr.eval, eval]
    exact (ParseBatchCounts.value_encode (w := w) ⟨n % 2^w, Nat.mod_lt _ (Nat.two_pow_pos _)⟩).trans (Nat.mod_eq_of_lt h)
  | binary op a b ia ib =>
    obtain ⟨ha,hb,hop⟩ := h
    let z := (Crossing.parallelFrame (frame w a) (frame w b)).eval x
    have hleft : value (z ∘ Sum.inl) = a.eval (fun i => value (fun j => x (i,j))) := by
      simpa [z,Function.comp_def] using ia ha
    have hright : value (z ∘ Sum.inr) = b.eval (fun i => value (fun j => x (i,j))) := by
      simpa [z,Function.comp_def] using ib hb
    have hbound : op.apply (value (z ∘ Sum.inl)) (value (z ∘ Sum.inr)) < 2^w := by
      rwa [hleft,hright]
    simpa only [frame, Frame.step_eval, eval, ← hleft, ← hright] using eval_formula w op z hbound

/-- The size depends on the number of static arithmetic operations and word bits, regardless
of the widths that the public records represent. -/
theorem frame_size (w : ℕ) (e : WidthExpr I) :
    (e.frame w).size ≤ e.nodes * (100 * (w+1)^2) := by
  induction e with
  | field i => simp [frame]
  | const n =>
    have h := Frame.step_size_le (Frame.initial (id : I × Fin w → _))
      (fun j => StatementCircuit.Expr.const ((ParseBatchCounts.numberWords w).symm ⟨n%2^w, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ j))
      1 (fun _ => le_rfl)
    simp only [Frame.initial_size, Fintype.card_fin, zero_add, mul_one] at h
    exact h.trans (by simp [nodes]; nlinarith)
  | binary op a b ia ib =>
    have h := Frame.step_size_le (Crossing.parallelFrame (frame w a) (frame w b)) (formula w op)
      (100*(w+1)) (formula_size w op)
    simp only [Crossing.parallelFrame_size, Fintype.card_fin] at h
    change ((Crossing.parallelFrame (a.frame w) (b.frame w)).step (formula w op)).size ≤ _
    apply h.trans
    simp only [nodes, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add ia ib) (by nlinarith)

end WidthExpr
end Packing.Word

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedProfileCounts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Crossing.Profile Word VPVNP.VerifierNetwork ParseBatchSort

theorem total_value {A : ℕ} (p : Option (Fin A) → ℕ) (xs : List (Fin A)) :
    (totalExpr xs).eval p = (xs.map (p ∘ some)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [totalExpr, WidthExpr.eval, Op.apply, ih]

theorem total_fits {A W : ℕ} (p : Option (Fin A) → ℕ) (xs : List (Fin A))
    (h : (xs.map (p ∘ some)).sum < 2^W) : (totalExpr xs).Fits W p := by
  induction xs with
  | nil => simp [totalExpr,WidthExpr.Fits]
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply] at h
    exact ⟨by change p (some a) < 2^W; omega, ih (by omega), by simpa [total_value, WidthExpr.eval, Op.apply] using h⟩

theorem total_nodes {A : ℕ} (xs : List (Fin A)) :
    (totalExpr xs).nodes = 2*xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [totalExpr,WidthExpr.nodes,ih]; omega

theorem extend_value {w : ℕ} (x : Fin w → Bool) (h : ℕ) :
    value (extend false x h) = value x := by
  induction h with
  | zero => rfl
  | succ h ih => simpa [extend, value] using ih

theorem extend_map {α β : Type*} {w : ℕ} (f : α → β) (b : α) (x : Fin w → α) (h : ℕ) :
    f ∘ extend b x h = extend (f b) (f ∘ x) h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    funext i
    refine Fin.cases rfl (fun j => congrFun ih j) i

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryRetainedFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open VPVNP.VerifierNetwork

variable {σ Pre Geo Word : Type*} [Fintype σ] [Fintype Pre] [Fintype Geo] [Fintype Word]
    (source : Frame σ Pre) (geometry : Frame Pre (Geo ⊕ Unit))
    (emit : Frame (Pre ⊕ (Geo ⊕ Unit)) Word)

/-- One shared state update. The geometric validity bit remains at the outer
flag position, and the immutable output words occupy the second state bank. -/
noncomputable def joint : Frame σ ((Geo ⊕ Word) ⊕ Unit) :=
  (emit.withInput.select (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inr ∘ Sum.inl) Sum.inr)
    (Sum.inl ∘ Sum.inr ∘ Sum.inr))).subst (geometry.withInput.subst source)

variable {Old New : Type*} [Fintype Old] [Fintype New]

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryOutputLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

/-- Shared output-frame operands, with the source pointer addressing the validity reference. -/
structure Layout where
  /-- Address of the validity reference followed by all word-bit references. -/
  refs : ℕ
  /-- Address of the temporary bit stream. -/
  temp : ℕ
  /-- First address of the result word array. -/
  dest : ℕ
  /-- Number of result words. -/
  count : ℕ
  /-- Number of significant bits in each result word. -/
  width : ℕ

/-- The five addresses and sizes are read from the public geometry frame. -/
def Layout.loaded {w : ℕ} (l : Layout) (pub : Arg → Word w) (m : Memory w) : Prop :=
  let b := (pub 0).val
  m (b+104) = word w l.refs ∧ m (b+105) = word w l.temp ∧
    m (b+106) = word w l.dest ∧ m (b+107) = word w l.count ∧ m (b+108) = word w l.width

/-- Read the fields and dereference the validity wire, then advance past it. -/
def loadFields : Code := .block [
  readField 42 104, readField 32 105, readField 35 106, readField 33 107, readField 34 108,
  .constant 38 1, .constant 39 0, .copy 40 32, .copy 41 39,
  .binary .mul 37 33 34, .load 43 42, .load 36 43, .binary .add 42 42 38]

/-- Find the shared frame and load the output-stage operands. -/
def loadOutput : Code := .seq (.publicWord 47 0) loadFields

variable {w : ℕ}

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryOutput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open DiagonalTallyBits (WordsAt BitsAt outputMemory)

variable {w : ℕ}

/-- After gathering, move the persistent header words into the packing ABI. -/
def packOperands : Code := .block [
  .copy 50 32, .copy 51 33, .copy 52 34, .copy 53 35, .copy 63 38]

/-- Scan the advised outputs into the temporary array, then pack the result. -/
def scatter : Code :=
  .seq (.whileLt 41 37 gatherBody) (.seq packOperands DiagonalTallyBits.pack)

/-- The geometry instruction path rejects when its dereferenced validity bit is zero. -/
def code : Code := .seq loadOutput (.ifEq 36 38 scatter .reject)

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeSharedRowsLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The fixed instruction block for reading the two owners and the declared width,
and forming the addresses of their two views. The inner symbol is in register 14. -/
def loadFields : Code := .block [
  .binary .mul 16 2 15,.binary .add 16 11 16,
  .binary .add 17 6 14,.load 17 17,.binary .add 18 6 13,.load 18 18,
  .binary .mul 22 14 3,.binary .add 22 22 13,.binary .mul 23 13 3,.binary .add 23 23 14,
  .binary .mul 24 22 4,.binary .add 24 7 24,.binary .add 24 24 5,.load 19 24,.binary .add 19 8 19,
  .binary .mul 20 10 22,.binary .add 20 9 20,.binary .mul 21 10 23,.binary .add 21 9 21]

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeSharedRowsStore
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Write the complete kind-zero shared interval in the transmission ABI.
The inner symbol and output cursor are then advanced. -/
def storeFields : Code := .block [
  .store 16 0, .binary .add 16 16 1, .store 16 17,
  .binary .add 16 16 1, .store 16 18, .binary .add 16 16 1, .store 16 19,
  .binary .add 16 16 1, .store 16 0, .binary .add 16 16 1, .store 16 20,
  .binary .add 16 16 1, .store 16 21,
  .binary .add 14 14 1, .binary .add 15 15 1]

/-- The full row-emission instruction sequence. -/
def emitPair : Code := .seq loadFields storeFields

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeSharedRowsPass
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Emit one triangular row of the public symbol-pair matrix. -/
def outerStep : Code := .seq (.copy 14 0) (.seq (.whileLt 14 13 emitPair) (.binary .add 13 13 1))

/-- The group-pair array is built without a scan of the packet population. -/
def pass : Code := .seq (.block [.copy 13 0,.copy 15 12]) (.whileLt 13 3 outerStep)

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupWeightLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM

/-- Public word addresses and dimensions for constructing the group-weight vector. -/
structure Layout where
  /-- Native frame base and declaration-header base. -/
  frame : ℕ
  /-- Base of the secondary declaration header. -/
  header : ℕ
  /-- Alphabet of symbols, number of cube axes and selected axis. -/
  groups : ℕ
  /-- Number of cube coordinates. -/
  axes : ℕ
  /-- Selected grouping coordinate. -/
  axis : ℕ
  /-- Crossing matrix base, fixed off-diagonal selector length and output weight array. -/
  rows : ℕ
  /-- Fixed number of selector bits in each strict symbol row. -/
  selectors : ℕ
  /-- Base of the output group-weight array. -/
  weights : ℕ
  /-- Count of packed cells, their labels and their incoming data totals. -/
  cells : ℕ
  /-- Base of the packed-cell product-label array. -/
  labels : ℕ
  /-- Base of the incoming bit widths per cell. -/
  demands : ℕ
  /-- Public table of alphabet powers and number of product labels. -/
  powers : ℕ
  /-- Number of product labels. -/
  alphabet : ℕ
  /-- Number of wires per packet block and number of blocks per ordered label pair. -/
  blockWidth : ℕ
  /-- Number of packet blocks per ordered pair of product labels. -/
  blocks : ℕ

/-- Initialization, incident declaration reads and incoming data reads. -/
inductive Phase | init | shared | data
  deriving DecidableEq

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteConsistencyExits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamLocalClock

variable {w p r k a teams : ℕ}

/-- The charged schedule supplies a certificate for each independent physical exit. -/
theorem ChargedRows.endpoints {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {f : Frame w r}
    {rows : List (List (TeamRAM.Event w))} {fs : List (Frame w r)} (hs : ChargedRows P pub lib H limit cap f rows fs) :
    EndpointRows P pub lib H limit cap f rows fs := by
  induction rows generalizing f fs with
  | nil => exact hs
  | cons es rest ih =>
    cases fs with
    | nil => exact False.elim hs
    | cons out tail =>
      refine ⟨?_, ih hs.2⟩
      cases f with
      | accepted => exact hs.1
      | live word regs elapsed =>
        obtain ⟨ht,pc,z,fin,hw,run,exit,hframe⟩ := hs.1
        refine ⟨ht,pc,z,fin,hw,run,?_⟩
        cases hh : rest.flatten with
        | nil => exact Or.inl (by simpa [chunkExit, chunkMode, hh, Finish.frame] using And.intro exit hframe)
        | cons => exact Or.inr (by simpa [chunkExit, chunkMode, hh, Finish.frame] using And.intro exit hframe)

/-- Independent physical endpoints plus the final accepted-halt requirement recover the
charged schedule. In particular a live handoff cannot precede a completely empty suffix
of accepted processors: that would require the exact same PC to be both accepting and
denied by the clock guard. -/
theorem EndpointRows.charged {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {f : Frame w r}
    {rows : List (List (TeamRAM.Event w))} {fs : List (Frame w r)}
    (physical : EndpointRows P pub lib H limit cap f rows fs) (fits : p ≤ 2^w)
    (last : ∀ out, fs.getLast? = some out → out.halted = true) :
    ChargedRows P pub lib H limit cap f rows fs := by
  induction rows generalizing f fs with
  | nil => exact physical
  | cons es rest ih =>
    cases fs with
    | nil => exact False.elim physical
    | cons out tail =>
      have lastTail (x) (hx : tail.getLast? = some x) : x.halted = true := by
        apply last x
        cases tail with
        | nil => simp at hx
        | cons y ys => simpa only [List.getLast?_cons_cons] using hx
      have checked := ih physical.2 lastTail
      refine ⟨?_,checked⟩
      cases f with
      | accepted => exact physical.1
      | live word regs elapsed =>
        obtain ⟨ht,pc,z,fin,hw,run,hend⟩ := physical.1
        refine ⟨ht,pc,z,fin,hw,run,?_⟩
        rcases hend with ⟨exit,rfl⟩ | ⟨exit,rfl⟩
        · simp [chunkExit, chunkMode, checked.empty_halted, Finish.frame, exit]
        · have future : rest.flatten ≠ [] := by
            by_cases hr : rest = []
            · subst rest
              have ht0 : tail = [] := checked
              subst tail
              have := last (.live (packed w z.pc.val) z.reg fin.elapsed) rfl
              contradiction
            · intro flat
              have h := checked.local_live fits hr
              rw [flat] at h
              have halt := (accept_iff P pub lib z).mp h
              simp [TeamLocalClock.Loop.result, halt] at exit
          cases hh : rest.flatten with
          | nil => contradiction
          | cons => simp [chunkExit, chunkMode, Finish.frame, exit]

/-- A physically checked complete array starting at the prescribed registers recovers
the native locally accepting sequence without any assumed validity of a future path. -/
theorem EndpointRows.local_initial {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {s : TeamOpcode.State w p r}
    {rows : List (List (TeamRAM.Event w))} {fs : List (Frame w r)}
    (physical : EndpointRows P pub lib H limit cap (initial (packed w s.pc.val) s.reg) rows fs)
    (fits : p ≤ 2^w) (ne : rows ≠ []) (last : ∀ f, fs.getLast? = some f → f.halted = true) :
    TeamRAM.Local (P.fetch pub lib) s rows.flatten :=
  (physical.charged fits last).local_initial fits ne

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderOffsets
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.DeclarationBits

open RoutingISA.CubeLengths

/-- Whether dense row-major field `k` belongs to the unordered-pair triangle. -/
def upper (d a k : ℕ) : Prop := k/a/d ≤ k/a%d

instance (d a k : ℕ) : Decidable (upper d a k) := inferInstanceAs (Decidable (_ ≤ _ : Prop))

/-- The number of actual declaration fields preceding the dense table cursor. -/
def fieldsBefore (d a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => fieldsBefore d a k + (decide (upper d a k)).toNat

/-- Address of the next actual field at this dense cursor. -/
def fieldStart (source d a cw rw k : ℕ) : ℕ := source+cw+fieldsBefore d a k*rw

/-- Division and remainder in the native loop test exactly the ordered pair
used by the square table's finite enumeration. -/
theorem upper_iff {d a : ℕ} (k : Fin (d*d*a)) :
    upper d a k.val ↔ ((entryOrder d a).symm k).1.1 ≤ ((entryOrder d a).symm k).1.2 := Iff.rfl

end Cube.DeclarationBits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeDirectedIntervalInit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Load the geometry and scratch configuration, then compute the square table length. -/
def setup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 3,
  readFrame 3 62 63 6, readFrame 4 62 63 7, readFrame 5 62 63 48,
  readFrame 6 62 63 56, readFrame 7 62 63 57, readFrame 8 62 63 58,
  .binary .mul 9 6 6]

/-- Clear one directed label-pair entry on each loop iteration. -/
def clear : Code := .block [
  .copy 13 0, .whileLt 13 9 (.block [.binary .add 14 7 13, .store 14 0, .binary .add 13 13 1])]

/-- Load the geometry configuration and initialize its pair-width scratch array. -/
def init : Code := .seq setup clear

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeDirectedIntervalKernel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Read the two processed cells and their width. Preserve direction, and add the
whole live cable to its ordered-label counter with one native store per result. -/
def cableStep : Code := .block [
  .binary .mul 14 2 13, .binary .add 14 3 14, .load 15 14,
  .binary .add 14 14 1, .load 16 14, .binary .add 14 14 1, .load 17 14,
  .binary .add 18 8 13,
  .ifEq 15 16 (.store 18 0) (.block [
    .binary .add 19 5 15, .load 19 19, .binary .add 20 5 16, .load 20 20,
    .binary .mul 19 19 6, .binary .add 19 19 20, .binary .add 19 7 19,
    .load 20 19, .store 18 20, .binary .add 20 20 17, .store 19 20]),
  .binary .add 13 13 1]

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeDirectedIntervalPass
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Scan only cable rows, independently of their widths. -/
def cablePass : Code := .block [.copy 13 0,.whileLt 13 4 cableStep]

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDataWriter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission.DataWriter

open VPVNP.BurstRAM Packing.Directory
open DiagonalResidueRAM (word)
open Packing.Directory.ISA (pushWords)

/-- Decode the frame and establish the immutable constants, source stride and cursors.
Register 10 counts rows; register 20 points to the next seven output words. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 7,
  readFrame 4 62 63 8, readFrame 5 62 63 9, readFrame 6 62 63 72, readFrame 7 62 63 3,
  readFrame 8 62 63 21, readFrame 9 62 63 1, readFrame 11 62 63 4,
  .binary .sub 9 9 1, .binary .mul 9 9 11, .binary .add 9 7 9, .binary .add 9 9 7,
  .copy 10 0, readFrame 20 62 63 12]

/-- Select the actual source address, then look up the receiver's team and bank. -/
def compute : Code := .block [
  .binary .mul 30 10 3, .binary .add 30 4 30,
  popWord 22 30, popWord 23 30, popWord 24 30, popWord 25 30, popWord 26 30,
  popWord 27 30, .load 28 30,
  .binary .mul 30 26 2, .binary .add 30 6 30, .load 29 30, .binary .add 30 30 1,
  .load 31 30, .binary .add 31 31 27,
  .ifEq 24 0 (.binary .mul 32 23 9)
    (.seq (.binary .mul 32 23 7) (.binary .add 32 8 32)),
  .binary .add 32 32 25]

/-- Emitted columns, in the physical scheduler's order. -/
def columns : List Reg := [1,22,29,28,32,0,31]

/-- Lower one descriptor and advance to the next raw row. -/
def step : Code := .block [compute,pushWords columns,.binary .add 10 10 1]

/-- Fill the initial data rows and publish their count before shared rows append. -/
def program : Code := .block [setup, .whileLt 10 5 step, writeFrame 5 62 63 13]

end RoutingISA.Transmission.DataWriter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedRowSetupModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedRowSetup

open VPVNP.BurstRAM Cube.Physical.Owned

/-- Primary and secondary scalars needed by the row setup code. -/
structure Layout where
  /-- Symbol alphabet. -/
  d : ℕ
  /-- Number of physical blocks. -/
  blocks : ℕ
  /-- Scalar block width. -/
  bc : ℕ
  /-- Base of the table of alphabet powers. -/
  power : ℕ
  /-- Secondary header base. -/
  header : ℕ
  /-- Packet bank base. -/
  bank : ℕ

/-- Calling registers kept across each row setup. -/
abbrev Held (j : Reg) : Prop := j ∈ ([0,1,3,4,7,14,15,22,23,36,37] : List Reg)

/-- Native setup common to the packet and singleton iterators. It also computes the
singleton trial count and the per-orientation number of scalar bits. -/
def single : Code := .block [readFrame 10 62 63 59,readFrame 5 62 63 60,.binary .sub 5 5 1,
  readFrame 51 62 63 63,.constant 54 7,.binary .add 54 51 54,.load 13 54,
  .constant 54 8,.binary .add 54 51 54,.load 17 54,readFrame 52 62 63 62,
  .binary .add 53 52 4,.load 12 53,.binary .add 53 52 5,.load 11 53,
  .binary .mul 19 11 11,readFrame 55 62 63 61,.binary .mul 21 13 55,
  .copy 18 0,.constant 2 2]

end RoutingISA.OwnedRowSetup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedRowSetupSingle
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedRowSetup

open VPVNP.BurstRAM Cube.Physical.Owned

/-- Reverse the two endpoint symbols for the second orientation. -/
def swap : Code := .block [.copy 54 14,.copy 14 15,.copy 15 54]

end RoutingISA.OwnedRowSetup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteTimedSupply
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedSupply

open VPVNP VPVNP.RAMTape VPVNP.BurstRAM TeamPrivateTape TeamPrivateFragment
open TeamPrivateValue TeamPrivateTimeout TeamPrivateCall TeamSiteChoices

variable {Q Γ : Type} {m g w : ℕ}

/-- Store the decremented finite counter in the successor control while keeping
every write and tape motion of the native command. -/
def step {N : ℕ} (left : Fin (N+1)) (c : TapeCommand Q Γ m) : TapeCommand (Fin (N+1) × Q) Γ m :=
  ⟨(⟨left.val-1,(Nat.sub_le ..).trans_lt left.isLt⟩,c.next),c.write,c.direction⟩

/-- The auxiliary finite-control table inspects the original halt before it tests
for an exhausted clock. -/
def table (N : ℕ) (P : TapeTable Q Γ m) : TapeTable (Fin (N+1) × Q) Γ m := fun st heads =>
  match P st.2 heads with
  | .halt a s => .halt a s
  | .one c => if st.1.val = 0 then .halt false false else .one (step st.1 c)
  | .two l r => if st.1.val = 0 then .halt false false else .two (step st.1 l) (step st.1 r)

/-- Reindex a natural counter bounded by the initial budget. -/
abbrev count {N : ℕ} (n : ℕ) (h : n ≤ N) : Fin (N+1) := ⟨n,Nat.lt_succ_of_le h⟩

/-- Finite-control description used to obtain chronological event lists at a fixed
length. Its code is independent of the choices and RAM contents. -/
def shadow (N : ℕ) (M : TeamSite.Macro Q Γ m g) : TeamSite.Macro (Fin (N+1) × Q) Γ m g where
  alphabet := M.alphabet
  digit := M.digit
  inputTape := M.inputTape
  table := table N M.table
  start := (count N le_rfl,M.start)

end TeamSite.TimedSupply

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISASingleTallyFamily
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SingleTally

open Cube.RowAccum VPVNP.BurstRAM

/-- Initialize the actual row base, dimension, and radix for the accepted pair. -/
def setup : Code := .block [.copy 45 9, .binary .add 46 5 1, .copy 47 10]

/-- Run one actual coordinate-tally scan per scalar singleton offset. -/
def family : Code := .seq setup (Owned.bitLoop singleLoop)

end RoutingISA.SingleTally

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderInstall
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM Packing.Directory.ISA

/-- Retain the coordinate width and initialize the row-width computation. -/
def nextWidth : Code := .block [.copy 31 46,.binary .add 45 33 1]

/-- The fixed installation fragment reads the primary frame, calculates both
binary widths and the packet volume, then writes the thirteen consecutive cells. -/
def install (n bits : ℕ) : Code := .seq setup (.seq (volumeCode n bits)
  (.seq HeaderInstall.width (.seq nextWidth (.seq HeaderInstall.width
  (.seq (.copy 32 46) (pushWords columns))))))

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeHostScatterRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The public registers and the outer index survive the read-only address stages. -/
def KeepsDirectory (c : Code) : Prop := ∀ j : Reg,
  (j.val ≤ 13 ∨ 24 ≤ j.val ∧ j.val ≤ 29) → c.keeps j = true

instance (c : Code) : Decidable (KeepsDirectory c) := inferInstanceAs (Decidable (∀ j : Reg, (j.val ≤ 13 ∨ 24 ≤ j.val ∧ j.val ≤ 29) → c.keeps j = true))

/-- Load both cells and the width from the actual three-word record. -/
def readRow : Code := .block [
  .binary .mul 30 3 13,.binary .add 30 4 30,.load 31 30,
  .binary .add 30 30 1,.load 32 30,.binary .add 30 30 1,.load 15 30]

/-- The real cell-owner lookup uses the first word of the two-word per-cell directory. -/
def readOwner (side : Bool) : Code := .block [
  .copy 33 (if side then 32 else 31), .binary .mul 34 2 33,.binary .add 34 9 34,.load 35 34]

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeHostScatterCache
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Native cache fill after the owner check. Registers 15 through 22 are the exact
per-cable ABI for the inner bit copy. -/
def cache (side : Bool) : Code := .block [
  .constant 21 (if side then 1 else 0),
  .binary .add 36 6 31,.load 36 36,.binary .add 37 6 32,.load 37 37,
  .binary .mul 16 36 7,.binary .add 16 16 37,.binary .add 37 8 13,.load 17 37,
  .binary .mul 37 3 16,.binary .add 37 11 37,.load 18 37,.binary .add 37 37 1,.load 19 37,
  .binary .add 37 37 1,.load 20 37,.binary .add 34 34 1,.load 22 34,
  .binary .mul 37 2 13,.binary .add 37 10 37,.binary .add 37 37 21,.load 37 37,.binary .add 22 22 37]

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupWeightRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM

/-- Look up a strict pair in its sorted declaration row and add the fixed selector prefix. -/
def sharedWidth : Code := .block [
  .ifLt 21 22 (.block [.binary .mul 23 21 3,.binary .add 23 23 22])
    (.block [.binary .mul 23 22 3,.binary .add 23 23 21]),
  .binary .mul 23 23 4,.binary .add 23 6 23,.binary .add 23 23 5,
  .load 26 23,.binary .add 26 26 7]

/-- Read the target group into register 21 and the unscaled increment into 26. -/
def Phase.readRow : Phase → Code
  | .init => .nop
  | .shared => .block [.binary .div 21 20 3,.binary .mod 22 20 3,
      .ifEq 21 22 (.copy 26 0) sharedWidth]
  | .data => .block [.binary .add 22 10 20,.load 21 22,.binary .div 21 21 12,
      .binary .mod 21 21 3,.binary .add 22 11 20,.load 26 22]

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionLegCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset Filter VPVNP.BurstRAM

/-- Bit width charged to this team's exterior budget by one descriptor. A
co-located pair is processed locally, and hence has zero exterior width. -/
def TableRow.exteriorWidth (r : TableRow) (u : ℕ) : ℕ :=
  if r.first ≠ r.second ∧ (r.first = u ∨ r.second = u) then r.width else 0

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionTableAllocation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- First address available for later payload or cell-input arrays. -/
def TableLayout.reserveEnd (records R maxRows : ℕ) : ℕ :=
  records + 8*maxRows + 2*R^2 + R^3

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyRAMClear
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Locate the team's fresh counter bank and initialize the clear-loop cursor. -/
def clearSetup : Code := .block [readFrame 48 60 61 32,readFrame 49 60 61 33,
  .constant 50 0,.constant 51 0,.constant 63 1]

/-- Explicitly write one zero word and advance the coordinate number. -/
def clearStep : Code := .block [.binary .add 52 48 50,.store 52 51,.binary .add 50 50 63]

/-- The scratch contents before the routine may be arbitrary. -/
def clear : Code := .seq clearSetup (.whileLt 50 49 clearStep)

variable {w : ℕ}

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyRAMBroadcast
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM VPVNP.TapeWord

variable {w b R d : ℕ}

/-- Flatten a table of subtotal words to their literal little-endian fields. -/
def broadcast (b : ℕ) (a : Fin R → Fin d → ℕ) : List (List Bool) :=
  List.ofFn fun k : Fin (R*d) => wordBits (word b (a k.divNat k.modNat))

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyGather
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyGather

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ}

/-- Public address vector and the verified Boolean digits it reaches. -/
def DigitsAt (m : Memory w) : ℕ → List Bool → Prop
  | _, [] => True
  | p, b::bs => (m (m p).val).val = b.toNat ∧ DigitsAt m (p+1) bs

/-- Natural accumulation with the most significant digit first. -/
def readDigits (a : ℕ) (bs : List Bool) : ℕ := bs.foldl (fun x b => x+x+b.toNat) a

/-- Read one address and bit, and accumulate it only after checking that it is binary. -/
def digitBody : Code := .seq (.load 56 50) (.seq (.load 56 56) (.ifLt 63 56 .reject
  (.block [.binary .add 55 55 55, .binary .add 55 55 56, .binary .add 50 50 63])))

/-- Gather the bits whose addresses occupy the half-open interval in registers 50 and 52.
The value of register 55 is the accumulator. -/
def gather : Code := .whileLt 50 52 digitBody

end DiagonalTallyGather

end BorderVNP
end Computability
end OAI

end


