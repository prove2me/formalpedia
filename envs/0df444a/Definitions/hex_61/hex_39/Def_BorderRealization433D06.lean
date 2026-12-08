-- Prove2me | Definitions.hex_61.hex_39.Def_BorderRealization433D06
-- name    : BorderRealization433D06
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T20:45:09.029128+00:00
-- url     : https://prove2.me/theorems/61397b03-6a3a-596d-b4d6-28d468d77020
-- title:
--   A realization of reader columns from executions at every pin
-- statement:
--   The construction numbers the original assigned paths, bounds the inputs seen by the reader and matches each signed processor value to its requested column. Executions at all pins of the same wiring then give a realization of the reader. Adapted from OpenAI's Lean development under Apache 2.0 for the field-general stretch theorem.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalEnrichedRealization.lean

import Mathlib
import Definitions.hex_67.hex_ad.Def_BorderRealization433D05
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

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
-- OAI.Computability.BorderVNP.DiagonalJointCellProducts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator
open scoped BigOperators Classical

variable {teams w n : ℕ} {gen : Fragment IO}
    {Prefix : Fin teams → Type} [∀ u, Fintype (Prefix u)]
    (pub : Fin teams → Arg → Word w) (mem : ∀ u, Prefix u → Memory w)
    (rows : ∀ u a, GeneratedCells gen n (pub u) (mem u a))

/-- Physical cell IDs for one tuple of completed preparations. Each team
sees its actual directory and executes exactly the rows of its own group. -/
structure JoinedCells (a : ∀ u, Prefix u) where
  /-- The cell names of this profile's attained network. -/
  Cell : Type
  [finite : Fintype Cell]
  /-- Native row enumeration at each team. -/
  order : ∀ u, Fin (Frame.ofMemory (pub u) (mem u (a u))).count ≃ Cell
  /-- Chosen owner of each cell, after the true selector-length declaration. -/
  owner : Cell → Fin teams
  /-- Exact sparse private cell input at its owning team. -/
  cells : Cell → CellInput
  /-- The stored team number equals the running team. -/
  teamAt : ∀ u, (Frame.ofMemory (pub u) (mem u (a u))).team = u.val
  /-- The native ownership test sees the actual group owner's number. -/
  ownerAt : ∀ u (i : Fin (Frame.ofMemory (pub u) (mem u (a u))).count),
    (mem u (a u) ((Frame.ofMemory (pub u) (mem u (a u))).address i.val)).val = (owner (order u i)).val
  /-- The physically supplied generated input on each owned row is this cell's input. -/
  cellAt : ∀ u (i : Fin (Frame.ofMemory (pub u) (mem u (a u))).count),
    owner (order u i) = u → (rows u (a u)).cell i.val = cells (order u i)

attribute [instance] JoinedCells.finite

section

variable {pub mem rows}

/-- The actual guessed interior bit vectors in every cell of this prepared
profile, in the order consumed by its generated sparse statement. -/
abbrev JoinedCells.Private {a : ∀ u, Prefix u} (J : JoinedCells pub mem rows a) :=
  (c : J.Cell) → Fin (J.cells c).privateWires → Bool

/-- Signed output of the private cell programs on those precise guessed
bits followed by the true external argument wires. -/
noncomputable def JoinedCells.privateWeight {a : ∀ u, Prefix u} (J : JoinedCells pub mem rows a)
    (z : J.Private) : ℤ :=
  ∏ c, (J.cells c).directory.weight (CellSparse.lookup (List.ofFn (z c) ++ (J.cells c).external))

end

/-- All true preparation rows and their private cell inputs can be summed
globally before evaluating the tally continuation. Each cell contributes
once regardless of the number of teams and of its current public owner. -/
theorem joint_private_sum (state : ∀ u, Prefix u → ℤ) (reader : ∀ u, Prefix u → ℤ)
    (joint : ∀ a : ∀ u, Prefix u, JoinedCells pub mem rows a) :
    (∏ u : Fin teams, ∑ a : Prefix u, state u a * ((rows u a).product * reader u a)) =
    ∑ a : ∀ u, Prefix u, ∑ z : (joint a).Private,
      (∏ u, state u (a u)) * (joint a).privateWeight z * (∏ u, reader u (a u)) := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _))
  intro a _
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  let J := joint a
  have cell := all_ownedRows_private_sum (fun u => Frame.ofMemory (pub u) (mem u (a u)))
    (fun u => mem u (a u)) J.order J.owner (fun u => (rows u (a u)).cell) J.cells J.teamAt J.ownerAt J.cellAt
  change _ * ((∏ u, (rows u (a u)).product) * _) = _
  change (∏ u, (rows u (a u)).product) = ∑ z : J.Private, J.privateWeight z at cell
  rw [cell,← mul_assoc,Finset.mul_sum,Finset.sum_mul]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteDiagonalCellTracePositive
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.Copied

open Crossing CellSparse CellMacro FieldDirectory

inductive PreservesSign : List Op → Prop where
  | nil : PreservesSign []
  | cons {o ops} (safe : o ≠ .sign) (tail : PreservesSign ops) : PreservesSign (o :: ops)
  | signFalse {ops} (tail : PreservesSign ops) : PreservesSign (.literal false :: .sign :: ops)

theorem appendSafe {a b : List Op} (ha : PreservesSign a) (hb : PreservesSign b) : PreservesSign (a++b) := by
  induction ha with
  | nil => exact hb
  | cons safe _ ih => exact .cons safe ih
  | signFalse _ ih => exact .signFalse ih

theorem flatSafe {A : Type*} (xs : List A) (f : A → List Op) (h : ∀ x ∈ xs, PreservesSign (f x)) :
    PreservesSign (xs.flatMap f) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact appendSafe (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem preserves {ops : List Op} (h : PreservesSign ops) (f : Flags) (v bs : List Bool) (sg : Bool)
    (run : (bs,sg) ∈ Compact.instructionTraces ops f v) : sg = f.minus := by
  induction h generalizing f v bs with
  | nil =>
    cases h : f.ok <;> simp [Compact.instructionTraces,budget,stream,FieldReplay.leaves,code,CellMacro.bank,CellMacro.negative,h] at run
    exact run.2
  | cons safe tail ih =>
    rename_i o ops
    by_cases h : o = .guess
    · subst o
      obtain ⟨bit,rest,_,hr⟩ := (Compact.guess ops f v bs sg).mp run
      exact ih _ _ _ hr
    · rw [Compact.deterministic o h] at run
      have hi := ih _ _ _ run
      cases o <;> first | exact hi | contradiction
  | signFalse tail ih =>
    rw [Compact.deterministic (.literal false) (by decide),Compact.deterministic .sign (by decide)] at run
    simpa [Op.effect] using ih _ _ _ run

def SafeStmt (s : Stmt) := ∀ e, PreservesSign (s.expand e)

theorem fixed (o : Op) (h : o ≠ .sign) : SafeStmt (.fixed o) := fun _ => .cons h .nil

theorem seq {a b : Stmt} (ha : SafeStmt a) (hb : SafeStmt b) : SafeStmt (.seq a b) :=
  fun e => appendSafe (ha e) (hb e)

theorem loop {s : Stmt} (n : NatExpr) (hs : SafeStmt s) : SafeStmt (.loop n s) :=
  fun e => flatSafe _ _ (fun i _ => hs (i::e))

theorem cond {s t : Stmt} (a b : NatExpr) (hs : SafeStmt s) (ht : SafeStmt t) : SafeStmt (.ifEq a b s t) := by
  intro e
  simp only [Stmt.expand]
  split <;> first | exact hs e | exact ht e

theorem list (xs : List Stmt) (h : ∀ s ∈ xs, SafeStmt s) : SafeStmt (sequence xs) := by
  intro e
  rw [expand_sequence]
  exact flatSafe _ _ (fun i hi => h i hi e)

theorem emitSafe (t : Term) (depth : ℕ) : SafeStmt (t.emit depth) := by
  have flipSafe : SafeStmt flip := seq (fixed _ (by decide)) (fixed _ (by decide))
  induction t generalizing depth with
  | lit b => exact fixed _ (by intro h; cases h)
  | wire a => exact fun e => .cons (by intro h; cases h) .nil
  | paramBit a i => exact fun e => .cons (by intro h; cases h) .nil
  | not t ih => exact seq (ih depth) flipSafe
  | and a b ha hb =>
    exact seq (ha depth) (seq (hb (depth+1)) (seq (fixed _ (by decide)) (seq flipSafe (fun _ => .nil))))
  | or a b ha hb =>
    exact seq (ha depth) (seq flipSafe (seq (hb (depth+1)) (seq flipSafe (seq (fixed _ (by decide)) (fun _ => .nil)))))

theorem guardSafe (t : Term) : SafeStmt t.guard := seq (emitSafe t 0) (fixed _ (by decide))

theorem signFalseSafe : SafeStmt (Term.lit false).sign := fun _ => .signFalse .nil

theorem sweepSafe (body : FactorBody) (bs : List BoxBlock) (start : ℕ)
    (h : ∀ b ∈ bs, ∀ f ∈ b.factors, ∀ ix off copy, SafeStmt (body f ix off copy)) :
    SafeStmt (sweep body bs start) := by
  induction bs generalizing start with
  | nil => exact fun _ => .nil
  | cons b bs ih =>
    apply seq _ (ih _ (fun u hu => h u (List.mem_cons_of_mem _ hu)))
    apply loop
    apply list
    intro s hs
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
    exact h b List.mem_cons_self z.1 (List.fst_mem_of_mem_zipIdx hz) _ _ _

theorem totalsSafe (D : Directory) : SafeStmt D.countGuards := by
  apply seq (sweepSafe _ _ _ (fun _ _ f _ _ off _ => guardSafe _)) _
  apply list
  intro s hs
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hs
  apply seq (loop _ (fixed .guess (by decide))) _
  apply seq _ (loop _ (seq (fixed _ (by decide)) (seq (fixed _ (by decide)) (fixed _ (by decide)))))
  apply seq (loop _ (cond _ _ (guardSafe _) (guardSafe _))) _
  apply seq (sweepSafe _ _ _ (fun _ _ _ _ _ _ _ => loop _ (cond _ _ (guardSafe _) (guardSafe _)))) _
  exact loop _ (cond _ _ (guardSafe _) (guardSafe _))

variable {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network d P bits) {F : Type*} [Fintype F]

end FiniteDiagonal.CellTrace.Copied

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativePhaseLimits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Within

variable {w : ℕ} {es fs : List (TeamRAM.Event w)} {t u b c : ℕ}

/-- Concatenating actual histories adds their tick allowances and preserves the maximum burst
and private-choice bounds. -/
theorem append (h : Within t b c es) (k : Within u b c fs) : Within (t+u) b c (es++fs) :=
  ⟨(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add h.cost k.cost),
    fun e he => (List.mem_append.mp he).elim (h.length e) (k.length e),
    fun e he => (List.mem_append.mp he).elim (h.choices e) (k.choices e)⟩

/-- Enlarge any of the three chronological resource cutoffs. -/
theorem mono {t' b' c' : ℕ} (h : Within t b c es) (ht : t ≤ t') (hb : b ≤ b') (hc : c ≤ c') :
    Within t' b' c' es := ⟨h.cost.trans ht,fun e he => (h.length e he).trans hb,fun e he => (h.choices e he).trans hc⟩

end TeamContraction.Within

namespace RoutingISA

open VPVNP.BurstRAM TeamContraction
variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

theorem ordinaryBounds {S : Type} {i : TeamRAM.Instr w S} {a bits vs t sign}
    (ordinary : DiagonalResidueRAM.ordinary i = true) (ha : i.action = some a)
    (hb : i.advance bits vs = some (t,sign)) : a.extra = 0 ∧ bits.length ≤ 1 := by
  cases i with
  | accept | reject | call => contradiction
  | localStep | choose | load | store =>
    cases ha
    refine ⟨rfl,?_⟩
    cases bits with
    | nil => decide
    | cons b xs =>
      cases xs with
      | nil => simp
      | cons x xs => cases vs <;> simp [TeamRAM.Instr.advance] at hb

/-- Native-only assembly can guess a single bit at each event. It never reads a private burst. -/
theorem Runs.nativeOnly_limits {c : Code} {s m es t mt} (run : Runs pub mac c s m es t mt)
    (h : c.nativeOnly = true) : Within (traceCost es) 0 1 es := by
  have all : ∀ e ∈ es, e.action.extra = 0 ∧ e.choices.length ≤ 1 := by
    have pre := DiagonalResidueRAM.at_last run
    have ord (s) : DiagonalResidueRAM.ordinary (c.program.fetch pub mac s) = true := by
      simp only [TeamOpcode.Program.fetch,c.program_tag_native h]
      split
      · cases ((c.program.base.code s.pc).resize w).runLogged pub s.logged <;> try rfl
        rename_i out
        cases out <;> rfl
      · rfl
    clear run
    generalize eq : (⟨0,s⟩ : TeamOpcode.State w (c.slots+1) 64) = first at pre
    generalize eq' : (⟨Fin.last c.slots,t⟩ : TeamOpcode.State w (c.slots+1) 64) = final at pre
    clear eq eq'
    induction pre with
    | nil => simp
    | cons ha step _ ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ordinaryBounds (ord _) ha step
      · exact ih _ he
  exact ⟨le_rfl,fun e he => (all e he).1.le,fun e he => (all e he).2⟩

end RoutingISA

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CompactMachine CellDispatch CellMacro.Generator
open OAI.Computability.BorderVNP.RoutingISA.TypedBatch (scan_bounds)
open scoped BigOperators Classical
variable {w : ℕ}

/-- The real accepted private choices, including zero-returning ones, satisfy all three
paper bounds using the actual packed input words and inclusive native clock. -/
theorem GeneratedCells.within {gen : Fragment IO} {n : ℕ} {pub : Arg → Word w} {s : Bank w} {m : Memory w}
    (C : GeneratedCells gen n pub m) (routines : TeamOpcode.Macros w 8)
    (hf : (pub 0).val+15 < 2^w) (room : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (z : Returns callOwnedCells pub (install gen n routines) s m) :
    Within (privateDirectoryTicks pub m) (TeamScales.width n (1/2)) (n^25) z.val.1 := by
  let f := Frame.ofMemory pub m
  have mem := (cellHistoriesEquiv pub (install gen n routines) s m (mem_choices gen n routines) hf room z).property
  obtain ⟨xs,hx,ev⟩ := Finset.mem_image.mp mem
  obtain ⟨len,ad⟩ := (Frame.mem_rowProducts (mem_choices gen n routines) ..).mp hx
  change setupTrace pub m ++ f.scanTrace m 0 xs = z.val.1 at ev
  rw [← ev]
  have cost := f.directory_charge pub m (install gen n routines) xs ad
  rw [len] at cost
  have head : ∀ e ∈ setupTrace pub m, e.action.extra ≤ TeamScales.width n (1/2) ∧ e.choices.length ≤ n^25 := by
    simp [setupTrace,tick,loadEvent,TeamTranscript.Action.extra]
  have tail := scan_bounds gen routines f m C.packed.cap 0 xs (by simpa only [Nat.zero_add] using len.le) ad
  have all := fun e (he : e ∈ setupTrace pub m ++ f.scanTrace m 0 xs) =>
    (List.mem_append.mp he).elim (head e) (tail e)
  exact ⟨cost.le,fun e he => (all e he).1,fun e he => (all e he).2⟩

/-- A cost and finite per-instruction spelling bound suffice for finite enumeration even if
other parts of the evaluator later reject. -/
theorem finiteReturns_of_within (c : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (t b k : ℕ) (h : ∀ z : Returns c pub mac s m, Within t b k z.val.1) :
    Finite (Returns c pub mac s m) :=
  Finite.of_injective (fun z => (⟨z,h z⟩ : BoundedReturns c pub mac s m t b k)) (fun _ _ eq => Subtype.mk.inj eq)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteDiagonalCellTraceUnsigned
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace

open CellSparse CellMacro Copied

/-- Every stored factor in the directory preserves the sign of a passing trace. -/
abbrev UnsignedDirectory := Directory.SignFree

theorem profileSafe (copies : ℕ) (selector : CellSparse.Port) (w : ℕ) (hist : List ℕ) (routes : List Route) :
    OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.SafeStmt (profileRow copies selector w hist routes) := by
  apply OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.seq (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.loop _ (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.fixed .guess (by decide))) _
  apply OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.seq _ (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.loop _ (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.seq (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.fixed _ (by decide)) (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.seq (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.fixed _ (by decide)) (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.fixed _ (by decide)))))
  apply OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.seq (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.loop _ (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.guardSafe _)) _
  apply OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.seq
  · apply OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.list
    intro s hs
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hs
    exact OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.seq (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.seq (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.loop _ (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.cond _ _ (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.guardSafe _) (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.guardSafe _)))
      (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.loop _ (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.loop _ (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.cond _ _ (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.guardSafe _) (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.guardSafe _))))) (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.guardSafe _)
  · apply OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.list
    intro s hs
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hs
    exact OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.seq (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.guardSafe _) (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.loop _ (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.loop _ (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.loop _ (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.guardSafe _))))

theorem recordSafe (boxes : List (List Factor)) (r : Record) : OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.SafeStmt (recordGuard boxes r) := by
  cases r with
  | zero | equal => exact OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.loop _ (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.loop _ (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.guardSafe _))
  | box => exact OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.guardSafe _
  | profile c s w h rs => exact profileSafe c s w h rs

theorem safeFields (D : Directory) (h : UnsignedDirectory D) : OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.SafeStmt D.checkAssignment := by
  apply OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.seq _ (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.seq _ (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.totalsSafe D))
  · apply OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.list
    intro s hs
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hs
    exact recordSafe _ _
  · apply OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.sweepSafe
    intro b hb f hf ix off copy
    obtain ⟨r,hr,hb'⟩ := List.mem_filterMap.mp hb
    cases r with
    | zero | equal | profile => contradiction
    | box id base count stride =>
      obtain rfl := Option.some.inj hb'
      change f ∈ D.boxes.getD id [] at hf
      rw [List.getD_eq_getElem?_getD] at hf
      cases pick : D.boxes[id]? with
      | none => simp [pick] at hf
      | some box =>
        simp only [pick,Option.getD_some] at hf
        have safe := h box (List.mem_of_getElem? pick) f hf
        cases f with
        | sign => exact safe.elim
        | truth | gadget | unary => exact OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.seq (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.guardSafe _) OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.signFalseSafe

/-- No signed auxiliary cancellation is possible in the real bytecode traces
of an unsigned sparse field directory, including all profile and subtotal rows. -/
theorem unsigned_positive (D : Directory) (h : UnsignedDirectory D) (e : List ℕ) (wires ext tail : List Bool) (sg : Bool)
    (run : (tail,sg) ∈ Compact.assignmentTails D e wires ext) : sg = false :=
  OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.preserves (safeFields D h e) ⟨true,false⟩ _ _ _ run

/-- Exact unsigned native tape count at a fixed initial wire assignment. -/
theorem unsigned_card (D : Directory) (h : UnsignedDirectory D) (e : List ℕ) (wires ext : List Bool) :
    ((Compact.assignmentTails D e wires ext).card : ℤ) = D.weight (lookup (wires ++ ext)) := by
  rw [← Compact.assignmentTails_sum D e wires ext]
  let T := Compact.assignmentTails D e wires ext
  change (T.card : ℤ) = ∑ p ∈ T, TeamTape.haltWeight true p.2
  calc (T.card : ℤ) = ∑ _ ∈ T, (1 : ℤ) := by simp
       _ = _ := by
         apply Finset.sum_congr rfl
         rintro ⟨tail,sg⟩ ht
         rw [unsigned_positive D h e wires ext tail sg ht]
         rfl

end FiniteDiagonal.CellTrace

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSewnTape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.SewnTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Packing.PhysicalEpochs Cover TeamContraction
open ExternalSew ExternalSew.GridHosts VPVNP
open scoped BigOperators Classical

set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} (U : Factory.Dense.Programs S)
    {R r pins link k axes gridDepth a regs w ec width s copies T start : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)

attribute [local instance] batchFinite

variable (deep : (Factory.ofDenseSchedule U).floor+1+(Factory.ofDenseSchedule U).drop*T ≤ start) (count : (Factory.ofDenseSchedule U).fan^T*copies = R+1)
    (bottom : (Factory.ofDenseSchedule U).State (fun _ : Fin (tileCount axes gridDepth) => copies*(inputBlockWidth r (k+1) axes gridDepth)) start 0)
    (installed : bottom.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => (inputBlockWidth r (k+1) axes gridDepth)) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < (inputBlockWidth r (k+1) axes gridDepth))

/-- The precise tagged tables after all normalized epochs, carrying the
fine-route private choices and the matched physical exterior wires. -/
noncomputable def tags (q : ((Factory.ofDenseSchedule U).histories deep bottom T).Index)
    (z : Fin ((Factory.ofDenseSchedule U).fan^T) → Fin copies → W.Hidden position) :
    Tracked (Port (Factory.ofDenseSchedule U).fan (Fin copies × Unit) T) (PairedParameters k s) Gadget
      (Nat.clog 2 (r*(2*k+1)+1)) (network U p fit position free deep count bottom installed q) :=
  denseSewnTerm U (wiring p fit free pins) axes gridDepth order position deep count bottom installed y hy pos
    (base U p fit W position bottom installed) hg q z

end Diagonal.CellEntries.SewnTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNumberedTape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.SewnTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Packing.PhysicalEpochs Cover TeamContraction
open ExternalSew ExternalSew.GridHosts VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical

set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} (U : Factory.Dense.Programs S)
    {R r pins link k axes gridDepth a regs w ec width s copies T start : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)

attribute [local instance] numberedBatchFinite

variable (deep : (Factory.ofDenseSchedule U).floor+1+(Factory.ofDenseSchedule U).drop*T ≤ start) (count : (Factory.ofDenseSchedule U).fan^T*copies = R+1)
    (bottom : (Factory.ofDenseSchedule U).State (fun _ : Fin (tileCount axes gridDepth) => copies*(inputBlockWidth r (k+1) axes gridDepth)) start 0)
    (installed : bottom.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => (inputBlockWidth r (k+1) axes gridDepth)) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < (inputBlockWidth r (k+1) axes gridDepth))

variable {cn cd cb ch cK cs : ℕ} {Pin : Type} [Fintype Gadget]
    (packet : ∀ q, PacketPlacement (Port (Factory.ofDenseSchedule U).fan (Fin copies × Unit) T)
      cn cd cb ch cK (network U p fit position free deep count bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (encode : Pin → Fin pins → Bool)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

/-- Each physical path has one public geometry history, one original private
route assignment per batch copy, then one passing packed cube assignment.
The scalar and length declaration choices are attached to that same path. -/
noncomputable abbrev assignedPath (i : Pin) :=
  Assigned.Path (network U p fit position free deep count bottom installed) packet
    (tags U p fit W position free deep count bottom installed y hy pos hg)
    (fun i _ => bank i) cubePos i

end Diagonal.CellEntries.SewnTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewEnrichedSum
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)
    {Team Param Gadget Hidden : Type} [Fintype Team] [Fintype Param] [Fintype Hidden] {exp : ℕ}
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

/-- Enumerate the nested original team owners of the tagged terminal. -/
noncomputable local instance {j : ℕ} : Fintype (Port (fan S) Team j) := Replay.batchFinite (fan S) Team j

/-- The actual tagged terminal after pairing the partner-field intervals at
their retained hosts and grouping the free literal and pin fields. -/
noncomputable def enrichedSewnTerm (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden) :=
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
  let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos ((fan S)^T) copies count
  h.grouped hg (GridHosts.gridRoom G Fintype.card_pos)
    (FineView.tracked L lane (EnrichedOuterReplay.terminal M y hy pos bottom base q z).flat)

omit [Fintype Hidden] in
/-- The partner-wire intervals and grouped free words feed the original
local table at the same retained vertex. Its scalar occurrences therefore
use the payload already charged to that vertex before sewing. -/
theorem enrichedSewn_payloadBound (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden)
    (payload : ((packHistory bottom M.epoch T).term q).val.pack.layout.Site → ℕ)
    (bound : PayloadBound (EnrichedOuterReplay.terminal M y hy pos bottom base q z).flat.tags payload) :
    PayloadBound (enrichedSewnTerm G axes gridDepth order position count M bottom installed
      y hy pos base hg q z).tags payload := by
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
  let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos ((fan S)^T) copies count
  have preserve (tag : Tracked (Port (fan S) Team T) Param Gadget exp L)
      (ht : PayloadBound tag.tags payload) :
      PayloadBound (h.grouped hg (GridHosts.gridRoom G Fintype.card_pos) (FineView.tracked L lane tag)).tags payload :=
    fun v _ _ g => ht v _ _ g
  exact preserve _ bound

/-- Literal, pin and shared wire bits at the actual original grid lanes. -/
noncomputable def enrichedGridInputs (pin : Fin pins → Bool) (ext : Exterior R r link → Bool) :=
  FineView.extend (GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos
    ((fan S)^T) copies count) (fun p _ => Prewire.publicBits G p.1 pin ext p.2)

set_option maxHeartbeats 2000000 in
/-- Summing the post-sew terms of the complete enriched program computes
the common exterior-wire sum, retaining its actual public branch enumeration
and independent private choices on all original copies. -/
theorem sum_enriched_sewn (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth) (pin : Fin pins → Bool)
    (bank : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
      GridHosts.inputBlockWidth r n axes gridDepth))
    (delivered : ∀ p, let a := freeLane hg (GridHosts.gridRoom G Fintype.card_pos) p
      bank a.1 a.2 = freeBits G pin p) :
    (∑ ext : Exterior R r link → Bool, ∏ i : Fin ((fan S)^T), ∑ z : Hidden,
      ((base z).valued values).tensor (fun p => enrichedGridInputs G axes gridDepth count pin ext (i,p))) =
      ∑ q : (packHistory bottom M.epoch T).Index, ∑ z : Fin ((fan S)^T) → Hidden,
        ((enrichedSewnTerm G axes gridDepth order position count M bottom installed y hy pos base hg q z).valued values).tensor bank := by
  let H := packHistory bottom M.epoch T
  let input := enrichedGridInputs G axes gridDepth count pin
  let tag := EnrichedOuterReplay.terminal M y hy pos bottom base
  let term (q : H.Index) (z : Fin ((fan S)^T) → Hidden) (ext : Exterior R r link → Bool) :=
    ((tag q z).flat.valued values).tensor (input ext)
  calc
    _ = ∑ ext, ∑ q : H.Index, ∑ z, term q z ext :=
      Finset.sum_congr rfl fun ext _ => EnrichedOuterReplay.terminal_sum M y hy pos bottom base values lookup (input ext)
    _ = ∑ q : H.Index, ∑ z, ∑ ext, term q z ext := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro z _
      let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
      let L := (flattenPack T (H.term q).val.pack).layout
      exact (physical_grouped G h hg (GridHosts.gridRoom G Fintype.card_pos)
        (FineView.tracked L _ (tag q z).flat) values pin bank delivered).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalEnrichedTape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance batchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

/-- Original routed box table on the actual initial state, chosen before
the input program's private literal values are installed. -/
noncomputable def base (z : Fin copies → W.Hidden position) :
    Tracked (Fin copies × Unit) (PairedParameters k s) Gadget (Nat.clog 2 (r*(2*k+1)+1)) bottom.val.pack.layout :=
  (W.bundle position copies z).castLayout installed.symm

/-- The physical sewn layout on this particular public computation history.
It retains the actual cable-row ordering and saved frame data. -/
noncomputable abbrev network (q : (packHistory bottom M.epoch T).Index) :=
  enrichedSewnLayout (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom installed q

/-- All true private parameters, unary uses and gadget positions read on
the public state's actual sewn network. -/
noncomputable def tags (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position) :
    Tracked (Port (EnrichedOuter.fan S) (Fin copies × Unit) T) (PairedParameters k s) Gadget
      (Nat.clog 2 (r*(2*k+1)+1)) (network p fit position free count M bottom installed q) :=
  enrichedSewnTerm (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom installed
    y hy pos (base p fit W position bottom installed) hg q z

/-- The full sum over the compiler's enriched histories, including every
field assignment and both copies of the original private cable coordinates. -/
theorem substituted_eq (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (pin : Fin pins → Bool) (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))
    (delivered : ∀ z, let a := freeLane hg (gridRoom (SewnTape.wiring p fit free pins) Fintype.card_pos) z
      bank a.1 a.2 = freeBits (SewnTape.wiring p fit free pins) pin z) :
    substituted E k s (SewnTape.wiring p fit free pins).slot pin = ∑ q : (packHistory bottom M.epoch T).Index,
      ∑ z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position,
        ((tags p fit W position free count M bottom installed y hy pos hg q z).valued values).tensor bank := by
  have eqv := W.tape_groups count p fit position values free pin
  refine eqv.trans (Eq.trans ?_ (sum_enriched_sewn (SewnTape.wiring p fit free pins)
    axes gridDepth order position count M bottom installed y hy pos (base p fit W position bottom installed)
    values lookup hg pin bank delivered))
  apply Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _))
  intro ext _
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _))
  intro z _
  exact (Tracked.castLayout_tensor installed.symm (W.bundle position copies z) values _).symm

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNumberedEnrichedTape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance numberedBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type} [Fintype Gadget]
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (encode : Pin → Fin pins → Bool)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

/-- Each physical path has one public geometry history, one original private
route assignment per batch copy, then one passing packed cube assignment.
The public rows retain their actual per-branch sparse names and saved bits. -/
noncomputable abbrev assignedPath (i : Pin) :=
  Assigned.Path (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg)
    (fun i _ => bank i) cubePos i

/-- All scalar positions, including selected zero positions, and all real
parameter occurrences on this assignment, in the reader's native order. -/
noncomputable def assigned (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (i : Pin) (v : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i) :=
  Assigned.numbered (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg)
    (fun i _ => bank i) cubePos ord (SewnTape.teamNumber _ T copies R count) i v

/-- Equation (11.2) on the original wired parse table. The same named
fine verifier is used on every substituted pin, on all subsequent choices
of literal tails and at every finite scalar specialization. -/
theorem numbered_expansion (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (cube : ValidTables (values ∘ cubePos)) (i : Pin)
    (delivered : ∀ z, let a := freeLane hg (gridRoom (SewnTape.wiring p fit free pins) Fintype.card_pos) z
      bank i a.1 a.2 = freeBits (SewnTape.wiring p fit free pins) (encode i) z) :
    numberedSubstituted E k s ord (SewnTape.wiring p fit free pins).slot (encode i) =
      ∑ v : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i,
        monomial (assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i v).exponents
          ((assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i v).coefficient values) :=
by
  have row := Assigned.numbered_row (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos
    ord (SewnTape.teamNumber _ T copies R count) (SewnTape.wiring p fit free pins).slot encode values cube i
  have sewn := substituted_eq p fit W position free count M bottom installed y hy pos hg
    values lookup (encode i) (bank i) delivered
  refine Eq.trans ?_ (Eq.trans (row (sewn.trans ?_)) ?_)
  · unfold numberedSubstituted
    exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl
  · apply Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _))
    intro q _
    exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl
  · exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalEnrichedTerminalPayload
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedOuterReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open scoped Classical BigOperators BorderVNP.Epoch.Cube

attribute [local instance] portFintype

universe u

variable {D m exp start T : ℕ} [NeZero D] {K E Team Param Gadget Hidden P : Type}
  [Field K] [Field E] [Fintype Team] [Fintype Param] [Fintype P] {bits : P → ℕ}
  {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e}
  {shape : ℕ → Shape} {W : ℕ → Type} [∀ j, Fintype (W j)] {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)]
  {w : ℕ → ℕ → ℕ} {good : ∀ j, EnrichedOuter.State S start P bits shape W j → Prop}
  {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{0,u} deep good V w)

/-- Enumerate nested team labels in the actual outer recursion. -/
noncomputable local instance {n : ℕ} : Fintype (Port (fan S) Team n) := Replay.batchFinite (fan S) Team n

omit [∀ j, Fintype (W j)] in
theorem transported_bound {n : ℕ} {c : Fin (fan S) → Admissible good n}
    {r : ∀ i, RecordData (c i).val.pack.layout} {p q : ProfileSum (Admissible good (n+1))}
    (eq : p = q) (tag : ∀ j : p.Index, Tracked (Port (fan S) Team (n+1)) Param Gadget exp (p.term j).val.pack.layout)
    (recs : ReturnedFields c r p) (h : ∀ j, PayloadBound (tag j).tags (recs.field j).payload) :
    ∀ j : q.Index, PayloadBound
      ((OAI.Computability.BorderVNP.Diagonal.CellEntries.FactoryReplay.move (V := fun a => Tracked (Port (fan S) Team (n+1)) Param Gadget exp a.val.pack.layout) eq tag j).tags)
      (((congrArg (ReturnedFields c r) eq.symm).mpr recs).field j).payload := by
  subst q
  exact h

variable (y : e.Entry → E)
  (hy : ∀ p : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry p = 0 →
    MvPolynomial.eval₂Hom (Int.castRingHom E) y p = 0)
  (pos : e.Entry → Gadget)

/-- One active enriched outer node preserves the scalar count against the actual
payload recorded by this same node's returned-field operation. -/
theorem node_payloadBound (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (tag : ∀ i, Tracked (Port (fan S) Team n) Param Gadget exp (c i).val.pack.layout)
    (r : ∀ i, RecordData (c i).val.pack.layout) (old : ∀ i, PayloadBound (tag i).tags (r i).payload)
    (q : (M.epoch n c).Index) :
    PayloadBound (advance M y hy pos n c tag q).tags ((M.nodeRecords n c r).field q).payload := by
  let : Fintype (Port (fan S) P n) := portFintype
  let epoch := M n hn
  have h (i : (epoch.choice c).Index) :
      PayloadBound (emit epoch y hy pos c tag i).tags ((epoch.returnedFields c r).field i).payload :=
    EnrichedSiteReplay.term_payloadBound epoch.saveNames y hy pos (epoch.run c) tag r old i
  have eq : M.epoch n c = epoch.choice c := dite_eq_left hn
  unfold advance EnrichedOuter.Machine.nodeRecords
  rw [dite_eq_left hn,dite_eq_left hn]
  exact transported_bound eq.symm (emit epoch y hy pos c tag) (epoch.returnedFields c r) h q

variable [Fintype Hidden] (bottom : Admissible good 0)
  (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)
  (fields : RecordData bottom.val.pack.layout)

omit [Fintype Hidden] in
/-- All recursively computed specialized scalar occurrences are covered by the
corresponding original or paid box at the same terminal histogram, even when
several different private bottom assignments share a public transcript. -/
theorem history_payloadBound (leaf : ∀ z, PayloadBound (base z).tags fields.payload)
    (n : ℕ) (hn : n ≤ T) (z : Fin ((fan S)^n) → Hidden) (q : (packHistory bottom M.epoch n).Index) :
    PayloadBound (Outer.term (fun _ (a : Admissible good _) => a.val.pack.layout) bottom M.epoch base
      (advance M y hy pos) n z q).tags (M.historyFields bottom fields n q).payload := by
  induction n with
  | zero => exact leaf (z 0)
  | succ n ih =>
    let c (i : Fin (fan S)) := (packHistory bottom M.epoch n).term (q.1 i)
    let tags (i : Fin (fan S)) := Outer.term (fun _ (a : Admissible good _) => a.val.pack.layout) bottom M.epoch
      base (advance M y hy pos) n (fun j => z (copyIndex (fan S) n (i,j))) (q.1 i)
    let r (i : Fin (fan S)) := M.historyFields bottom fields n (q.1 i)
    exact node_payloadBound M y hy pos n (Nat.lt_of_succ_le hn) c tags r
      (fun i => ih (by omega) (fun j => z (copyIndex (fan S) n (i,j))) (q.1 i)) q.2

omit [Fintype Hidden] in
/-- The flattened row-major terminal tag table uses the same site charge as the
true complete public history's accumulated `RecordData.payload`. -/
theorem terminal_payloadBound (leaf : ∀ z, PayloadBound (base z).tags fields.payload)
    (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden) :
    PayloadBound (terminal M y hy pos bottom base q z).flat.tags (M.historyFields bottom fields T q).payload := by
  have h := history_payloadBound M y hy pos bottom base fields leaf T le_rfl z q
  exact fun v wires _ g => h v wires _ g

end Diagonal.CellEntries.EnrichedOuterReplay

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalEnrichedNativeRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance nativeRowBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type}
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

open BorderVNP.Cube.Physical ParseTable
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

variable {U : ℕ} (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (scalar : Gadget ≃ Fin U) (i : Pin)
    (v : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i)

/-- Subtotals emitted by the current owner of each packed site and packet
vertex, with the grammar and dense scalar IDs used by the actual reader. -/
noncomputable def nativeRow :=
  Assigned.nativeRow (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos ord
    (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) scalar i v

/-- Original batch-indexed term, with its scalar columns numbered by the
same dense table directory the packet lookup uses. -/
noncomputable abbrev nativeTally :=
  (assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i v).numberScalars scalar

/-- Summing all current physical owners recovers the numbered columns of
the true fully assigned term (11.2). -/
theorem sum_nativeRow (j : Fin (Branch.pairedTableParameters (k+1) s + U)) :
    (∑ t, nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v t j) =
    ∑ t, DiagonalTallyRAM.tallyRow
      (nativeTally p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v) t j :=
  Assigned.nativeRow_sum (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos ord
    (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) scalar i v j

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalEnrichedAssignedBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 850000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance payloadBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type}
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

/-- On the original wired parse network every hidden fine assignment has zero
scalar occurrences. Subdivision, the selected sorted stages, their saved
public records and exterior sewing preserve the true expanded payload bound. -/
theorem tags_payload (fields : Epoch.Round.RecordData bottom.val.pack.layout)
    (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position) :
    PayloadBound (tags p fit W position free count M bottom installed y hy pos hg q z).tags
      (M.historyFields bottom fields T q).payload := by
  let seed := base (Gadget := Gadget) p fit W position bottom installed
  have leaf : ∀ z, PayloadBound (seed z).tags fields.payload := by
    intro leaf v zz x g
    have hz := Tracked.cast_no_gadgets (W.bundle (Gadget := Gadget) position copies leaf) installed.symm
      (W.bundle_no_gadgets (Gadget := Gadget) position leaf) v zz x
    change (counters (((W.bundle (Gadget := Gadget) position copies leaf).castLayout installed.symm).tags v zz x)).2 g ≤ _
    rw [hz]
    exact Nat.zero_le _
  exact enrichedSewn_payloadBound (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom
    installed y hy pos seed hg q z (M.historyFields bottom fields T q).payload
    (EnrichedOuterReplay.terminal_payloadBound M y hy pos bottom seed fields leaf q z)

/-- Exact numerical certificate for the scalar coordinates of a numbered
path in (11.2), on the evaluator's own physical profile and packed cube. -/
theorem assigned_counts_bound (fields : Epoch.Round.RecordData bottom.val.pack.layout)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (i : Pin)
    (u : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i)
    (g : Gadget) :
    (∑ t, (assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i u).counts t g) ≤
      (∑ v, (M.historyFields bottom fields T u.1).payload v) +
        Fintype.card (Packet cn cd (packet u.1).blocks × Vertex (cn+1)) :=
  Assigned.numbered_counts_le (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos ord
    (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) (fun q => (M.historyFields bottom fields T q).payload)
    (tags_payload p fit W position free count M bottom installed y hy pos hg fields) i u g

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCheckedCellReport
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse Packing.BottomReports VPVNP.TapeWord
open scoped Classical

/-- Count words as delivered by the physical count-first report bank. -/
def countPart {g d : ℕ} (v : Fin g → Fin d → Bool) : List Bool := (List.ofFn fun i => List.ofFn (v i)).flatten

@[simp] theorem countPart_length {g d : ℕ} (v : Fin g → Fin d → Bool) : (countPart v).length = g*d := by
  simp [countPart,List.length_flatten,List.map_ofFn,Function.comp_def,List.ofFn_const]

theorem countPart_injective {g d : ℕ} : Function.Injective (@countPart g d) := by
  intro a b eqn
  let m := fun i => (lookup (countPart a) i).toNat
  have ha : literalBitsAt m 0 (countPart a) := by simpa [m] using OAI.Computability.BorderVNP.DiagonalTallyCellReports.bank_words [] (countPart a)
  have hb : literalBitsAt m 0 (countPart b) := eqn ▸ ha
  funext i j
  have e := (OAI.Computability.BorderVNP.DiagonalTallyCellReports.count_bits m 0 a ha i j).symm.trans (OAI.Computability.BorderVNP.DiagonalTallyCellReports.count_bits m 0 b hb i j)
  cases ha : a i j <;> cases hb : b i j <;> simp_all

/-- Actual checked report chosen by a fixed core: exact row counts followed
by the copied original weighted-source choices. -/
noncomputable def canonicalTail (obs : List (Bool × Option ℕ)) (g d : ℕ) (pre : List Bool) (bs : List Bundle) : List Bool :=
  countPart (observationCounts obs g d) ++ useTape pre bs

theorem append_checked {D : Directory} (extra : List Record) (wire : ∀ r ∈ extra, Wiring r)
    (bank : ℕ → Bool) (os : List (Bool × Option ℕ)) :
    (appendRows D extra).guardedObservations bank = some os ↔
      D.guardedObservations bank = some os ∧ ∀ r ∈ extra, r.Valid D.boxes bank := by
  have eq : (appendRows D extra).occurrences=D.occurrences := by
    rw [← Directory.blocks_visits,← Directory.blocks_visits,OAI.Computability.BorderVNP.Packing.BottomReports.append_blocks _ _ wire]
  simp only [Directory.guarded_some,appendRows,List.forall_mem_append]
  change ((_ ∧ _) ∧ (appendRows D extra).observations bank=some os) ↔ ((_ ∧ _) ∧ _)
  have ho : (appendRows D extra).observations bank=D.observations bank := by unfold Directory.observations; rw [eq]
  rw [ho]
  tauto

/-- Conditional on a fixed passing core, the actual typed packet has integer
weight one on its unique report spelling and zero on every other spelling. -/
theorem checked_report_weight {l : ReportLayout} (c : ReportCell l) (D : Directory) (pre : List Bool)
    (bs : List Bundle) (obs : List (Bool × Option ℕ)) (unsigned : D.SignFree)
    (layout : D.reportedCounts = countFields pre.length l.gadgets l.countWidth)
    (seen : D.guardedObservations (lookup (pre++c.bits)) = some obs)
    (core : ∀ b ∈ bs, b.CorePass pre)
    (width : (c.bundles.map ReportBundle.useCount).sum = (bs.map Bundle.useBits).sum)
    (range : ∀ i ∈ obs.filterMap Prod.snd, i < l.gadgets)
    (fit : ∀ i : Fin l.gadgets, (obs.filterMap Prod.snd).count i.val < 2^l.countWidth) :
    let extra := supplements (pre.length+l.gadgets*l.countWidth) bs
    (appendRows D extra).weight (lookup (pre++c.bits)) =
      if c.bits=canonicalTail obs l.gadgets l.countWidth pre bs then 1 else 0 := by
  let extra := supplements (pre.length+l.gadgets*l.countWidth) bs
  let bank := lookup (pre++c.bits)
  let uses := c.bundles.flatMap fun b => List.ofFn b.uses
  have unsigned' : (appendRows D extra).SignFree := unsigned
  have huse : uses.length=(bs.map Bundle.useBits).sum := by
    simp only [uses,List.length_flatMap,List.length_ofFn]
    exact width
  have useIff : (∀ r ∈ extra, r.Valid D.boxes bank) ↔ uses=useTape pre bs := by
    have result := supplements_iff_useTape pre (countPart c.counts) uses bs D.boxes core huse
    rw [countPart_length] at result
    simpa only [List.append_assoc,ReportCell.bits,bank,extra,countPart,uses] using result
  have check : (∃ os, (appendRows D extra).guardedObservations bank = some os ∧
      countsValid bank (appendRows D extra).reportedCounts os) ↔ c.bits=canonicalTail obs l.gadgets l.countWidth pre bs := by
    constructor
    · rintro ⟨os,pass,counts⟩
      obtain ⟨orig,extraPass⟩ := (append_checked extra (supplements_wiring _ _) bank os).mp pass
      have eq := Option.some.inj (seen.symm.trans orig)
      subst os
      change countsValid bank D.reportedCounts obs at counts
      rw [layout] at counts
      have digit := (c.checkedCounts pre obs range fit).mp counts
      exact congrArg₂ List.append (congrArg countPart digit) (useIff.mp extraPass)
    · intro spell
      have parts := List.append_inj (show countPart c.counts ++ uses =
        countPart (observationCounts obs l.gadgets l.countWidth) ++ useTape pre bs from spell)
        (by rw [countPart_length,countPart_length])
      refine ⟨obs,(append_checked extra (supplements_wiring _ _) bank obs).mpr ⟨seen,useIff.mpr parts.2⟩,?_⟩
      change countsValid bank D.reportedCounts obs
      rw [layout]
      exact (c.checkedCounts pre obs range fit).mpr (countPart_injective parts.1)
  change (appendRows D extra).weight bank = if c.bits=canonicalTail obs l.gadgets l.countWidth pre bs then 1 else 0
  rw [unsigned'.weight_guarded]
  exact if_congr check rfl rfl

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCheckedCellNative
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse Packing.BottomReports FiniteDiagonal.CellTrace
open scoped Classical

variable {l : ReportLayout}

/-- Feeding a finite native choice vector to the true decoder reconstructs
exactly that vector in the cell's count-and-use report section. -/
theorem ReportCell.finiteTape_bits (c : ReportCell l) (x : Fin c.tailWidth → Bool) :
    (c.withTape (lookup (List.ofFn x)) 0).bits = List.ofFn x := by
  rw [ReportCell.withTape_bits,reportSlice]
  apply congrArg List.ofFn
  funext i
  simpa only [List.append_nil,Nat.zero_add] using CellSparse.lookup_prefix x [] i

theorem exists_spelling {xs : List Bool} {n : ℕ} (h : xs.length=n) :
    ∃ x : Fin n → Bool, List.ofFn x=xs := by
  subst n
  exact ⟨xs.get,by simp⟩

/-- The original report vector and the genuine residual bytecode choices
are both forced. Every surviving native choice has positive sign. This
statement classifies every candidate tape, including all malformed reports. -/
theorem fixed_native_cell {w order privateWires : ℕ} (c : ReportCell l) (D : Directory)
    (g : Fin privateWires → Bool) (boundary : List Bool) (bs : List Bundle)
    (obs : List (Bool × Option ℕ)) (unsigned : D.SignFree)
    (layout : D.reportedCounts=countFields (privateWires+boundary.length) l.gadgets l.countWidth)
    (seen : ∀ t, D.guardedObservations (lookup (List.ofFn g ++ boundary ++ t))=some obs)
    (core : ∀ b ∈ bs, b.CorePass (List.ofFn g ++ boundary))
    (width : (c.bundles.map ReportBundle.useCount).sum=(bs.map Bundle.useBits).sum)
    (range : ∀ i ∈ obs.filterMap Prod.snd, i < l.gadgets)
    (fit : ∀ i : Fin l.gadgets, (obs.filterMap Prod.snd).count i.val < 2^l.countWidth)
    (positiveWord : 0<w) (profile : D.ProfileWidths)
    (clock : ∀ x : Fin c.tailWidth → Bool,
      Copied.FitsClock (appendRows D (supplements (privateWires+boundary.length+l.gadgets*l.countWidth) bs))
        w order privateWires (boundary++List.ofFn x)) :
    let pre := List.ofFn g ++ boundary
    let result := appendRows D (supplements (privateWires+boundary.length+l.gadgets*l.countWidth) bs)
    ∃ u : List Bool, ∀ (x : Fin c.tailWidth → Bool) (tail : List Bool) (sg : Bool),
      Copied.Accepted result w order g (boundary++List.ofFn x) tail sg ↔
        List.ofFn x=canonicalTail obs l.gadgets l.countWidth pre bs ∧ tail=u ∧ sg=false := by
  let pre := List.ofFn g ++ boundary
  let start := privateWires+boundary.length+l.gadgets*l.countWidth
  let extra := supplements start bs
  let result := appendRows D extra
  let correct := canonicalTail obs l.gadgets l.countWidth pre bs
  let tails := fun x : Fin c.tailWidth → Bool => Compact.assignmentTails result [] (List.ofFn g) (boundary++List.ofFn x)
  have plen : pre.length=privateWires+boundary.length := by simp [pre]
  have clen : correct.length=c.tailWidth := by
    simp only [correct,canonicalTail,List.length_append,countPart_length,useTape_length,ReportCell.tailWidth,width]
  have actualUnsigned : result.SignFree := unsigned
  have fits := append_profile profile extra (supplements_wiring start bs)
  have accept (x : Fin c.tailWidth → Bool) (t : List Bool) (sg : Bool) :
      Copied.Accepted result w order g (boundary++List.ofFn x) t sg ↔ (t,sg) ∈ tails x :=
    Compact.typed_native_assignment result _ _ positiveWord fits (clock x) g t sg
  have weight (x : Fin c.tailWidth → Bool) : ((tails x).card : ℤ) = if List.ofFn x=correct then 1 else 0 := by
    let row := c.withTape (lookup (List.ofFn x)) 0
    have bits : row.bits=List.ofFn x := c.finiteTape_bits x
    have widths : (row.bundles.map ReportBundle.useCount).sum=(bs.map Bundle.useBits).sum := by
      simpa only [row,ReportCell.withTape,tapeBundles_useCount] using width
    have obs0 : D.guardedObservations (lookup (pre++row.bits)) = some obs := seen row.bits
    have h := checked_report_weight row D pre bs obs unsigned (plen ▸ layout) obs0 core widths range fit
    dsimp only at h
    rw [plen,bits] at h
    rw [unsigned_card result actualUnsigned]
    simpa only [pre,List.append_assoc,correct,result,extra,start] using h
  obtain ⟨x₀,hx₀⟩ := exists_spelling clen
  have size : (tails x₀).card=1 := by
    have he := weight x₀
    rw [ite_eq_left_iff.mpr (by intro no; exact False.elim (no hx₀))] at he
    exact_mod_cast he
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp size
  have huMem : u ∈ tails x₀ := by simp [hu]
  have plus : u.2=false := unsigned_positive result actualUnsigned [] (List.ofFn g) (boundary++List.ofFn x₀) u.1 u.2 huMem
  refine ⟨u.1,fun x t sg => ?_⟩
  change Copied.Accepted result w order g (boundary++List.ofFn x) t sg ↔ List.ofFn x=correct ∧ t=u.1 ∧ sg=false
  rw [accept]
  by_cases hx : List.ofFn x=correct
  · have ex : x=x₀ := List.ofFn_injective (hx.trans hx₀.symm)
    subst x
    rw [hu,Finset.mem_singleton]
    simp only [hx₀,true_and]
    constructor
    · rintro rfl
      exact ⟨rfl,plus⟩
    · rintro ⟨rfl,hsg⟩
      exact Prod.ext rfl (hsg.trans plus.symm)
  · have eq := weight x
    simp only [hx,ite_false] at eq
    have empty : tails x=∅ := Finset.card_eq_zero.mp (show (tails x).card=0 by exact_mod_cast eq)
    simp [empty,hx]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalReportBatchFiber
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse Packing.BottomReports FiniteDiagonal.CellTrace
open scoped Classical

/-- Data fixed before an owned cell guesses its counts and source uses. -/
structure AssignedCell (l : ReportLayout) where
  /-- The per-cell report whose tape is filled with the guessed bits. -/
  report : ReportCell l
  /-- The directory before the bundle-use records are appended. -/
  initial : Directory
  /-- Number of private Boolean wires assigned by this cell. -/
  privateWires : ℕ
  /-- The values on those private wires. -/
  assignment : Fin privateWires → Bool
  /-- Boundary bits following the private assignment. -/
  boundary : List Bool
  /-- The ordered bundles whose uses are recorded in the report. -/
  bundles : List Bundle
  /-- Observed guard outcomes and their optional indices, in order. -/
  observations : List (Bool × Option ℕ)

variable {l : ReportLayout}

/-- Concatenate the private assignment and the boundary bits. -/
def AssignedCell.pre (s : AssignedCell l) := List.ofFn s.assignment ++ s.boundary

/-- Append bundle-use records after the private, boundary and count fields. -/
def AssignedCell.augmented (s : AssignedCell l) := appendRows s.initial
  (supplements (s.privateWires+s.boundary.length+l.gadgets*l.countWidth) s.bundles)

/-- The canonical report tail determined by the observations and bundle uses. -/
noncomputable def AssignedCell.spelling (s : AssignedCell l) :=
  canonicalTail s.observations l.gadgets l.countWidth s.pre s.bundles

/-- Local data of a genuine passing assignment, stated entirely in terms
of the stored source, true count range, and the actual typed clock. -/
structure AssignedCell.Passing (s : AssignedCell l) (w order : ℕ) : Prop where
  positiveWord : 0 < w
  unsigned : s.initial.SignFree
  layout : s.initial.reportedCounts=countFields (s.privateWires+s.boundary.length) l.gadgets l.countWidth
  seen : ∀ t, s.initial.guardedObservations (lookup (s.pre++t))=some s.observations
  core : ∀ b ∈ s.bundles, b.CorePass s.pre
  uses : (s.report.bundles.map ReportBundle.useCount).sum=(s.bundles.map Bundle.useBits).sum
  range : ∀ i ∈ s.observations.filterMap Prod.snd, i < l.gadgets
  fit : ∀ i : Fin l.gadgets, (s.observations.filterMap Prod.snd).count i.val < 2^l.countWidth
  widths : s.initial.ProfileWidths
  clock : ∀ x : Fin s.report.tailWidth → Bool,
    Copied.FitsClock s.augmented w order s.privateWires (s.boundary++List.ofFn x)

theorem AssignedCell.spelling_length {s : AssignedCell l} {w order : ℕ} (h : s.Passing w order) :
    s.spelling.length=s.report.tailWidth := by
  simp only [spelling,canonicalTail,List.length_append,countPart_length,useTape_length,ReportCell.tailWidth,h.uses]

/-- The copied evaluator accepts this report on the augmented directory with the specified return. -/
def AssignedCell.Returns (s : AssignedCell l) (w order : ℕ) (r : ReportCell l) (ret : List Bool × Bool) : Prop :=
  Copied.Accepted s.augmented w order s.assignment (s.boundary++r.bits) ret.1 ret.2

/-- Classification at the arbitrary physical cursor of this cell in its
team's raw report choice stream. -/
theorem AssignedCell.native (s : AssignedCell l) (w order : ℕ) (h : s.Passing w order) :
    ∃ u : List Bool, ∀ (a : ℕ → Bool) (p : ℕ) (ret : List Bool × Bool),
      s.Returns w order (s.report.withTape a p) ret ↔
      (s.report.withTape a p).bits=s.spelling ∧ ret=(u,false) := by
  obtain ⟨u,hu⟩ := fixed_native_cell s.report s.initial s.assignment s.boundary s.bundles s.observations
    h.unsigned h.layout h.seen h.core h.uses h.range h.fit h.positiveWord h.widths h.clock
  refine ⟨u,fun a p ret => ?_⟩
  rw [Returns,ReportCell.withTape_bits]
  rcases ret with ⟨t,sg⟩
  exact (hu (fun i => a (p+i.val)) t sg).trans (by simp only [Prod.mk.injEq]; rfl)

/-- Per-cell native tape and sign in exactly the order of the report batch. -/
def BatchReturns (w order : ℕ) : List (AssignedCell l) → List (ReportCell l) → List (List Bool × Bool) → Prop
  | [],[],[] => True
  | s::ss,r::rs,t::ts => s.Returns w order r t ∧ BatchReturns w order ss rs ts
  | _,_,_ => False

/-- All successful native cells in a team force exactly one raw report byte
string and exactly one residual tape per cell. Conversely these prescribed
choices return, with positive sign at every cell. -/
theorem batch_native (w order : ℕ) (ss : List (AssignedCell l)) (ok : ∀ s ∈ ss, s.Passing w order) :
    ∃ aux : List (List Bool), ∀ (a : ℕ → Bool) (p : ℕ) (returns : List (List Bool × Bool)),
      let rows := tapeCells a p (ss.map AssignedCell.report)
      BatchReturns w order ss rows returns ↔
        reportBits rows = ss.flatMap AssignedCell.spelling ∧ returns=aux.map (fun u => (u,false)) := by
  induction ss with
  | nil =>
    refine ⟨[],fun a p returns => ?_⟩
    cases returns <;> simp [tapeCells,BatchReturns,reportBits]
  | cons s ss ih =>
    obtain ⟨u,hu⟩ := s.native w order (ok s List.mem_cons_self)
    obtain ⟨us,hus⟩ := ih (fun s h => ok s (.tail _ h))
    refine ⟨u::us,fun a p returns => ?_⟩
    cases returns with
    | nil => simp [tapeCells,BatchReturns]
    | cons t ts =>
      simp only [List.map_cons,tapeCells,BatchReturns,hu,hus,reportBits,List.flatMap_cons,List.cons.injEq]
      have len : (s.report.withTape a p).bits.length = s.spelling.length := by
        rw [ReportCell.bits_length,ReportCell.withTape_tailWidth,s.spelling_length (ok s List.mem_cons_self)]
      constructor
      · rintro ⟨⟨hr,ht⟩,hs,hts⟩
        exact ⟨congrArg₂ List.append hr hs,ht,hts⟩
      · rintro ⟨eqn,ht,hts⟩
        obtain ⟨hr,hs⟩ := List.append_inj eqn len
        exact ⟨⟨hr,ht⟩,hs,hts⟩

/-- The canonical batch word always has the exact length of the report
arena. This lets a real native choice tape realize it, including an empty
batch, empty gadget fields and zero-use sites. -/
theorem batch_spelling_length (w order : ℕ) (ss : List (AssignedCell l)) (ok : ∀ s ∈ ss, s.Passing w order) :
    (ss.flatMap AssignedCell.spelling).length=(reportBits (ss.map AssignedCell.report)).length := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.flatMap_cons,List.map_cons,reportBits,List.length_append,ReportCell.bits_length]
    exact congrArg₂ Nat.add (s.spelling_length (ok s List.mem_cons_self)) (ih (fun v hv => ok v (.tail _ hv)))

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalEnrichedReaderBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u v

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 850000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance readerBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type}
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

open TeamScales Branch ResidueBox ResidueIndex BorderVNP.Cube.Physical Epoch.Round
attribute [local instance] portFintype

/-- On each genuine assigned term of (11.2), every input to the chosen
residue entry lies in its physical field. The start and packet hypotheses
are precisely the measured loads of this installed profile. The uniform
length threshold is supplied by `JointSchedule.eventually_reader_tally_inputs`. -/
theorem assigned_reader_bounds {F₀ : Type*} [Field F₀] (cube : FixedCube F₀)
    {extra E₀ d Q A B j : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{v} scales (E₀+1) d Q A B j)
    (room : ReaderTallyInputsAt cube b (k+1))
    (batchEq : r = stretch b.ρ (k+1)) (candidateEq : s = stretch b.σ (k+1))
    (teamsEq : R = b.physical.teamsPred (k+1)) (cubeEq : cn = cube.pred)
    (alphabetEq : cd = BorderVNP.Cube.alphabet scales.α (k+1))
    (fields : Epoch.Round.RecordData bottom.val.pack.layout) {B₀ : ℕ}
    (cover : (CoverScale.sites (Epoch.Cube D) start : ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+B₀ ≤ TeamScales.width (k+1) (1/2:ℝ)) (seedCap : PhysicalEpochs.SiteCap bottom.val.route fields true B₀)
    (time : T ≤ epochs scales.τ (k+1))
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (i : Pin)
    (u : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i)
    (occupied : ℝ) (occupied_le : occupied ≤ ((R+1)*exterior ((scales.τ:ℝ)/5) r (k+1):ℕ))
    (packed : (packet u.1).blocks = blocksFor occupied (cube.h*cube.b) (cd^(cn+1)))
    (degree : ℕ) :
    let t := assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i u
    Fits (radius (batchDegree (R+1) (pairedTableParameters (k+1) s) r k) degree) (parameterShift t.exponents) ∧
    (∀ l, t.exponents l < 2^b.physical.tally (k+1)) ∧
    (∀ g, (∑ team, t.counts team g) < 2^b.physical.multBits (k+1)) ∧
    (∀ g, (∑ team, t.counts team g) < 2^b.physical.tally (k+1)) := by
  subst r s R cn cd
  intro t
  let payload := ∑ v, (M.historyFields bottom fields T u.1).payload v
  have measured := M.historyFields_total_payload_at_scale bottom fields scales
    (Nat.succ_pos k) (stretch_one b.ρ (k+1)) cover small seedCap T time u.1
  apply room k rfl occupied occupied_le Gadget degree t payload measured
  intro g
  have h := assigned_counts_bound p fit W position free count M bottom installed y hy pos hg
    packet cubePos bank fields ord i u g
  exact packed ▸ h

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalEnrichedNativeRowBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u v

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 850000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance nativeBoundsBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type}
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

open TeamScales Branch ResidueBox ResidueIndex BorderVNP.Cube.Physical Epoch.Round
attribute [local instance] portFintype

/-- The shared tally field can represent all current-owner rows and their
totals for this genuine assigned history. The dense multiplicity field at
each physical scalar ID stores the very same sum with its smaller width. -/
theorem native_reader_bounds {F₀ : Type*} [Field F₀] (cube : FixedCube F₀)
    {extra E₀ d Q A B j : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{v} scales (E₀+1) d Q A B j)
    (room : ReaderTallyInputsAt cube b (k+1))
    (batchEq : r = stretch b.ρ (k+1)) (candidateEq : s = stretch b.σ (k+1))
    (teamsEq : R = b.physical.teamsPred (k+1)) (cubeEq : cn = cube.pred)
    (alphabetEq : cd = BorderVNP.Cube.alphabet scales.α (k+1))
    (fields : Epoch.Round.RecordData bottom.val.pack.layout) {B₀ : ℕ}
    (cover : (CoverScale.sites (Epoch.Cube D) start : ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+B₀ ≤ TeamScales.width (k+1) (1/2:ℝ)) (seedCap : PhysicalEpochs.SiteCap bottom.val.route fields true B₀)
    (time : T ≤ epochs scales.τ (k+1))
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (i : Pin)
    (u : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i)
    (occupied : ℝ) (occupied_le : occupied ≤ ((R+1)*exterior ((scales.τ:ℝ)/5) r (k+1):ℕ))
    (packed : (packet u.1).blocks = blocksFor occupied (cube.h*cube.b) (cd^(cn+1)))
    {U : ℕ} (scalar : Gadget ≃ Fin U) (degree : ℕ) :
    let t := assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i u
    let rows := nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i u
    Fits (radius (batchDegree (R+1) (pairedTableParameters (k+1) s) r k) degree) (parameterShift t.exponents) ∧
      (∀ team j, rows team j < 2^b.physical.tally (k+1)) ∧
      (∀ j, (∑ team, rows team j) < 2^b.physical.tally (k+1)) ∧
      (∀ g : Fin U, (∑ team, rows team (Fin.natAdd (pairedTableParameters (k+1) s) g)) <
        2^b.physical.multBits (k+1)) := by
  intro t rows
  obtain ⟨fit₀,param,gmult,gcount⟩ := assigned_reader_bounds p fit W position free count M bottom installed y hy pos hg
    packet cubePos bank cube scales b room batchEq candidateEq teamsEq cubeEq alphabetEq fields cover small seedCap
    time ord i u occupied occupied_le packed degree
  let t' := t.numberScalars scalar
  have eq (j : Fin (pairedTableParameters (k+1) s + U)) :
      (∑ team, rows team j) = ∑ team, DiagonalTallyRAM.tallyRow t' team j :=
    sum_nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i u j
  have sumFits (j : Fin (pairedTableParameters (k+1) s + U)) :
      (∑ team, rows team j) < 2^b.physical.tally (k+1) := by
    refine Fin.addCases (fun p => ?_) (fun g => ?_) j
    · exact ((eq (Fin.castAdd U p)).trans (DiagonalTallyRAM.tallyRow_parameter t' p)).le.trans_lt (param p)
    · exact ((eq (Fin.natAdd (pairedTableParameters (k+1) s) g)).trans (DiagonalTallyRAM.tallyRow_gadget t' g)).le.trans_lt
        (gcount (scalar.symm g))
  refine ⟨fit₀,fun team j => ?_,sumFits,fun g => ?_⟩
  · exact (Finset.single_le_sum (fun j _ => Nat.zero_le (rows j _)) (Finset.mem_univ team)).trans_lt (sumFits j)
  · exact ((eq (Fin.natAdd (pairedTableParameters (k+1) s) g)).trans (DiagonalTallyRAM.tallyRow_gadget t' g)).le.trans_lt
      (gmult (scalar.symm g))

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedPrepReportRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

theorem redecodeBundles (a b : ℕ → Bool) (bs : List ReportBundle) (p r : ℕ) :
    tapeBundles a p (tapeBundles b r bs)=tapeBundles a p bs := by
  induction bs generalizing p r with
  | nil => rfl
  | cons c cs ih => simp [tapeBundles,ReportBundle.withTape,ReportBundle.useCount,ih]

theorem redecodeCell {l : ReportLayout} (a b : ℕ → Bool) (c : ReportCell l) (p r : ℕ) :
    (c.withTape b r).withTape a p=c.withTape a p := by simp [ReportCell.withTape,redecodeBundles]

theorem redecode {l : ReportLayout} (a b : ℕ → Bool) (cs : List (ReportCell l)) (p r : ℕ) :
    tapeCells a p (tapeCells b r cs)=tapeCells a p cs := by
  induction cs generalizing p r with
  | nil => rfl
  | cons c cs ih => simp [tapeCells,redecodeCell,ih]

theorem recoverBundles (a : ℕ → Bool) (bs : List ReportBundle) (p : ℕ)
    (eqBits : (tapeBundles a p bs).flatMap (fun b => List.ofFn b.uses)=bs.flatMap (fun b => List.ofFn b.uses)) :
    tapeBundles a p bs=bs := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    simp only [tapeBundles,List.flatMap_cons] at eqBits ⊢
    have split := List.append_inj eqBits (by simp [ReportBundle.withTape])
    have uses := List.ofFn_injective split.1
    have same : b.withTape a p=b := by
      cases b
      simp only [ReportBundle.withTape,ReportBundle.mk.injEq,true_and]
      exact heq_of_eq uses
    rw [same,ih _ split.2]

theorem countFields_injective {n d : ℕ} :
    Function.Injective (fun f : Fin n → Fin d → Bool => (List.ofFn fun i => List.ofFn (f i)).flatten) := by
  induction n with
  | zero => intro f g _; funext i; exact i.elim0
  | succ n ih =>
    intro f g h
    simp only [List.ofFn_succ,List.flatten_cons] at h
    obtain ⟨head,tail⟩ := List.append_inj h (by simp)
    have same := ih tail
    funext i
    exact Fin.cases (List.ofFn_injective head) (fun j => congrFun same j) i

theorem recoverCell {l : ReportLayout} (a : ℕ → Bool) (c : ReportCell l) (p : ℕ)
    (eqBits : (c.withTape a p).bits=c.bits) : c.withTape a p=c := by
  unfold ReportCell.bits at eqBits
  have split := List.append_inj eqBits (by simp [List.length_flatten,List.map_ofFn,Function.comp_def])
  have counts := countFields_injective split.1
  have bundles := recoverBundles a c.bundles _ split.2
  cases c
  simp only [ReportCell.withTape,ReportCell.mk.injEq,true_and] at counts ⊢
  exact ⟨bundles,counts⟩

theorem recover {l : ReportLayout} (a : ℕ → Bool) (cs : List (ReportCell l)) (p : ℕ)
    (eqBits : reportBits (tapeCells a p cs)=reportBits cs) : tapeCells a p cs=cs := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih =>
    change (c.withTape a p).bits ++ reportBits (tapeCells a (p+c.tailWidth) cs)=c.bits ++ reportBits cs at eqBits
    obtain ⟨head,tail⟩ := List.append_inj eqBits (by simp only [ReportCell.bits_length,ReportCell.withTape_tailWidth])
    exact congrArg₂ List.cons (recoverCell a c p head) (ih _ tail)

/-- Clear the sampled gadget digits and use flags while retaining the ordered physical
cell headers, bundle geometry, original private factor strings and marked positions. -/
def eraseReportBits {l : ReportLayout} (cs : List (ReportCell l)) := tapeCells (fun _ => false) 0 cs

/-- Exactly the count and use assignments to this list of actual received cells. -/
abbrev ReportAssignments {l : ReportLayout} (cs : List (ReportCell l)) :=
  {rows : List (ReportCell l) // eraseReportBits rows=eraseReportBits cs}

/-- The native stream is bijective with all count-digit and expanded use fields on the
given immutable cells. There is one assignment per bit sequence even for zero-width
counts, unmarked bundles, empty site lists and an owner with no cells. -/
noncomputable def reportAssignmentEquiv {l : ReportLayout} (cs : List (ReportCell l)) :
    ReportTape cs ≃ ReportAssignments cs := by
  apply Equiv.ofBijective (fun tape => ⟨cellsOfTape cs tape,redecode ..⟩)
  constructor
  · intro a b eq
    have bits := congrArg (fun r : ReportAssignments cs => reportBits r.val) eq
    exact List.ofFn_injective (by simpa only [cellsOfTape_bits] using bits)
  · intro rows
    have len := congrArg (fun xs => (reportBits xs).length) rows.property
    simp only [eraseReportBits,tapeCells_bits,reportSlice,List.length_ofFn] at len
    let tape : ReportTape cs := fun i => (reportBits rows.val)[i.val]'(i.isLt.trans_eq len.symm)
    have bits : List.ofFn tape=reportBits rows.val := by
      apply List.ext_getElem
      · simpa using len.symm
      · intro i hi hj; simp [tape]
    let a : ℕ → Bool := fun i => if h : i<(reportBits cs).length then tape ⟨i,h⟩ else false
    have aligned : cellsOfTape cs tape=tapeCells a 0 rows.val := by
      change tapeCells a 0 cs=_
      rw [← redecode a (fun _ => false) cs 0 0]
      change tapeCells a 0 (eraseReportBits cs)=_
      exact (congrArg (tapeCells a 0) rows.property.symm).trans (redecode ..)
    have restored := recover a rows.val 0 (by rw [←aligned,cellsOfTape_bits,bits])
    exact ⟨tape,Subtype.ext (aligned.trans restored)⟩

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM

variable {w description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w}

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeSignedWindow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator
open BorderVNP.Cube BorderVNP.Cube.Tally
open scoped BigOperators Classical
variable {w dim box lanes selectors symbols : ℕ}
variable (id : TableEntry dim box lanes selectors symbols → ℕ)
variable (pub : Arg → Word w) (routines : TeamOpcode.Macros w 8) (gen : Fragment IO) (n : ℕ)
variable (s : Bank w) (m : Memory w)
local notation "mac" => install gen n routines
local notation "groups" => scheduleGroups dim (selectorWidth dim selectors lanes)
local notation "args" => signedInputs id (TeamRows.ownedGroups dim box lanes selectors symbols)

local notation "finish" => finishExpansion signedOccurrences
variable {k : ℕ} (pins : (Fin k → Bool) ≃ Pins.Return pub (install gen n routines) s m)

local notation "preps" => SignedPreps id pub routines gen n s m pins

local notation "expansions" => SignedExpansions id pub routines gen n s m pins

variable {used limit : ℕ} (A : SignedStageWindow id pub routines gen n s m pins used limit)

include A in
/-- The finite enumeration of true preparing prefixes includes those whose later checks reject. -/
theorem SignedStageWindow.preparationFinite (b : Fin k → Bool) : Finite (preps b) := by
  apply finiteReturns_of_within _ _ _ _ _ limit 0 1
  intro z
  have cost := A.fitted b z
  exact (z.property.nativeOnly_limits (signedPrepare_nativeOnly id)).mono (by omega) le_rfl le_rfl

/-- At the actual residual clock the signed evaluation program factors into the independently
guessed column, genuine packed owned cells and the checked residue reader. The bounded sum
itself supplies the finite indexing, without a global termination hypothesis on the program. -/
theorem signedBody_bounded_product (hn : 1 ≤ n) (burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
    (hf : (pub 0).val+15 < 2^w) (room : ∀ b (p : preps b), let f := Frame.ofMemory pub p.val.2.2
      f.base+3*f.count ≤ 2^w)
    (C : ∀ b (p : preps b), GeneratedCells gen n pub p.val.2.2) :
    let (b : Fin k → Bool) := @Fintype.ofFinite (preps b) (A.preparationFinite id pub routines gen n s m pins b)
    boundedValue (signedBody id) pub mac s m (limit-used) burst (n^25) =
      ∑ b : Fin k → Bool, ∑ p : preps b, pathWeight p.val.1 *
        ((C b p).product * tallyValue pub mac (cellBank pub mac p.val.2.1 p.val.2.2) p.val.2.2
          signedOccurrences signedOccurrences_deterministic) := by
  let (b : Fin k → Bool) := @Fintype.ofFinite (preps b) (A.preparationFinite id pub routines gen n s m pins b)
  have calls b (p : preps b) : Finite (Returns callOwnedCells pub mac p.val.2.1 p.val.2.2) :=
    Finite.of_equiv _ (cellHistoriesEquiv pub mac _ _ (mem_choices gen n routines) hf (room b p)).symm
  have tail b (p : preps b) (c : Returns callOwnedCells pub mac p.val.2.1 p.val.2.2) :
      Finite (Returns finish pub mac c.val.2.1 c.val.2.2) :=
    finiteReturns_of_within _ _ _ _ _ A.tallyTicks 0 1 fun z =>
      (z.property.nativeOnly_limits (by decide)).mono (A.tally b p c z) le_rfl le_rfl
  let (b : Fin k → Bool) := @Fintype.ofFinite (expansions b)
    (Finite.of_equiv _ (expansionReturnEquiv pub mac _ _ epochPlacement groups args signedOccurrences))
  let (b : Fin k → Bool) (x : expansions b) := @Fintype.ofFinite (Returns leadEntry pub mac x.val.2.1 x.val.2.2)
    (finiteReturns_of_within _ _ _ _ _ A.readerTicks 0 1 fun z =>
      (z.property.nativeOnly_limits (by decide)).mono (A.reader b x z) le_rfl le_rfl)
  let e := evaluateReturnEquiv pub mac epochPlacement groups args signedOccurrences s m pins
  let : Fintype (Returns (evaluate epochPlacement groups args signedOccurrences) pub mac s m) := Fintype.ofEquiv _ e
  have clock : 1 ≤ n^25 := Nat.one_le_pow _ _ hn
  have budget (z : Returns (signedBody id) pub mac s m) : Within (limit-used) burst (n^25) z.val.1 := by
    obtain ⟨⟨b,x,y⟩,rfl⟩ := e.surjective z
    change Within _ _ _ ((pins b).val.1 ++ (x.val.1 ++ y.val.1))
    have yr := (y.property.nativeOnly_limits (by decide)).mono (A.reader b x y) (Nat.zero_le burst) clock
    obtain ⟨⟨p,c,z⟩,rfl⟩ := (expansionReturnEquiv pub mac (pins b).val.2.1 (pins b).val.2.2
      epochPlacement groups args signedOccurrences).surjective x
    have pr := (p.property.nativeOnly_limits (signedPrepare_nativeOnly id)).mono le_rfl (Nat.zero_le burst) clock
    have cr := ((C b p).within routines hf (room b p) c).mono le_rfl cap le_rfl
    have zr := (z.property.nativeOnly_limits (by decide)).mono (A.tally b p c z) (Nat.zero_le burst) clock
    have pin := ((pins b).property.nativeOnly_limits (by decide)).mono le_rfl (Nat.zero_le burst) clock
    have fit := A.fitted b p
    exact (pin.append ((pr.append (cr.append zr)).append yr)).mono (by omega) le_rfl le_rfl
  exact (boundedValue_eq_sum (evaluate epochPlacement groups args signedOccurrences) pub mac s m (limit-used) burst (n^25) budget).trans (evaluate_packed_product pub routines s m gen n
    epochPlacement groups args signedOccurrences pins signedOccurrences_deterministic hf room C)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointPositiveProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator BorderVNP.Cube

open scoped BigOperators Classical

variable {dim box lanes selectors symbols w : ℕ} (id : TableEntry dim box lanes selectors symbols → ℕ)
    (gen : Fragment IO) (n : ℕ)

/-- Concrete returning state after the packet boot on a team of the
positive branch, with the private-call and total budgets on that state. -/
structure PositiveTeam (w : ℕ) where
  /-- Public word registers fixed in the genuine processor header. -/
  pub : Arg → Word w
  /-- The fixed private routine table; slot zero executes the cell generator. -/
  routines : TeamOpcode.Macros w 8
  /-- Post-boot register file and the physically initialized shared memory. -/
  bank : Bank w
  /-- Shared memory at entry to the positive branch. -/
  memory : Memory w
  /-- Number of independent substituted bits on this team (zero off the lead team). -/
  guessWidth : ℕ
  /-- All and only genuine returns from the signed machine's pin preparation. -/
  pins : (Fin guessWidth → Bool) ≃ Pins.Return pub (install gen n routines) bank memory
  /-- Ticks already charged by the actual startup. -/
  used : ℕ
  /-- Initial native cutoff from the physical packet. -/
  limit : ℕ
  /-- Native burst allowance. -/
  burst : ℕ
  /-- Room for each actual bounded cell burst. -/
  burstFit : TeamScales.width n (1/2) ≤ burst
  /-- Addressability of the native cell-dispatch prefix. -/
  frameFit : (pub 0).val+15 < 2^w
  /-- Directory extent for every returning preparation. -/
  room : ∀ b (p : SignedPreps id pub routines gen n bank memory pins b),
    let f := Frame.ofMemory pub p.val.2.2
    f.base+3*f.count ≤ 2^w
  /-- Physically addressed sparse cell inputs and their genuine generator receipts. -/
  cells : ∀ b (p : SignedPreps id pub routines gen n bank memory pins b),
    GeneratedCells gen n pub p.val.2.2
  /-- Bounds for the actual preparation, private calls, deterministic tally and residue reader. -/
  window : SignedStageWindow id pub routines gen n bank memory pins used limit

namespace PositiveTeam

variable {id gen n} (S : PositiveTeam id gen n w)

/-- The substituted local pin guess and actual physical preparation return. -/
abbrev Prefix := Σ b : Fin S.guessWidth → Bool,
  SignedPreps id S.pub S.routines gen n S.bank S.memory S.pins b

/-- Finiteness follows from the charged public-stage runs, also on rejected
continuations, so the sum retains the whole true prefix domain. -/
noncomputable instance prefixFinite : Fintype S.Prefix := by
  letI (b : Fin S.guessWidth → Bool) := @Fintype.ofFinite _ (S.window.preparationFinite id S.pub S.routines
    gen n S.bank S.memory S.pins b)
  unfold Prefix
  infer_instance

/-- Memory produced by this actual prefix, including its materialized cell directory. -/
abbrev postMemory (p : S.Prefix) := p.2.val.2.2

/-- Genuine sparse private input contract for that preparation's own frame. -/
noncomputable abbrev generated (p : S.Prefix) := S.cells p.1 p.2

/-- Signed contribution of the exact native events preceding the private call. -/
def prefixWeight (p : S.Prefix) := pathWeight p.2.val.1

theorem native_positive (c : Code) (native : c.nativeOnly = true) : c.positive = true := by
  induction c <;> simp_all [Code.nativeOnly,Code.positive,Bool.and_eq_true]

/-- The true preparation uses only ordinary bit choices and unsigned RAM
operations, so its entire chronological prefix contributes one. -/
theorem prefixWeight_one (p : S.Prefix) : S.prefixWeight p = 1 := by
  apply List.prod_eq_one
  intro v hv
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  change TeamRAM.Sign.value a.sign = 1
  rw [(p.2.property.positive (native_positive _ (signedPrepare_nativeOnly id))) a ha]
  rfl

/-- Actual deterministic subtotal check followed by the lead-team matrix
entry count, or the other team's unit check. -/
noncomputable def readerWeight (p : S.Prefix) :=
  let mac := install gen n S.routines
  tallyValue S.pub mac (cellBank S.pub mac p.2.val.2.1 p.2.val.2.2) p.2.val.2.2
    signedOccurrences signedOccurrences_deterministic

/-- The bounded positive body factors through its actual local prefix,
independent owned cell calls and deterministic subtotal continuation. -/
theorem local_sum (hn : 1 ≤ n) :
    boundedValue (signedBody id) S.pub (install gen n S.routines) S.bank S.memory
      (S.limit-S.used) S.burst (n^25) =
      ∑ p : S.Prefix, S.prefixWeight p * ((S.generated p).product * S.readerWeight p) := by
  let (b : Fin S.guessWidth → Bool) := @Fintype.ofFinite _ (S.window.preparationFinite id S.pub S.routines
    gen n S.bank S.memory S.pins b)
  have source := signedBody_bounded_product id S.pub S.routines gen n S.bank S.memory S.pins S.window hn S.burst
    S.burstFit S.frameFit S.room S.cells
  refine source.trans ?_
  exact (Fintype.sum_sigma (fun p : S.Prefix => S.prefixWeight p * ((S.generated p).product * S.readerWeight p))).symm

end PositiveTeam

/-- Complete product on all agreeing positive-branch teams. The remaining
indices are true joint native prefixes and one independently guessed private
bit vector per actually owned cell. -/
theorem joint_positive_program {teams : ℕ} (hn : 1 ≤ n) (S : Fin teams → PositiveTeam id gen n w)
    (joint : ∀ a : (u : Fin teams) → (S u).Prefix,
      JoinedCells (fun u => (S u).pub) (fun u => (S u).postMemory) (fun u => (S u).generated) a) :
    (∏ u, boundedValue (signedBody id) (S u).pub (install gen n (S u).routines)
      (S u).bank (S u).memory ((S u).limit-(S u).used) (S u).burst (n^25)) =
      ∑ a : (u : Fin teams) → (S u).Prefix, ∑ z : (joint a).Private,
        (∏ u, (S u).prefixWeight (a u)) * (joint a).privateWeight z * (∏ u, (S u).readerWeight (a u)) := by
  refine (Finset.prod_congr rfl fun u _ => (S u).local_sum hn).trans ?_
  exact joint_private_sum (fun u => (S u).pub) (fun u => (S u).postMemory) (fun u => (S u).generated)
    (fun u => (S u).prefixWeight) (fun u => (S u).readerWeight) joint

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointAcceptedTerms
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped BigOperators Classical

variable {dim box lanes selectors symbols w teams n : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    {gen : Fragment IO} (S : Fin teams → PositiveTeam id gen n w)

/-- Whether the actual deterministic tally checks return on the prepared cell bank.
This condition precedes any lead-team field computation. -/
def PositiveTeam.tallyReturns (T : PositiveTeam id gen n w) (p : T.Prefix) : Prop :=
  Nonempty (Returns (finishExpansion signedOccurrences) T.pub (install gen n T.routines)
    (cellBank T.pub (install gen n T.routines) p.2.val.2.1 p.2.val.2.2) p.2.val.2.2)

/-- A rejected native tally has no continuation weight. -/
theorem PositiveTeam.readerWeight_reject (T : PositiveTeam id gen n w) (p : T.Prefix)
    (bad : ¬ T.tallyReturns p) : T.readerWeight p = 0 := by
  let mac := install gen n T.routines
  let bank := cellBank T.pub mac p.2.val.2.1 p.2.val.2.2
  let : IsEmpty (Returns (finishExpansion signedOccurrences) T.pub mac bank p.2.val.2.2) :=
    not_nonempty_iff.mp bad
  unfold PositiveTeam.readerWeight tallyValue
  exact Finset.sum_eq_zero fun x _ => isEmptyElim x

variable (joint : ∀ a : (u : Fin teams) → (S u).Prefix,
    JoinedCells (fun u => (S u).pub) (fun u => (S u).postMemory) (fun u => (S u).generated) a)

/-- A joint preparation and all physical private cell bits. Each prefix
already contains its actual local pin guess. -/
abbrev PositiveAssignment := (a : (u : Fin teams) → (S u).Prefix) × (joint a).Private

/-- The physical cell validations and each team's own completed native
subtotal checks are exactly the predicates defining this finite fiber. -/
def positivePass (a : PositiveAssignment S joint) : Prop :=
  (joint a.1).privateWeight a.2 ≠ 0 ∧ ∀ u, (S u).tallyReturns (a.1 u)

/-- The remaining local cell sign times the actual native residue continuation
on all teams. No reduction of the field value is needed to define acceptance. -/
noncomputable def positiveAssignmentWeight (a : PositiveAssignment S joint) : ℤ :=
  (joint a.1).privateWeight a.2 * ∏ u, (S u).readerWeight (a.1 u)

/-- The product of the bounded, agreeing evaluation bodies is the sum on
true passing native preparations and private cells. Real zero-valued residue
entries remain in the fiber. -/
theorem joint_accepted_sum (hn : 1 ≤ n) :
    (∏ u, boundedValue (signedBody id) (S u).pub (install gen n (S u).routines)
      (S u).bank (S u).memory ((S u).limit-(S u).used) (S u).burst (n^25)) =
      ∑ a : {a : PositiveAssignment S joint // positivePass S joint a}, positiveAssignmentWeight S joint a.val := by
  refine (joint_positive_program id gen n hn S joint).trans ?_
  simp only [PositiveTeam.prefixWeight_one,Finset.prod_const_one,one_mul]
  refine (Fintype.sum_sigma (fun a : PositiveAssignment S joint => positiveAssignmentWeight S joint a)).symm.trans ?_
  have no (a : {a : PositiveAssignment S joint // ¬ positivePass S joint a}) :
      positiveAssignmentWeight S joint a.val = 0 := by
    by_cases z : (joint a.val.1).privateWeight a.val.2 = 0
    · exact mul_eq_zero_of_left z _
    · have failure : ¬ ∀ u, (S u).tallyReturns (a.val.1 u) := fun h => a.property ⟨z,h⟩
      obtain ⟨u,hu⟩ := not_forall.mp failure
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ u) ((S u).readerWeight_reject _ hu))
  have h := Fintype.sum_subtype_add_sum_subtype (positivePass S joint) (positiveAssignmentWeight S joint)
  simpa only [no,Finset.sum_const_zero,add_zero] using h.symm

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPositiveReportChoices
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellSparse DiagonalResidueRAM
open scoped Classical

variable {w order : ℕ} {l : ReportLayout} (ss : List (AssignedCell l))
    (ok : ∀ v ∈ ss, v.Passing w order)

/-- All received counts and use flags and all residual private choices at the
fixed original assignments. The erased geometry is the received geometry. -/
abbrev ReportChoice (w order : ℕ) (ss : List (AssignedCell l)) :=
  {v : ReportAssignments (ss.map AssignedCell.report) × List (List Bool × Bool) //
    BatchReturns w order ss v.1.val v.2}

include ok in
/-- There is exactly one passing physically addressed assignment, including
the residual choice tapes of all its cells. Its native report stream consists
of the canonical count and use spellings, with positive signs throughout. -/
theorem reportChoice_unique : ∃ z : ReportChoice w order ss,
    reportBits z.val.1.val=ss.flatMap AssignedCell.spelling ∧
      (∀ t∈z.val.2, t.2=false) ∧ ∀ y : ReportChoice w order ss,y=z := by
  let cs := ss.map AssignedCell.report
  let spell := ss.flatMap AssignedCell.spelling
  have len := batch_spelling_length w order ss ok
  let tape : ReportTape cs := fun i => spell[i.val]'(i.isLt.trans_eq len.symm)
  have spelling : List.ofFn tape=spell := by
    apply List.ext_getElem
    · exact List.length_ofFn.trans len.symm
    · intro j hj _; simp [tape]
  obtain ⟨aux,haux⟩ := batch_native w order ss ok
  let rows := reportAssignmentEquiv cs tape
  let ret := aux.map fun u => (u,false)
  have actual (a : ReportTape cs) (r : List (List Bool × Bool)) :
      BatchReturns w order ss (cellsOfTape cs a) r ↔
      reportBits (cellsOfTape cs a)=spell ∧ r=ret :=
    haux (fun i => if h : i < (reportBits cs).length then a ⟨i,h⟩ else false) 0 r
  have image : reportBits rows.val=spell := (cellsOfTape_bits cs tape).trans spelling
  let z : ReportChoice w order ss := ⟨(rows,ret),(actual tape ret).mpr ⟨image,rfl⟩⟩
  refine ⟨z,image,?_,?_⟩
  · intro t ht
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
    rfl
  · intro y
    let b := (reportAssignmentEquiv cs).symm y.val.1
    have rowEq : reportAssignmentEquiv cs b = y.val.1 := Equiv.apply_symm_apply ..
    have rowVal : cellsOfTape cs b = y.val.1.val := congrArg Subtype.val rowEq
    have witnessed := (actual b y.val.2).mp (rowVal ▸ y.property)
    have same : b=tape := List.ofFn_injective ((cellsOfTape_bits cs b).symm.trans (witnessed.1.trans spelling.symm))
    exact Subtype.ext (Prod.ext (rowEq.symm.trans (congrArg (reportAssignmentEquiv cs) same)) witnessed.2)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPositiveReportWeights
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse FiniteDiagonal.CellTrace
open scoped Classical

variable {l : ReportLayout} {w order : ℕ}

/-- An arbitrary physical report assignment has the frozen number of rows. -/
theorem assignedRows_length {ss : List (AssignedCell l)} (r : ReportAssignments (ss.map AssignedCell.report)) :
    r.val.length=ss.length := by
  have same := congrArg List.length r.property
  simpa only [eraseReportBits,tapeCells_length,List.length_map] using same

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenReaderBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Branch Crossing Cover Shortening Shortening.Adaptive Packing PhysicalEpochs Packing.DeckGrid
open Diagonal Diagonal.CellEntries Diagonal.ExternalSew GridHosts TeamContraction TeamScales EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP BorderVNP.Epoch BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E K₀ Gadget : Type} [Field K] [Field E] [Field K₀]
    {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r k pins link a regs w ec width s copies T d header Q : ℕ} (plan : SeedPlan S (k+1) r d T copies header Q)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => tileCount (Fintype.card (Cube D)) d
local notation "G₀" => tapeTemplate p fit pins
variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
    {σ : Type} [Fintype σ] (x : σ → Bool)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies=R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) (Fintype.card (Cube D)) d)
local notation "G₁" => SewnTape.wiring p fit free pins
local notation "M" => plan.compiled.machine
local notation "leaf" => plan.frozenLeaf G₀ order position W code siteID edgeID portID table x
local notation "bank" => canonicalBank (G := G₁) hg (gridRoom G₁ (Fintype.card_pos : 0 < tiles))

variable (cube : FixedCube K₀) {extra E₀ deg Q₀ A B j cut : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{0} scales (E₀+1) deg Q₀ A B j)
    (length : LengthBudget b cut (k+1)) (room : ReaderTallyInputsAt cube b (k+1))
    (batch : r = stretch b.ρ (k+1)) (candidate : s = stretch b.σ (k+1)) (groups : R = b.physical.teamsPred (k+1))
    (depthEq : d+1 = CoverScale.initialDepth (Cube D) r (k+1)) (time : T = epochs scales.τ (k+1))
    (small : 1+initialMass (D := D) (k+1) r d copies header ≤ TeamScales.width (k+1) (1/2:ℝ))

/-- The row-major finite enumeration used in the assigned packet expansion. -/
noncomputable local instance readerTeamFinite {j : ℕ} : Fintype (Port (fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (fan S) (Fin copies × Unit) j

variable (packet : ∀ q, PacketPlacement (Port (fan S) (Fin copies × Unit) T)
      cube.pred (BorderVNP.Cube.alphabet scales.α (k+1)) cube.b cube.h cube.copies (EnrichedTape.network p fit position free count plan.compiled.machine
        (plan.frozenLeaf (tapeTemplate p fit pins) order position W code siteID edgeID portID table x) rfl q))
    (cubePos : BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width → Gadget)
local notation "volume" => ((R+1)*exterior ((scales.τ:ℝ)/5) r (k+1) : ℕ)
local notation "alphabet" => BorderVNP.Cube.alphabet scales.α (k+1)
local notation "Paths" => EnrichedTape.assignedPath p fit W position free count M leaf rfl y hy pos hg packet cubePos bank
local notation "terms" => EnrichedTape.assigned p fit W position free count M leaf rfl y hy pos hg packet cubePos bank

include length room batch candidate groups depthEq time small in
/-- Every original assigned path satisfies the four numerical reader tests, using the
actual initial program's expanded bank fields and the common exterior reservation.
The packet equality is the block count of the selected finite cube labeling. -/
theorem frozen_assigned_reader_bounds
    (packed : ∀ q, (packet q).blocks = BorderVNP.Cube.Physical.blocksFor volume (cube.h*cube.b) (alphabet^(cube.pred+1)))
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (raw : Fin pins → Bool) (u : Paths raw) (degree : ℕ) :
    let z := terms ord raw u
    Fits (radius (batchDegree (R+1) (pairedTableParameters (k+1) s) r k) degree) (parameterShift z.exponents) ∧
    (∀ l, z.exponents l < 2^b.physical.tally (k+1)) ∧
    (∀ g, (∑ team, z.counts team g) < 2^b.physical.multBits (k+1)) ∧
    (∀ g, (∑ team, z.counts team g) < 2^b.physical.tally (k+1)) := by
  have cover : (CoverScale.sites (Cube D) (d+1):ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ) := by
    rw [depthEq,batch]
    exact length.cover.2.2.2.1
  have expanded := plan.frozenLeaf_bankCap G₀ order position W code siteID edgeID portID table x
  exact EnrichedTape.assigned_reader_bounds (D := D) (m := m) (k := k) (s := s) (r := r) (R := R)
    («axes» := Fintype.card (Cube D)) (gridDepth := d) (start := d+1) (copies := copies) (T := T)
    (regs := regs) (rw := w) (ec := ec) (width := width) (a := a) (order := order) (pins := pins) (link := link)
    (Gadget := Gadget) (E := E) (K := K) (cs := cube.width) p fit W position free count M leaf rfl y hy pos hg packet cubePos bank
    cube scales b room batch candidate groups rfl rfl _ cover small expanded time.le ord raw u volume le_rfl (packed u.1) degree

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointExterior
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped Classical BigOperators

variable {R r t d link inner n w : ℕ} {Edge : Type}

variable {dim box lanes selectors symbols : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ} {gen : Fragment IO}

/-- An accepting positive path across the entire wired instance. Its exterior
is shared, its team prefixes include the genuine local pin guesses, and its
private cell guesses occur once for each physically owned cell. -/
abbrev AcceptedExterior {X : Type*} (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (joint : ∀ x (a : (u : Fin (R+1)) → (S x u).Prefix), JoinedCells (fun u => (S x u).pub)
      (fun u => (S x u).postMemory) (fun u => (S x u).generated) a) :=
  (x : X) × {a : PositiveAssignment (S x) (joint x) // positivePass (S x) (joint x) a}

/-- Sum over all actual shared wires, followed by all successful private
preparations and passing cells. A mathematically zero residue entry stays
in the accepted domain. The local post-boot state and its cutoff are supplied
by the physical startup execution. -/
theorem sum_accepted_exteriors (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (eval : Code) (mac : TeamOpcode.Macros w 8) (pub : Fin (R+1) → Arg → Word w)
    (reg : Fin (R+1) → Bank w) (limit burst : ℕ) (hn : 1 ≤ n)
    {supported : (Exterior R r link → Bool) → Prop}
    (S : {ext : Exterior R r link → Bool // supported ext} →
      Fin (R+1) → PositiveTeam id gen n w)
    (joint : ∀ x (a : (u : Fin (R+1)) → (S x u).Prefix), JoinedCells (fun u => (S x u).pub)
      (fun u => (S x u).postMemory) (fun u => (S x u).generated) a)
    (reject : ∀ ext, ¬ supported ext →
      (∏ u, positiveMaskedNativeValue G eval mac pub reg args pin limit burst (n^25) ext u) = 0)
    (boot : ∀ x u, positiveMaskedNativeValue G eval mac pub reg args pin limit burst (n^25) x.val u =
      boundedValue (signedBody id) (S x u).pub (install gen n (S x u).routines) (S x u).bank (S x u).memory
        ((S x u).limit-(S x u).used) (S x u).burst (n^25)) :
    (∑ ext, ∏ u, positiveMaskedNativeValue G eval mac pub reg args pin limit burst (n^25) ext u) =
      ∑ a : AcceptedExterior S joint, positiveAssignmentWeight (S a.1) (joint a.1) a.2.val := by
  let f := fun ext => ∏ u, positiveMaskedNativeValue G eval mac pub reg args pin limit burst (n^25) ext u
  have split := Fintype.sum_subtype_add_sum_subtype (supported) f
  have zero (a : {ext : Exterior R r link → Bool // ¬ supported ext}) : f a.val = 0 :=
    reject a.val a.property
  simp only [zero, Finset.sum_const_zero,add_zero] at split
  refine split.symm.trans ?_
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro x _
  refine (Finset.prod_congr rfl fun u _ => boot x u).trans ?_
  exact joint_accepted_sum (S x) (joint x) hn

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointReaderValue
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM TeamContraction CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped Classical

variable {dim box lanes selectors symbols w n : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    {gen : Fragment IO} (S : PositiveTeam id gen n w)

/-- The unique returning deterministic subtotal computation on a passing
prepared assignment. Its output memory contains the serialized totals. -/
noncomputable def finish (p : S.Prefix) (ok : S.tallyReturns p) :
    Returns (finishExpansion signedOccurrences) S.pub (install gen n S.routines)
      (cellBank S.pub (install gen n S.routines) p.2.val.2.1 p.2.val.2.2) p.2.val.2.2 :=
  ok.some

/-- A returning nonlead tally has exactly the unit continuation weight. -/
theorem other_reader_one (p : S.Prefix) (ok : S.tallyReturns p)
    (other : (S.finish p ok).val.2.2 (S.pub 0).val ≠ 0) : S.readerWeight p = 1 :=
  Diagonal.tallyValue_otherTeam _ _ _ _ signedOccurrences signedOccurrences_deterministic (by decide)
    (S.finish p ok).property other

end RoutingISA.Evaluator.PositiveTeam

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator
open BorderVNP.Cube
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {teamPred r multBits tally w pin exp : ℕ} (reader : ChosenReader chart (teamPred+1) r multBits tally w pin)

local notation "h" => pairedTableParameters (k+1) s
local notation "query" => Board.Physical h pin tally (G.Entry ⊕ ι)
local notation "guess" reader => Guess (Fin h) (ChosenReader.gridRank reader) (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)

/-- Physical lead-team receipt on the native memory produced by its genuine
finished subtotal stage. Its fields name actual locations and bytes, not
an assertion that a contraction or a matrix has the desired value. -/
structure ReaderImage (pub : Arg → Word w) (out : Memory w)
    (rowBits colBits : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (μ : Fin (pairedTableParameters (k+1) s) →₀ ℕ) (δ : G.Entry ⊕ ι → ℕ) where
  /-- Packed reader's public work registers and source addresses. -/
  base : ℕ
  /-- Start of the native residue entry's working region. -/
  entry : ℕ
  /-- Packed literal containing its actual gate program. -/
  dense : ℕ
  /-- Substituted binary index. -/
  row : ℕ
  /-- Live binary index. -/
  col : ℕ
  /-- Binary subtotal word array. -/
  totals : ℕ
  /-- The same extended directory stored in the native packet. -/
  extension : Fin 81 → Word w
  /-- Physical output of the finite-field staged reader is allocated in this word range. -/
  layout : DiagonalResidueRAM.Layout base entry dense
    (sourceAddress row col totals ∘ (Fintype.equivFin query).symm) (Fintype.card (guess reader)) reader.gates w
  /-- The startup frame fits the public address space. -/
  frame : (pub 0).val+30 < 2^w
  /-- Native read of the finite circuit header. -/
  control : packFrame pub out dense entry (6+3*reader.gates+Fintype.card query)
  /-- The bytes of the actual advised circuit remain at the addressed memory range. -/
  literal : DiagonalTallyBits.WordsAt out dense ((reader.nativePacket base entry row col totals extension).entry.map wordBits)
  /-- Every named original bit of the substituted row is present. -/
  rowImage : ∀ j, out (row+j.val) = wordBit w (rowBits j)
  /-- Every original bit of the independent live column is present. -/
  colImage : ∀ j, out (col+j.val) = wordBit w (colBits j)
  /-- The accumulated parameter exponents occupy their numbered coordinates. -/
  powers : ∀ (i : Fin h) (j : Fin tally), out (totals+i.val*tally+j.val) = wordBit w ((μ i).testBit j.val)
  /-- Every gadget coordinate is the true sum of its occurrence multiplicities. -/
  gadgets : ∀ (i : G.Entry ⊕ ι) (j : Fin tally), out (totals+(h+(Fintype.equivFin (G.Entry ⊕ ι) i).val)*tally+j.val) =
    wordBit w ((δ i).testBit j.val)

variable {dim box lanes selectors symbols n : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    {gen : Fragment IO} (S : Fin (teamPred+1) → PositiveTeam id gen n w)
    (joint : ∀ a : (u : Fin (teamPred+1)) → (S u).Prefix,
      JoinedCells (fun u => (S u).pub) (fun u => (S u).postMemory) (fun u => (S u).generated) a)
    (a : PositiveAssignment S joint) (ok : positivePass S joint a)

/-- Reduction of this actual accepted joint term. All nonlead subtotal
continuations return one. The lead team's genuine circuit handles the
independently guessed raw pin, including out-of-range codes. -/
theorem joint_entry (rowBits : Fin ((h+2)*pin) → Bool) (j : Index (Fin (Module.finrank (ZMod R.p) chart.E))
    (Fin h) (chart.pinRadius (teamPred+1) r)) (t : Tally (Fin (teamPred+1)) (Fin h) (G.Entry ⊕ ι) exp)
    (sign : (joint a.1).privateWeight a.2 = 1)
    (team : ∀ u, ((S u).finish (a.1 u) (ok.2 u)).val.2.2 ((S u).pub 0).val = u.val)
    (I : ReaderImage reader (S 0).pub ((S 0).finish (a.1 0) (ok.2 0)).val.2.2 rowBits
      ((boxPinCodec h reader.rankFits reader.boxFits).encode j) t.exponents (fun l => ∑ u, t.counts u l))
    (range : ResidueIndex.Fits (chart.pinRadius (teamPred+1) r) (parameterShift t.exponents))
    (widthP : ∀ i, t.exponents i < 2^tally)
    (multiplicity : ∀ l, ∑ u, t.counts u l < 2^multBits)
    (widthG : ∀ l, ∑ u, t.counts u l < 2^tally) :
    let codec := boxPinCodec h reader.rankFits reader.boxFits
    (positiveAssignmentWeight S joint a : ZMod R.p) = (codec.decode rowBits).elim 0 fun i =>
      entryWeight R.p (Module.finBasis (ZMod R.p) chart.E) (chart.pinRadius (teamPred+1) r) (R.p^reader.power)
        (pow_pos R.prime.pos reader.power) (signedEquations chart.E k s ord chart.advice) t.exponents i j
        (t.coefficient chart.gadgets) := by
  intro codec
  unfold positiveAssignmentWeight
  rw [sign,one_mul,Finset.prod_eq_single (0 : Fin (teamPred+1))]
  · have read := reader.tallyValue_entry (S 0).pub _ _ _ signedOccurrences signedOccurrences_deterministic (by decide)
      ((S 0).finish (a.1 0) (ok.2 0)).property (Fin.ext (team 0)) I.base I.entry I.dense I.row I.col I.totals I.extension
      I.layout I.frame I.control I.literal rowBits (codec.encode j) t.exponents (fun l => ∑ u, t.counts u l)
      I.rowImage I.colImage I.powers I.gadgets range widthP multiplicity widthG
    have back : (boxPinCodec h reader.rankFits reader.boxFits).decode (codec.encode j) = some j :=
      (codec.decode_eq_some (codec.encode j) j).mpr rfl
    change _ = (codec.decode rowBits).elim 0 _ at read
    simp only [back,Option.elim_some] at read
    refine read.trans ?_
    unfold Tally.coefficient
    congr 1
  · intro u _ other
    exact (S u).other_reader_one (a.1 u) (ok.2 u) (fun eq => other (Fin.ext ((team u).symm.trans (congrArg Fin.val eq))))
  · simp

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointFiberColumn
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 1200000

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueIndex TeamContraction ProcessorSlots
open RoutingISA RoutingISA.Evaluator CellMacro.Generator BorderVNP.Cube
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {teamPred r multBits tally w pin exp : ℕ} (reader : ChosenReader chart (teamPred+1) r multBits tally w pin)

local notation "h" => pairedTableParameters (k+1) s
local notation "Raw" => (Fin ((h+2)*pin) → Bool)
local notation "Idx" => Index (Fin (Module.finrank (ZMod R.p) chart.E)) (Fin h) (chart.pinRadius (teamPred+1) r)

variable {dim box lanes selectors symbols n : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    {gen : Fragment IO} {X : Type} [Fintype X] (S : X → Fin (teamPred+1) → PositiveTeam id gen n w)
    (joint : ∀ x (a : (u : Fin (teamPred+1)) → (S x u).Prefix), JoinedCells (fun u => (S x u).pub)
      (fun u => (S x u).postMemory) (fun u => (S x u).generated) a)
    (Path : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Type) [∀ b, Fintype (Path b)]
    (assigned : ∀ b, Path b → Tally (Fin (teamPred+1)) (Fin (pairedTableParameters (k+1) s)) (G.Entry ⊕ ι) exp)

/-- Path-level data for a live native column. The bijection accounts for the
entire exterior, all private pin guesses, public profiles, cube selectors,
shared and local bits, owned cell witnesses and subtotal checks. The memory
image refers to the actual output of the unique finishing run on that path. -/
structure NativeColumnFiber (j : Idx) where
  /-- Decode every accepted complete native assignment, with its inverse. -/
  path : AcceptedExterior S joint ≃ (Σ b : Raw, Path b)
  /-- Passing Boolean private validators contribute unit sign on these cells. -/
  cellSign : ∀ a : AcceptedExterior S joint, (joint a.1 a.2.val.1).privateWeight a.2.val.2 = 1
  /-- The finish stage retained each processor's literal team number. -/
  team : ∀ (a : AcceptedExterior S joint) u, ((S a.1 u).finish (a.2.val.1 u) (a.2.property.2 u)).val.2.2
    ((S a.1 u).pub 0).val = u.val
  /-- Physical lead input to the installed finite-field reader. -/
  image : ∀ a : AcceptedExterior S joint, let p := path a
    let t := assigned p.1 p.2
    ReaderImage reader (S a.1 0).pub ((S a.1 0).finish (a.2.val.1 0) (a.2.property.2 0)).val.2.2 p.1
      ((boxPinCodec h reader.rankFits reader.boxFits).encode j) t.exponents (fun l => ∑ u, t.counts u l)

/-- Sum the values of the complete physical preparations using their decoded
rows and genuine reader-memory images. An invalid substituted raw code is
handled by the reader's real zero contribution. -/
theorem NativeColumnFiber.sum {j : Idx} (F : NativeColumnFiber reader S joint Path assigned j)
    (bounds : ∀ b a, let t := assigned b a
      ResidueIndex.Fits (chart.pinRadius (teamPred+1) r) (parameterShift t.exponents) ∧
      (∀ i, t.exponents i < 2^tally) ∧ (∀ l, ∑ u, t.counts u l < 2^multBits) ∧
      (∀ l, ∑ u, t.counts u l < 2^tally)) :
    let codec := boxPinCodec h reader.rankFits reader.boxFits
    ((∑ a : AcceptedExterior S joint, positiveAssignmentWeight (S a.1) (joint a.1) a.2.val : ℤ) : ZMod R.p) =
      ∑ i : Idx, ∑ a : Path (codec.encode i), entryWeight R.p (Module.finBasis (ZMod R.p) chart.E)
        (chart.pinRadius (teamPred+1) r) (R.p^reader.power) (pow_pos R.prime.pos reader.power)
        (signedEquations chart.E k s ord chart.advice) (assigned (codec.encode i) a).exponents i j
        ((assigned (codec.encode i) a).coefficient chart.gadgets) := by
  intro codec
  let amount := fun (b : Raw) (a : Path b) (i : Idx) => entryWeight R.p (Module.finBasis (ZMod R.p) chart.E)
    (chart.pinRadius (teamPred+1) r) (R.p^reader.power) (pow_pos R.prime.pos reader.power)
    (signedEquations chart.E k s ord chart.advice) (assigned b a).exponents i j ((assigned b a).coefficient chart.gadgets)
  rw [Int.cast_sum]
  refine (Fintype.sum_equiv F.path _ (fun p => (codec.decode p.1).elim 0 (amount p.1 p.2)) ?_).trans ?_
  · intro a
    let p := F.path a
    obtain ⟨range,powers,mult,gadgets⟩ := bounds p.1 p.2
    exact joint_entry reader (S a.1) (joint a.1) a.2.val a.2.property p.1 j (assigned p.1 p.2)
      (F.cellSign a) (F.team a) (F.image a) range powers mult gadgets
  · rw [Fintype.sum_sigma]
    exact codec.sum_decode_paths Path amount

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeWiredFiber
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueIndex TeamContraction ProcessorSlots
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped Classical BigOperators
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {e : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField e aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pin exp t link inner : ℕ} (reader : ChosenReader chart (R+1) r mult tally w pin)
    {Edge : Type} {dim box lanes selectors symbols : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)

local notation "h" => pairedTableParameters (k+1) s

local notation "Idx" => Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin h) (chart.pinRadius (R+1) r)
local notation "codec" => boxPinCodec h reader.rankFits reader.boxFits

variable (G : Wiring R r t ((pairedTableParameters (k+1) s+2)*pin) link inner (k+1) Edge) (args : Fin (R+1) → UnitAddresses)
    (mac : TeamOpcode.Macros w 8) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (limit burst : ℕ) (Path : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Type) [∀ raw, Fintype (Path raw)]
    (assigned : ∀ raw, Path raw → Tally (Fin (R+1)) (Fin (pairedTableParameters (k+1) s)) (e.Entry ⊕ ι) exp)

/-- The data obtained after running the startup and the private calls for
one live pin. Each team is indexed by the same assignment of the original
exterior wires. The decoder recovers complete substituted paths from the
actual accepted native returns, including the true reader memory image. -/
structure ChosenReader.WiredPinExecution (j : Idx) where
  /-- Shared exteriors on which every team can reach the private call. -/
  supported : (Exterior R r link → Bool) → Prop
  /-- A failed pre-call preparation on an agreeing exterior contributes zero. -/
  unsupported : ∀ ext, PositiveExterior G args ((codec).encode j) w ext → ¬ supported ext →
    (∏ u, positiveMaskedNativeValue G (signedBody id) mac pub reg args ((codec).encode j)
      limit burst ((k+1)^25) ext u) = 0
  /-- Returning program for each team on the jointly prepared exteriors. -/
  model : {ext : Exterior R r link → Bool // PositiveExterior G args ((codec).encode j) w ext ∧ supported ext} →
    Fin (R+1) → PositiveTeam id gen (k+1) w
  /-- Cell preparations on the same physical private bit banks. -/
  joined : ∀ x (a : (u : Fin (R+1)) → (model x u).Prefix), JoinedCells (fun u => (model x u).pub)
    (fun u => (model x u).postMemory) (fun u => (model x u).generated) a
  /-- Value and remaining cutoff after the real exterior startup. -/
  boot : ∀ x u, positiveMaskedNativeValue G (signedBody id) mac pub reg args ((codec).encode j)
    limit burst ((k+1)^25) x.val u =
    boundedValue (signedBody id) (model x u).pub (install gen (k+1) (model x u).routines)
      (model x u).bank (model x u).memory ((model x u).limit-(model x u).used) (model x u).burst ((k+1)^25)
  /-- Bijection and reader input for the full profile and original private assignments. -/
  fiber : NativeColumnFiber reader model joined Path assigned j

variable {reader id gen G args mac pub reg limit burst Path assigned}

/-- On this pin the physically installed program has exactly the desired
column. The signed mode split, startup rejection, positive execution, and
the four numerical reader inputs refer to one shared wiring and one clock. -/
theorem ChosenReader.WiredPinExecution.column [Fintype Edge] {j : Idx}
    (run : reader.WiredPinExecution id gen G args mac pub reg limit burst Path assigned j)
    (modes : signedContraction G.slot ((codec).encode j) =
      (if (codec).encode j = (codec).encode reader.star then 1 else 0) +
        ∑ ext, ∏ u, positiveMaskedNativeValue G (signedBody id) mac pub reg args ((codec).encode j)
          limit burst ((k+1)^25) ext u)
    (reject : ∀ ext, ¬ PositiveExterior G args ((codec).encode j) w ext →
      (∏ u, positiveMaskedNativeValue G (signedBody id) mac pub reg args ((codec).encode j)
        limit burst ((k+1)^25) ext u) = 0)
    (bounds : ∀ raw a, let z := assigned raw a
      Fits (chart.pinRadius (R+1) r) (parameterShift z.exponents) ∧
      (∀ i, z.exponents i < 2^tally) ∧ (∀ g, ∑ u, z.counts u g < 2^mult) ∧ (∀ g, ∑ u, z.counts u g < 2^tally)) :
    (signedContraction G.slot ((codec).encode j) : ZMod C.p) =
      (if j = reader.star then 1 else 0) + ∑ i, ∑ a : Path ((codec).encode i),
        entryWeight C.p (Module.finBasis (ZMod C.p) chart.E) (chart.pinRadius (R+1) r) (C.p^reader.power)
          (pow_pos C.prime.pos reader.power) (signedEquations chart.E k s ord chart.advice)
          (assigned ((codec).encode i) a).exponents i j ((assigned ((codec).encode i) a).coefficient chart.gadgets) := by
  have combine := sum_accepted_exteriors G args ((codec).encode j) (signedBody id) mac pub reg limit burst
    (Nat.succ_pos k) run.model run.joined (fun ext bad => by
      by_cases agrees : PositiveExterior G args ((codec).encode j) w ext
      · exact run.unsupported ext agrees (fun ready => bad ⟨agrees,ready⟩)
      · exact reject ext agrees) run.boot
  have bits : (codec).encode j = (codec).encode reader.star ↔ j = reader.star := by
    constructor
    · intro eqn
      have a := ((codec).decode_eq_some ((codec).encode j) j).2 rfl
      have b := ((codec).decode_eq_some ((codec).encode j) reader.star).2 eqn
      exact Option.some.inj (a.symm.trans b)
    · rintro rfl
      rfl
  have weighted := NativeColumnFiber.sum reader run.model run.joined Path assigned run.fiber bounds
  rw [modes, combine, Int.cast_add]
  apply congrArg₂ (·+·)
  · by_cases same : j = reader.star
    · simp only [ite_eq_left (bits.mpr same), ite_eq_left same, Int.cast_one]
    · simp only [ite_eq_right (mt bits.mp same), ite_eq_right same, Int.cast_zero]
  · refine Eq.trans (congrArg (fun v : ℤ => (v : ZMod C.p)) ?_) weighted
    exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPositiveOwnedReports
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.JoinedCells

open VPVNP.BurstRAM TeamContraction CompactMachine CellMacro.Generator DiagonalTallyCellReports CellSparse
open scoped Classical BigOperators

variable {T w n : ℕ} {gen : Fragment IO} {Prefix : Fin T → Type}
    {pub : Fin T → Arg → Word w} {mem : ∀ u, Prefix u → Memory w}
    {rows : ∀ u a, GeneratedCells gen n (pub u) (mem u a)} {pre : ∀ u, Prefix u}
    (J : JoinedCells pub mem rows pre) (z : J.Private)
    {layout : Fin T → ReportLayout} (ss : ∀ u, List (AssignedCell (layout u)))
    (r : ∀ u, ReportAssignments ((ss u).map AssignedCell.report))

/-- A physical bijection from all actual received owned rows to the joined
cell names, together with the contents supplied at each address. This is
only a comparison of typed directories and literal bits. -/
structure ReportImage where
  /-- Enumerate the cells in each physical report batch. -/
  number : (Σ u : Fin T, Fin (ss u).length) ≃ J.Cell
  directory : ∀ u i, (J.cells (number ⟨u,i⟩)).directory=((ss u).get i).augmented
  privateBits : ∀ u i, List.ofFn (z (number ⟨u,i⟩))=List.ofFn ((ss u).get i).assignment
  external : ∀ u i, (J.cells (number ⟨u,i⟩)).external=((ss u).get i).boundary++
    ((r u).val.get (Fin.cast (assignedRows_length (r u)).symm i)).bits

end RoutingISA.Evaluator.JoinedCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalEnrichedRealization
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Branch Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ProcessorSlots ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube
open RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator VPVNP.BurstRAM ResidueBox ResidueIndex ResiduePins
open scoped BigOperators Classical

universe u

variable {D m start T : ℕ} [NeZero D] {K₀ K : Type} [Field K₀] [Field K] {e : PaidIdentity K D m}
    (cube : FixedCube K₀) (φ : K₀ →+* K) {S : Normalized.SiteSchedule e}
    {shape : ℕ → Shape} {Word₀ : ℕ → Type} [∀ t, Fintype (Word₀ t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w₀ : ℕ → ℕ → ℕ}
    {R r link k axes gridDepth a regs w ec width s copies mult tally pin cd q : ℕ}
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    {C : CommonField e (φ ∘ cube.table) q k s ord} (chart : AdvisedBranch C)
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    (reader : ChosenReader chart (R+1) r mult tally w pin)

local notation "h" => pairedTableParameters (k+1) s
local notation "Raw" => Fin ((h+2)*pin) → Bool
local notation "Idx" => Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin h) (chart.pinRadius (R+1) r)
local notation "codec" => boxPinCodec h reader.rankFits reader.boxFits

variable (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word₀ j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w₀) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2000000

/-- Row-major original team indices of the wired bottom network. -/
noncomputable local instance columnBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable (packet : ∀ hist, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cube.pred cd cube.b cube.h cube.copies (network p fit position free count M bottom installed hist))
    (bank : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth))

local notation "G" => SewnTape.wiring p fit free ((h+2)*pin)
local notation "scalarIDs" => e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "Y" => (chart.gadgets ∘ Sum.inl)
local notation "Paths" => assignedPath (Gadget := scalarIDs) (cs := cube.width) p fit W position free count M bottom installed Y chart.preserves_paid
  Sum.inl hg packet Sum.inr bank
local notation "Terms" => assigned (Gadget := scalarIDs) (cs := cube.width) p fit W position free count M bottom installed Y chart.preserves_paid
  Sum.inl hg packet Sum.inr bank ord

/-- Combine the true numbered expansion and the accepted wired execution on exactly
the same pins, literal data, sorter, public history and private assignments. The
producer of a live column must supply its returning physical path bijections. -/
noncomputable def realizationOfWiredRuns
    (delivered : ∀ (raw : Raw) z, let lane := freeLane hg (gridRoom G Fintype.card_pos) z
      bank raw lane.1 lane.2 = freeBits G raw z)
    (id : TableEntry cube.pred cube.b cube.h cube.copies cube.width → ℕ) (gen : Fragment IO)
    (args : Fin (R+1) → UnitAddresses) (mac : TeamOpcode.Macros w 8)
    (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w) (limit burst : ℕ)
    (modes : ∀ j : Idx, signedContraction (G).slot ((codec).encode j) =
      (if (codec).encode j = (codec).encode reader.star then 1 else 0) +
        ∑ ext, ∏ u, positiveMaskedNativeValue G (signedBody id) mac pub reg args
          ((codec).encode j) limit burst ((k+1)^25) ext u)
    (reject : ∀ (j : Idx) ext, ¬ PositiveExterior G args ((codec).encode j) w ext →
      (∏ u, positiveMaskedNativeValue G (signedBody id) mac pub reg args
        ((codec).encode j) limit burst ((k+1)^25) ext u) = 0)
    (runs : ∀ j : Idx, reader.WiredPinExecution id gen G args mac pub reg limit burst Paths Terms j)
    (bounds : ∀ (raw : Raw) (a : Paths raw), let z := Terms raw a
      Fits (chart.pinRadius (R+1) r) (parameterShift z.exponents) ∧
      (∀ i, z.exponents i < 2^tally) ∧ (∀ g, ∑ u, z.counts u g < 2^mult) ∧ (∀ g, ∑ u, z.counts u g < 2^tally)) :
    reader.Realization (TeamContraction.cutWidth (k+1)+a) link (Wires.innerWidth r regs w ec width)
      (Wires.Edge r regs w ec width) where
  wiring := G
  Path i := Paths ((codec).encode i)
  pathFinite _ := inferInstance
  assigned i := Terms ((codec).encode i)
  expansion i := numbered_expansion (Gadget := scalarIDs) (cs := cube.width) p fit W position free count M bottom installed Y chart.preserves_paid
    Sum.inl hg packet Sum.inr _root_.id bank ord chart.gadgets (fun _ => rfl) (cube.chart_valid φ chart)
    ((codec).encode i) (delivered ((codec).encode i))
  column j := (runs j).column (modes j) (reject j) bounds

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenSiteRealization
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Branch Crossing Cover Shortening Shortening.Adaptive Packing Packing.DeckGrid Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew GridHosts TeamContraction ProcessorSlots TeamScales EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP BorderVNP.Epoch BorderVNP.Epoch.Round
open RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator ResiduePins ResidueIndex ResidueBox
open VPVNP.BurstRAM
open scoped Classical BigOperators
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K K₀ : Type} [Field K] [Field K₀] {paid : PaidIdentity K D m}
    {schedule : SiteSchedule paid} (cube : FixedCube K₀) (φ : K₀ →+* K)
    {extra E deg Q₀ A B j cut : ℕ} (scales : EpochScales schedule (cube.pred+1) extra)
    (b : JointSchedule.{0} scales (E+1) deg Q₀ A B j)
    {R r k link rw ec a s copies T d header Q pinWidth pc char : ℕ}
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {common : CommonField paid (φ ∘ cube.table) char k s ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (R+1) r (b.physical.multBits (k+1)) (b.physical.tally (k+1)) rw pinWidth)
    (plan : SeedPlan schedule (k+1) r d T copies header Q)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 8)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
    (data : SiteData R r 64 32 rw a)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => tileCount (Fintype.card (Cube D)) d
local notation "h" => pairedTableParameters (k+1) s
local notation "pins" => (h+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)
local notation3 (prettyPrint := false) "G₀" => tapeTemplate (r:=r) (R:=R) (link:=link) (regs:=64) (w:=rw)
  (e:=ec) (width:=rw+1) (k:=k) (a:=tail) physical fit pins
local notation3 (prettyPrint := false) "free" => data.enrichedFree physical P (k+1) ec link
local notation3 (prettyPrint := false) "G₁" => wiringWith physical P data pins link (k+1) ec fit

variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (r:=r) (R:=R) (link:=link) (regs:=64) (w:=rw)
      (e:=ec) (width:=rw+1) (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
      physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (r:=r) (R:=R) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k)
      (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate (r:=r) (R:=R) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k)
      (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fintype.card (Cube D)) d order position copies).Tables K) {σ : Type} [Fintype σ] (x : σ → Bool)
    (count : (fan schedule)^T*copies=R+1) (hg : 0 < inputBlockWidth r (k+1) (Fintype.card (Cube D)) d)

local notation3 (prettyPrint := false) "leaf" => plan.frozenLeaf G₀ order position W code sites edges ports table x
local notation3 (prettyPrint := false) "net" => EnrichedTape.network physical fit position free count plan.compiled.machine leaf rfl
local notation3 (prettyPrint := false) "bank" => canonicalBank (G:=G₁) hg (gridRoom G₁ (Fintype.card_pos : 0<tiles))
local notation3 (prettyPrint := false) "codec" => boxPinCodec h reader.rankFits reader.boxFits
local notation "Idx" => Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin h) (chart.pinRadius (R+1) r)
local notation "alphabet" => BorderVNP.Cube.alphabet scales.α (k+1)
local notation "volume" => ((R+1)*exterior ((scales.τ:ℝ)/5) r (k+1) : ℕ)
local notation3 (prettyPrint := false) "Y" => chart.gadgets ∘ Sum.inl
/-- Team numbering of the original algebraic expansion. -/
noncomputable local instance runTeams {j : ℕ} : Fintype (Port (fan schedule) (Fin copies × Unit) j) :=
  Replay.batchFinite (fan schedule) (Fin copies × Unit) j

/-- The expansion uses the chosen frozen verifier, the actual RAM literal and
the canonical substituted bank. On this same site, the two startup modes and
the weighted physical run give the complete residue column. All four numeric
reader conditions follow from the selected seed and the cube packet count. -/
noncomputable def realizationOfDeployedSite
    (length : LengthBudget b cut (k+1)) (room : ReaderTallyInputsAt cube b (k+1))
    (batch : r = stretch b.ρ (k+1)) (candidate : s = stretch b.σ (k+1)) (groups : R = b.physical.teamsPred (k+1))
    (depthEq : d+1 = CoverScale.initialDepth (Cube D) r (k+1)) (time : T = epochs scales.τ (k+1))
    (small : 1+initialMass (D:=D) (k+1) r d copies header ≤ TeamScales.width (k+1) (1/2:ℝ))
    (packet : ∀ q, PacketPlacement (Port (fan schedule) (Fin copies × Unit) T)
      cube.pred alphabet cube.b cube.h cube.copies (net q))
    (packed : ∀ q, (packet q).blocks = BorderVNP.Cube.Physical.blocksFor volume (cube.h*cube.b) (alphabet^(cube.pred+1)))
    (args : Fin (R+1) → UnitAddresses) (mac : TeamOpcode.Macros rw 8)
    (modes : ∀ j : Idx, signedContraction (G₁).slot ((codec).encode j) =
      (if (codec).encode j = (codec).encode reader.star then 1 else 0) +
        ∑ ext, ∏ u, positiveMaskedNativeValue G₁ (signedBody (cube.cubeID paid)) mac data.publicWords data.registers args
          ((codec).encode j) data.limit.val data.burst.val ((k+1)^25) ext u)
    (reject : ∀ (j : Idx) ext, ¬ PositiveExterior G₁ args ((codec).encode j) rw ext →
      (∏ u, positiveMaskedNativeValue G₁ (signedBody (cube.cubeID paid)) mac data.publicWords data.registers args
        ((codec).encode j) data.limit.val data.burst.val ((k+1)^25) ext u)=0)
    (runs : ∀ j : Idx, reader.WiredPinExecution (cube.cubeID paid) SparseExterior.driver G₁ args mac
      data.publicWords data.registers data.limit.val data.burst.val
      (EnrichedTape.assignedPath (cs:=cube.width) physical fit W position free count plan.compiled.machine leaf rfl Y
        chart.preserves_paid Sum.inl hg packet Sum.inr bank)
      (EnrichedTape.assigned (cs:=cube.width) physical fit W position free count plan.compiled.machine leaf rfl Y
        chart.preserves_paid Sum.inl hg packet Sum.inr bank ord) j) :
    reader.Realization (TeamContraction.cutWidth (k+1)+tail) link (Wires.innerWidth r 64 rw ec (rw+1))
      (Wires.Edge r 64 rw ec (rw+1)) := by
  apply EnrichedTape.realizationOfWiredRuns cube φ ord chart reader physical fit W position free count
    plan.compiled.machine leaf rfl hg packet bank (canonical_read (G:=G₁) hg (gridRoom G₁ Fintype.card_pos))
    (cube.cubeID paid) SparseExterior.driver args mac data.publicWords data.registers data.limit.val data.burst.val modes reject runs
  intro raw u
  exact plan.frozen_assigned_reader_bounds physical fit W position code sites edges ports table x free count
    Y chart.preserves_paid Sum.inl hg cube scales b length room batch candidate groups depthEq time small packet
    Sum.inr packed ord raw u chart.degreeSum

local notation3 (prettyPrint := false) "frozenWords" => (plan.execute G₀ order position σ).choose.eval x

/-- The mean packet is the actual selected directory on the prewired rows.
Every later installed literal reads that same row network. The joint history,
substituted pin bank, source ownership and block count are shared. -/
noncomputable def realizationOfFrozenPacketRuns
    (length : LengthBudget b cut (k+1)) (room : ReaderTallyInputsAt cube b (k+1))
    (batch : r = stretch b.ρ (k+1)) (candidate : s = stretch b.σ (k+1)) (groups : R = b.physical.teamsPred (k+1))
    (depthEq : d+1 = CoverScale.initialDepth (Cube D) r (k+1)) (time : T = epochs scales.τ (k+1))
    (small : 1+initialMass (D:=D) (k+1) r d copies header ≤ TeamScales.width (k+1) (1/2:ℝ))
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) scales.α ((scales.τ:ℝ)/5))
    (lit : (G₀).program.length+(TeamContraction.cutWidth (k+1)+tail) = literal scales.α (k+1))
    (hd : 0 < alphabet) (hp : (fieldSewParams G₀ axes d).Valid)
    {cells : ℕ} (number : (Cube D → Deck (depth schedule (d+1) T+1)) ≃ Fin cells) (gap : ℕ)
    (args : Fin (R+1) → UnitAddresses) (mac : TeamOpcode.Macros rw 8) :=
  let physicalPackets := plan.signedPackets count G₀ order position W code sites edges ports table frozenWords (leaf).property
    cube scales.α ((scales.τ:ℝ)/5) calibrated lit hd hp number gap
  plan.realizationOfDeployedSite cube φ scales b ord chart reader physical P fit data W position code sites edges ports
    table x count hp.block length room batch candidate groups depthEq time small (fun q => physicalPackets q)
    (fun q => plan.signedPackets_blocks count G₀ order position W code sites edges ports table frozenWords (leaf).property
      cube scales.α ((scales.τ:ℝ)/5) calibrated lit hd hp number gap q) args mac

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPositiveFinishClaim
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM DiagonalTallyRAM
open scoped BigOperators Classical

variable {reserve axes groups cap T dim width w : ℕ}

/-- Fix all source profile and cube bits, varying only the proposed shared
subtotal bank as the true native contraction does. -/
def withSubtotals (p : (PositiveFields reserve axes groups cap T dim width)) (raw : (Fin (T*dim*width) → Bool)) : (PositiveFields reserve axes groups cap T dim width) := {p with subtotals := raw}

variable (p : (PositiveFields reserve axes groups cap T dim width)) (rows : Fin T → Fin dim → ℕ)
variable (pub : (Fin (T*dim*width) → Bool) → Fin T → Arg → Word w) (mac : (Fin (T*dim*width) → Bool) → Fin T → TeamOpcode.Macros w 8)
variable (state : (Fin (T*dim*width) → Bool) → Fin T → Bank w) (mem : (Fin (T*dim*width) → Bool) → Fin T → Memory w)
variable (input : ∀ raw u, FinishInput u rows width (pub raw u) (mac raw u) (state raw u) (mem raw u)
    (p.withSubtotals raw).tallyWords)
variable (wordFit : width ≤ w) (bounded : ∀ u c, rows u c < 2^width) (sumFit : ∀ c, ∑ u,rows u c < 2^w)

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPositiveReportClaimFiber
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

variable {T w n : ℕ} {layout : Fin T → ReportLayout}

/-- Every count digit and use flag on the original frozen per-team rows,
with arbitrary proposed values. -/
abbrev NativeReports (ss : ∀ u, List (AssignedCell (layout u))) :=
  (u : Fin T) → ReportAssignments ((ss u).map AssignedCell.report)

/-- The one report family realized by the true fixed core's native returns. -/
noncomputable def canonicalReports (ss : ∀ u, List (AssignedCell (layout u)))
    (ok : ∀ u s, s ∈ ss u → s.Passing w n) : NativeReports ss :=
  fun u => (reportChoice_unique (ss u) (ok u)).choose.val.1

end DiagonalTallyCellReports

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction TeamContraction.JointHeader CompactMachine CellMacro.Generator _root_.OAI.Computability.BorderVNP.Cube
open DiagonalTallyCellReports
open scoped BigOperators Classical

variable {axes box lanes selectors symbols T n w reserve groups cap dim width : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {p : PositiveFields reserve axes groups cap T dim width}

/-- Fixed public routing and one original private core, with all its physically
possible report and shared-claim bits. Native arithmetic receipts are required
only after the actual private checker accepts the reports. -/
structure NativeReportCandidate (id : TableEntry axes box lanes selectors symbols → ℕ)
    (gen : Fragment IO) (n w : ℕ) (p : PositiveFields reserve axes groups cap T dim width) where
  /-- The fixed native report layout at each team. -/
  layout : Fin T → ReportLayout
  /-- Original checked cells in native row order. -/
  assigned : ∀ u, List (AssignedCell (layout u))
  core : ∀ u s, s ∈ assigned u → s.Passing w n
  /-- Natural subtotals counted by the present physical owners. -/
  rows : Fin T → Fin dim → ℕ
  /-- The genuine positive machine at the proposed report and claim. -/
  team : NativeReports assigned → (Fin (T*dim*width) → Bool) → Fin T → PositiveTeam id gen n w
  /-- The actual global cell enumeration at those native prefixes. -/
  joined : ∀ r raw (a : (u : Fin T) → (team r raw u).Prefix),
    JoinedCells (fun u => (team r raw u).pub) (fun u => (team r raw u).postMemory) (fun u => (team r raw u).generated) a
  /-- Each team’s native preparation and the physical private choices. -/
  candidate : ∀ r raw, PositiveAssignment (team r raw) (joined r raw)
  /-- The genuine input bits at all the addressed private cells. -/
  image : ∀ r raw, (joined r raw (candidate r raw).1).ReportImage (candidate r raw).2 assigned r
  /-- Native selected operands at the accepted report bytes and arbitrary claim. -/
  input : ∀ raw u, let r := canonicalReports assigned core
    let S := team r raw u
    let a := (candidate r raw).1 u
    let mac := install gen n S.routines
    PositiveFields.FinishInput u rows width S.pub mac (cellBank S.pub mac a.2.val.2.1 a.2.val.2.2) a.2.val.2.2
      (p.withSubtotals raw).tallyWords
  widthFit : width ≤ w
  rowFit : ∀ u c, rows u c < 2^width
  sumFit : ∀ c, ∑ u,rows u c < 2^w

namespace NativeReportCandidate

variable (X : NativeReportCandidate id gen n w p)

end NativeReportCandidate
end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPositiveCoreReports
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction TeamContraction.JointHeader CompactMachine CellMacro.Generator _root_.OAI.Computability.BorderVNP.Cube
open DiagonalTallyCellReports
open scoped BigOperators Classical

variable {axes box lanes selectors symbols T n w reserve groups cap dim width : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {p : PositiveFields reserve axes groups cap T dim width}

/-- Real preparation states and private input vectors of an arbitrary original
candidate, prior to checking the source's native guards. -/
structure UncheckedCandidate (id : TableEntry axes box lanes selectors symbols → ℕ)
    (gen : Fragment IO) (n w : ℕ) (T dim width : ℕ) where
  /-- Report layout at each current owner. -/
  layout : Fin T → ReportLayout
  /-- Physical cell directories and original raw input bits in report order. -/
  assigned : ∀ u, List (AssignedCell (layout u))
  /-- Native positive team at the proposed fields. -/
  team : NativeReports assigned → (Fin (T*dim*width) → Bool) → Fin T → PositiveTeam id gen n w
  /-- Native directories grouped under their real owners. -/
  joined : ∀ r raw (a : (u : Fin T) → (team r raw u).Prefix),
    JoinedCells (fun u => (team r raw u).pub) (fun u => (team r raw u).postMemory) (fun u => (team r raw u).generated) a
  /-- Actual pre-dispatch register state, full RAM and all original private bits. -/
  candidate : ∀ r raw, PositiveAssignment (team r raw) (joined r raw)
  /-- Addressed native reports read by every owned cell at every proposed field. -/
  image : ∀ r raw, (joined r raw (candidate r raw).1).ReportImage (candidate r raw).2 assigned r

namespace UncheckedCandidate

variable (X : UncheckedCandidate id gen n w T dim width)

/-- Data obtained from a successful original guard. The arithmetic allocator
starts only on its native report image. Its receipt comes from the genuine
selected-ID program on that post-builder state. -/
structure Completion (X : UncheckedCandidate id gen n w T dim width) (p : PositiveFields reserve axes groups cap T dim width) where
  core : ∀ u s, s ∈ X.assigned u → s.Passing w n
  /-- The original physical owners' parameter and scalar counts. -/
  rows : Fin T → Fin dim → ℕ
  /-- Selected native operands of the same guarded original source. -/
  input : ∀ raw u, let r := canonicalReports X.assigned core
    let S := X.team r raw u
    let a := (X.candidate r raw).1 u
    let mac := install gen n S.routines
    PositiveFields.FinishInput u rows width S.pub mac (cellBank S.pub mac a.2.val.2.1 a.2.val.2.2) a.2.val.2.2
      (p.withSubtotals raw).tallyWords
  widthFit : width ≤ w
  rowFit : ∀ u c, rows u c < 2^width
  sumFit : ∀ c, ∑ u,rows u c < 2^w

end UncheckedCandidate
end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalAssignedNativeCompletion
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance completionBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type}
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

open TeamScales Branch ResidueBox ResidueIndex BorderVNP.Cube.Physical Epoch.Round
attribute [local instance] portFintype

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator
open TeamContraction.JointHeader DiagonalTallyCellReports

variable {F₀ : Type*} [Field F₀] (cube : FixedCube F₀)
    {extra E₀ d Q A B j : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{u} scales (E₀+1) d Q A B j)
    (room : ReaderTallyInputsAt cube b (k+1))
    (batchEq : r = stretch b.ρ (k+1)) (candidateEq : s = stretch b.σ (k+1))
    (teamsEq : R = b.physical.teamsPred (k+1)) (cubeEq : cn = cube.pred)
    (alphabetEq : cd = BorderVNP.Cube.alphabet scales.α (k+1))
    (fields : Epoch.Round.RecordData bottom.val.pack.layout) {B₀ : ℕ}
    (cover : (CoverScale.sites (Epoch.Cube D) start : ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+B₀ ≤ TeamScales.width (k+1) (1/2:ℝ)) (seedCap : PhysicalEpochs.SiteCap bottom.val.route fields true B₀)
    (time : T ≤ epochs scales.τ (k+1))
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (i : Pin)
    (u : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i)
    (occupied : ℝ) (occupied_le : occupied ≤ ((R+1)*exterior ((scales.τ:ℝ)/5) r (k+1):ℕ))
    (packed : (packet u.1).blocks = blocksFor occupied (cube.h*cube.b) (cd^(cn+1)))
    {U : ℕ} (scalar : Gadget ≃ Fin U)
    {reserve groups capacity : ℕ} {id : TableEntry cn cb ch cK cs → ℕ} {gen : Fragment IO}
    (X : UncheckedCandidate id gen (k+1) (b.physical.word (k+1)) (R+1) (parameterCount (2*(k+1)) k s+U)
      (b.physical.tally (k+1)))
    (header : PositiveFields reserve cn groups capacity (R+1) (parameterCount (2*(k+1)) k s+U)
      (b.physical.tally (k+1)))

local notation3 (prettyPrint := false) "sourceRows" => nativeRow p fit W position free count M bottom installed
  y hy pos hg packet cubePos bank ord scalar i u

variable
    (passing : ∀ t c, c ∈ X.assigned t → c.Passing (b.physical.word (k+1)) (k+1))
    (finish : ∀ raw t, let reports := canonicalReports X.assigned passing
      let S₀ := X.team reports raw t
      let a₀ := (X.candidate reports raw).1 t
      let mac := install gen (k+1) S₀.routines
      PositiveFields.FinishInput t (nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i u) (b.physical.tally (k+1)) S₀.pub mac
        (cellBank S₀.pub mac a₀.2.val.2.1 a₀.2.val.2.2) a₀.2.val.2.2 (header.withSubtotals raw).tallyWords)

include room batchEq candidateEq teamsEq cubeEq alphabetEq fields cover small seedCap time occupied_le packed passing finish

/-- Complete the physical report and subtotal tests on an actual term of (11.2).
The row at each team counts the occurrences it received on this term. Both the
row and its all-team sum fit the machine word on the selected schedule. -/
noncomputable def nativeCompletion :
    X.Completion header := by
  have bounds := native_reader_bounds p fit W position free count M bottom installed y hy pos hg packet cubePos bank cube
    scales b room batchEq candidateEq teamsEq cubeEq alphabetEq fields cover small seedCap time ord i u occupied occupied_le packed scalar 0
  have same : b.physical.tally (k+1) = b.physical.word (k+1) :=
    (b.sizes (Nat.succ_pos k)).2.2.2.1.trans (b.sizes (Nat.succ_pos k)).2.2.1.symm
  refine ⟨passing,sourceRows,finish,same.le,bounds.2.1,?_⟩
  exact same ▸ bounds.2.2.1

open TeamContraction.ProcessorSlots

variable (reports : NativeReports X.assigned) (raw : Fin ((R+1)*(parameterCount (2*(k+1)) k s+U)*b.physical.tally (k+1)) → Bool)

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end


