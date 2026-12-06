-- Prove2me | Definitions.hex_e8.hex_ee.Def_SscPacketTerm
-- name    : SscPacketTerm
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:06:54.851434+00:00
-- url     : https://prove2.me/theorems/e8ee2a69-cfcf-536c-9831-8ecbf88c2e83
-- title:
--   Single packet term
-- statement:
--   The compiled row operation updates the target and product registers.

import Definitions.hex_51.hex_96.Def_SscPacketDigit
import Definitions.hex_79.hex_6c.Def_SscPacketRowRun
import Definitions.hex_aa.hex_c9.Def_SscChunkChoice

namespace Ssc.D1.PacketTerm

open WordCode WordCode.Block WordCode.Resources WordRing WordPlan CoefficientProgram

def core (v : ℕ) : Fin (v+32) ↪ Fin ((v+32)+24) := Fin.castAddEmb 24
def aux (v : ℕ) : Fin 24 ↪ Fin ((v+32)+24) := Fin.natAddEmb (v+32)
def pub (v : ℕ) := (publicPort v).trans (core v)

@[simp] theorem cc {v} {i j : Fin (v+32)} : core v i=core v j ↔ i=j := (core v).injective.eq_iff
@[simp] theorem aa {v} {i j : Fin 24} : aux v i=aux v j ↔ i=j := (aux v).injective.eq_iff
@[simp] theorem ca {v} (j : Fin (v+32)) (i : Fin 24) : core v j≠aux v i := by
  intro h; have a := congrArg Fin.val h; change j.val=v+32+i.val at a; have := j.isLt; omega
@[simp] theorem ac {v} (i : Fin 24) (j : Fin (v+32)) : aux v i≠core v j := (ca j i).symm

@[simp] theorem pubEq {v} {i j : Reg} : pub v i=pub v j ↔ i=j := (pub v).injective.eq_iff
@[simp] theorem pubAux {v} (i j : Reg) : pub v i≠aux v j := ca _ _
@[simp] theorem auxPub {v} (i j : Reg) : aux v i≠pub v j := (pubAux j i).symm

theorem copyValue {N} (dst src : Fin N) (s : Store N) : (assign dst src).proc.result s dst=s src := by simp [assign]

theorem projected {n N} (e : Fin n ↪ Fin N) (b : Block n) (s : Store N) :
    (Allocation.place e b).proc.result s ∘ e=b.proc.result (s ∘ e) := by
  funext j; exact Allocation.atPort e s (b.proc.result (s ∘ e)) j

theorem sideSame {v} (b : Block (v+32)) (s : Store ((v+32)+24)) (j : Fin 24) :
    (Allocation.place (core v) b).proc.result s (aux v j)=s (aux v j) :=
  Allocation.away (core v) s (b.proc.result (s ∘ core v)) (aux v j) (by simp)

theorem coreSame {v} (b : Block 24) (s : Store ((v+32)+24)) (j : Fin (v+32)) :
    (Allocation.place (aux v) b).proc.result s (core v j)=s (core v j) :=
  Allocation.away (aux v) s (b.proc.result (s ∘ aux v)) (core v j) (by simp)

def loadChoice (v : ℕ) : Block ((v+32)+24) := seq (Allocation.place (aux v) PacketDigit.program) (assign (pub v 9) (aux v 16))
def row {v} (K : Kernel v) := Allocation.place (core v) (PacketRowMachine.program K)
def product {v} (K : Kernel v) : Block ((v+32)+24) := seq (assign (pub v 19) (aux v 3))
  (seq (Allocation.place (core v) (call K (.ring .mul 19 19 12))) (assign (aux v 3) (pub v 19)))
def factor {v} (K : Kernel v) (ok : Bool) : Block ((v+32)+24) := if ok then product K else assign (aux v 3) (pub v 3)
def scale {v} (K : Kernel v) := WordArithmetic.select (aux v 13) (factor K)
def program {v} (K : Kernel v) := seq (loadChoice v) (seq (row K) (scale K))

theorem stable {v} (K : Kernel v) : Stable (program K) := by
  have p : Stable (product K) := growth_seq (assign_stable _ _) (growth_seq (Allocation.growth _ (KernelIterations.ringStable K .mul 19 19 12)) (assign_stable _ _))
  have f (b : Bool) : Stable (factor K b) := by cases b <;> first | exact assign_stable _ _ | exact p
  exact growth_seq (growth_seq (Allocation.growth _ PacketDigit.stable) (assign_stable _ _))
    (growth_seq (Allocation.growth _ (PacketRowMachine.stable K)) (WordArithmetic.selectGrowth _ _ f))

theorem polynomial {v} (K : Kernel v) : Poly (program K) := by
  have p : Poly (product K) := poly_seq (assign_poly _ _) (poly_seq (Allocation.polynomial _ (callPoly K (.ring .mul 19 19 12))) (assign_poly _ _))
  have f (b : Bool) : Poly (factor K b) := by cases b <;> first | exact assign_poly _ _ | exact p
  exact poly_seq (poly_seq (Allocation.polynomial _ PacketDigit.polynomial) (assign_poly _ _))
    (poly_seq (Allocation.polynomial _ (PacketRowMachine.polynomial K)) (WordArithmetic.selectPoly _ _ f))

theorem lowerSize (xs : List ℕ) (j : ℕ) : (TargetDebit.lower xs j).1.length=xs.length := by
  induction xs generalizing j with
  | nil => rfl
  | cons a xs ih => cases j <;> simp [TargetDebit.lower,ih]

theorem outside (xs : List ℕ) (j : ℕ) (h : xs.length≤j) : TargetDebit.lower xs j=(xs,false) := by
  induction xs generalizing j with
  | nil => rfl
  | cons a xs ih =>
    cases j with
    | zero => simp at h
    | succ j => simpa only [TargetDebit.lower,ih j (by simpa using h)]

theorem lowerList {m} (t : Fin m→ℕ) (i : Fin m) :
    TargetDebit.lower (List.ofFn t) i.val =
      (List.ofFn (fun j=>if j=i then t j-1 else t j),decide (0<t i)) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [List.ofFn_succ,TargetDebit.lower]
    · rw [List.ofFn_succ,show (Fin.succ j).val=j.val+1 from rfl,TargetDebit.lower,ih (fun k=>t k.succ) j,List.ofFn_succ]
      simp [Ne.symm (Fin.succ_ne_zero j)]

theorem choiceBound (xs : List ℕ) (n : ℕ) : PacketDigit.termIndex xs n≤xs.length := by
  cases n with
  | zero => simp [PacketDigit.termIndex,PacketDigit.pay]
  | succ j => by_cases hj : j<xs.length
              · unfold PacketDigit.termIndex; split <;> omega
              · simp [PacketDigit.termIndex,PacketDigit.pay,outside xs j (by omega)]

def pick (m n : ℕ) : Option (Fin m) := if h : 0<n ∧ n≤m then some ⟨n-1,by omega⟩ else none

theorem pickValue {m n} (hn : n≤m) : PacketRowMachine.choice (pick m n)=n := by
  cases n <;> simp_all [pick,PacketRowMachine.choice]

/-- A packet header persists while each row consumes one digit and updates the target. -/
structure Frame {v w m A} (K : Kernel v) (params : Store v) (ops : RingCode A) (codec : TapeCodec A)
    (one : A) (bits : List Bool) (s : Store ((v+32)+24)) : Prop where
  config : Agrees K.settings (s ∘ core v ∘ internal v) params
  args : s (pub v 1)=bits
  width : (s (pub v 2)).length=w
  zero : s (pub v 3)=codec.write ops.zero
  unit : s (pub v 8)=codec.write one
  modes : (s (pub v 10)).length=m

def update {m A} (ops : RingCode A) (one : A) (bits : List Bool) (state : List ℕ×A) (x : PacketRow A m × List Bool) : List ℕ×A :=
  let n := min (m+1) (bitsValue x.2)
  let paid := PacketDigit.pay state.1 n
  let i := pick m (PacketDigit.termIndex state.1 n)
  (paid.1,if paid.2 then ops.mul state.2 (PacketRowMachine.component (ops.readRow one bits x.1) i) else ops.zero)

theorem updateLength {m A} (ops : RingCode A) (one : A) (bits : List Bool) (s : List ℕ×A) (x : PacketRow A m × List Bool) :
    (update ops one bits s x).1.length=s.1.length := by
  let n := min (m+1) (bitsValue x.2)
  change (PacketDigit.pay s.1 n).1.length=s.1.length
  cases n with
  | zero => rfl
  | succ j => exact lowerSize _ _

theorem protectedAux {v} (K : Kernel v) (j : Fin 24)
    (hd : j∉PacketDigit.program.writes) (hz : j≠3) : aux v j∉(program K).writes := by
  simp [program,loadChoice,row,scale,factor,product,WordArithmetic.select,skip,seq,assign,branch,
    Allocation.place,Finset.mem_map,hd,hz,pub]

end Ssc.D1.PacketTerm


