-- Prove2me | Definitions.hex_cf.hex_39.Def_SscTourReach
-- name    : SscTourReach
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:39:34.481162+00:00
-- url     : https://prove2.me/theorems/cf39122a-45da-5fe7-9600-6fbe0f257fe0
-- title:
--   Exact-length reachability
-- statement:
--   Compute reachability on a binary adjacency matrix and bound the number of successors by the degree raised to the path length.

import Definitions.hex_fd.hex_3d.Def_SscHamExternal
import Definitions.hex_7c.hex_de.Def_SscTourWalk

namespace Ssc.TourReach

open D1 WordCode WordFunction SetMask TapeTask HamWordFlood TourWalk

def out {n : ℕ} (E : Arcs n) (a : Fin n) := Finset.univ.filter (fun b=>(a,b)∈E)
def verticesAt {n : ℕ} (E : Arcs n) (a : Fin n) : ℕ→Finset (Fin n)
  | 0 => {a}
  | k+1 => (verticesAt E a k).biUnion (out E)

theorem iffWalk {n : ℕ} (E : Arcs n) (a b : Fin n) (k : ℕ) :
    b∈verticesAt E a k ↔ Reaches (fun x y=>(x,y)∈E) k a b := by
  induction k generalizing b with
  | zero =>
    simp only [verticesAt,Finset.mem_singleton]
    constructor
    · rintro rfl; exact TourWalk.zero _ _
    · rintro ⟨w,eq,eq',_⟩;exact eq'.symm.trans eq
  | succ k ih =>
    simp only [verticesAt,Finset.mem_biUnion,out,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨c,hc,cb⟩
      exact TourWalk.join ((ih c).1 hc) (TourWalk.one cb)
    · rintro ⟨w,fst,last,steps⟩
      exact ⟨w k,(ih _).2 ⟨w,fst,rfl,fun i hi=>steps _ (by omega)⟩,last ▸ steps k (by omega)⟩

theorem count {n Δ : ℕ} (E : Arcs n) (degree : ∀a,(out E a).card≤Δ) (a : Fin n) (k : ℕ) :
    (verticesAt E a k).card≤Δ^k := by
  induction k with
  | zero => simp [verticesAt]
  | succ k ih =>
    calc
      _ ≤ ∑ b∈verticesAt E a k,(out E b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b∈verticesAt E a k,Δ := Finset.sum_le_sum (fun b _=>degree b)
      _ = (verticesAt E a k).card*Δ := by simp
      _ ≤ _ := by rw [pow_succ];exact Nat.mul_le_mul_right _ ih

def word {n : ℕ} (E : Arcs n) := write (HamExternal.labels E)
def isArc (n : ℕ) (data : List Bool) (a b : ℕ) := atBit data (a*n+b)

theorem arc {n : ℕ} (E : Arcs n) (a b : Fin n) : isArc n (word E) a.val b.val=decide ((a,b)∈E) := by
  let i := finProdFinEquiv (a,b)
  have index : a.val*n+b.val=i.val := by change a.val*n+b.val=b.val+n*a.val;ac_rfl
  unfold isArc word
  rw [index]
  rw [written]
  apply Bool.eq_iff_iff.mpr
  simp [HamExternal.labels,i]

def step (n : ℕ) (data prev : List Bool) := make n (fun y=>
  decide (0<tally n (fun x=>atBit prev x && isArc n data x y)))
def args (n : ℕ) (data : List Bool) (a r : ℕ) : Store 4 := Fin.cons (natWord r) (threeWords (natWord n) data (natWord a))
def stage (s : Store 6) := step (s 3).length (s 4) (s 1)
def state (s : Store 4) := WordFold.run stage s (initialSet (s 1).length (s 3).length) (s 0).length (s 1).length
def reachable (n : ℕ) (data : List Bool) (a b r : ℕ) := atBit (state (args n data a r)) b

variable {b : ℕ} {n a c r : Store b→ℕ} {v : Store b→List Bool}
def arcCode (N : Number n) (V : Routine v) (A : Number a) (C : Number c) : Truth (fun s=>isArc (n s) (v s) (a s) (c s)) :=
  get V (plus (times A N) C)
noncomputable def nextCode (N : Number n) (V : Routine v) {prev : Store b→List Bool} (P : Routine prev) :
    Routine (fun s=>step (n s) (v s) (prev s)) := by
  let y := headIndex b
  let x := headIndex (b+1)
  let arc_ := arcCode (lift (lift N)) (lift (lift V)) x (lift y)
  apply (tab (any (conj (get (lift (lift P)) x) arc_) (lift N)) N).convert
  intro s;simp only [step,Fin.cons_zero,Fin.tail_cons,lengthNat]
noncomputable def routine : Routine state :=
  let n := size (argument (1:Fin 4))
  WordFold.routine (nextCode (size (argument (3:Fin 6))) (argument 4) (argument 1))
    (initialCode n (size (argument 3))) (size (argument 0)) n
noncomputable def code (N : Number n) (V : Routine v) (A : Number a) (C : Number c) (R : Number r) :
    Truth (fun s=>reachable (n s) (v s) (a s) (c s) (r s)) :=
  get (compose routine (Fin.cases R (Fin.cases N (Fin.cases V (Fin.cases A (fun j=>Fin.elim0 j)))))) C

theorem next {n : ℕ} (E : Arcs n) (S : Finset (Fin n)) :
    step n (word E) (write S)=write (S.biUnion (out E)) := by
  apply same
  intro y
  apply Bool.eq_iff_iff.mpr
  simp only [step,decide_eq_true_eq,tallyPos,Bool.and_eq_true,written,arc,Finset.mem_biUnion,out,
    Finset.mem_filter,Finset.mem_univ,true_and]

theorem correct {n : ℕ} (E : Arcs n) (a b : Fin n) (r : ℕ) :
    reachable n (word E) a.val b.val r=true ↔ Reaches (fun x y=>(x,y)∈E) r a b := by
  let s := args n (word E) a.val r
  let path (i : ℕ) := write (verticesAt E a i)
  have vals : state s=path r := by
    have fst : initialSet n a.val=path 0 := by apply same;intro j;simp only [verticesAt,Finset.mem_singleton,Fin.val_inj]
    have trace := WordFold.trace stage s path r n
      (fun i _=>by change step (natWord n).length (word E) (path i)=_;rw [lengthNat];exact next E _)
      (fun i _=>by simp [path,write])
    change WordFold.run stage s (initialSet (natWord n).length (natWord a.val).length) (natWord r).length (natWord n).length=_
    rw [lengthNat,lengthNat,lengthNat,fst];exact trace
  change atBit (state s) b.val=true ↔ _
  rw [vals,written,decide_eq_true_eq,iffWalk]

end Ssc.TourReach


