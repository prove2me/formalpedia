-- Prove2me | Definitions.hex_2b.hex_80.Def_CutRankSched_Impl_Spec
-- name    : CutRankSched_Impl_Spec
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T15:23:13.069975+00:00
-- url     : https://prove2.me/theorems/2b803695-47e3-579e-a077-bcc0a35f3889
-- title:
--   List-level specification of the cut-rank DP machine (parsing, state lists, radix keys, stack VM)
-- statement:
--   List-level specification of the machine realization of Algorithm 1 (the cut-rank DP of Theorem 5.2).
--
--   1. **Parsing.** `datOf` decodes the compacted input word $\mathrm{compact}(E,w)$ into the data $(m, L, h, A, R)$: the number of qubits $m$, the budget $L$ (only when the flag $h$ says that $L$ is short), and the Boolean $n\times n$ matrices $A_{ij}=[A_{ij}=1]$ (anticommutation, computed from the $x$/$z$ rows) and $R_{ij}=[\{i,j\}\in E(X^\circ)]$ (residual conflicts). The trivial guards of Algorithm 1 are `trivYes` ($n=0$ or $n\le L$) and `trivNo` ($mL<n$).
--
--   2. **States as lists.** A DP state $(U_1\supseteq\cdots\supseteq U_L,\ \ell)$ is represented by the list of the $L$ subspaces, each given by the sorted duplicate-free list of all its vectors in $\mathbb F_2^n$, and the list of frontier labels. On this representation, `legalR` is the legality test (10)+(5), `nextR` the flag update (11) with the introduce/forget rule, `succR` the list of all successors of a state, `initR` the initial state, and `stepsTo` the set of layers leading from one state to another.
--
--   3. **Sorting keys.** `ser` is a prefix-free binary serialization of a state, `keyBit j` its $j$-th bit; `rpass`/`rsort` is the stable least-significant-digit radix sort on these bits and `dedupAdj` removes adjacent duplicates.
--
--   4. **Stack VM.** `Prog`/`Exec` is a small virtual machine (a context value plus three stacks of values) whose primitives are polynomial-time maps; it is compiled to four-stack Groundwork programs.
--
--   5. **Abstraction.** `srOf` maps a mathematical DP state to its list representation; `RepD` says that parsed data represent an instance.
--
--   **Formalization Note** All iteration counts are list lengths (or capped by them), so that every function is polynomial-time in the length of its arguments. Namespace `CutRankSched.Impl`.
-- source:
--   Zhao–Chen–Li–Kong–Peng–Yu–Yue, Cut-Rank Dynamic Programming for Fixed-Event Hardware-Constrained Pauli-Rotation Scheduling, Algorithm 1 (p.10), Theorem 5.2 and its proof (pp.10–11)

import Mathlib
import Definitions.hex_6d.hex_2b.Def_CutRankSched_dpSet
import Definitions.hex_09.hex_06.Def_CutRankSched_Feasible
import Definitions.hex_16.hex_a8.Def_CutRankSched_encSchedule
import Definitions.hex_23.hex_15.Def_CutRankSched_encInstance
import Definitions.hex_a0.hex_1f.Def_CutRankSched_cutRank
import Definitions.hex_d6.hex_2a.Def_CutRankSched_width
import Definitions.hex_e7.hex_ef.Def_CutRankSched_Instance_Valid
import Definitions.hex_2c.hex_30.Def_CutRankSched_stateOf
import Definitions.hex_71.hex_f5.Def_CutRankSched_LegalPrefix
import Definitions.hex_1c.hex_9a.Def_CutRankSched_Algorithm1Accepts
import Definitions.hex_a2.hex_4c.Def_CutRankSched_IsSchedule
import Definitions.hex_bc.hex_a8.Def_ToTuring_PolyT
import Definitions.hex_2d.hex_dc.Def_ToTuring_TM_Ops
import Definitions.hex_a3.hex_df.Def_CutRankSched_Impl_Base
section
set_option autoImplicit false
namespace CutRankSched.Impl
open CutRankSched OAI.Algorithms.SubexponentialSAT
def unframe : List Bool → List Bool × List Bool
  | true :: b :: r => ((b :: (unframe r).1), (unframe r).2)
  | false :: r => ([], r)
  | _ => ([], [])
def unframeListF : ℕ → List Bool → List (List Bool)
  | 0, _ => []
  | f + 1, true :: r => (unframe r).1 :: unframeListF f (unframe r).2
  | _ + 1, _ => []
def unframeList (w : List Bool) : List (List Bool) := unframeListF w.length w
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: r => (if b then 1 else 0) + 2 * bitsVal r
def unaryVal (w : List Bool) : ℕ := (w.takeWhile id).length
def mget (M : List (List Bool)) (i j : ℕ) : Bool := (M.getD i []).getD j false
abbrev Dat := ℕ × ℕ × Bool × List (List Bool) × List (List Bool)
def Dat.m (d : Dat) : ℕ := d.1
def Dat.L (d : Dat) : ℕ := d.2.1
def Dat.hi (d : Dat) : Bool := d.2.2.1
def Dat.Amat (d : Dat) : List (List Bool) := d.2.2.2.1
def Dat.Rmat (d : Dat) : List (List Bool) := d.2.2.2.2
def Dat.n (d : Dat) : ℕ := d.Amat.length
def Dat.Lc (d : Dat) : ℕ := min d.L (d.n + 1)
def anti (xi zi xj zj : List Bool) : Bool :=
  ((List.zipWith (· && ·) xi zj ++ List.zipWith (· && ·) zi xj).count true) % 2 == 1
def meets (ti tj : List Bool) : Bool := (List.zipWith (· && ·) ti tj).any id
def datOf (w : List Bool) : Dat :=
  let hi := w.headD false
  let p := unframe w.tail
  let ws := unframeList p.2
  let m := unaryVal (ws.getD 0 [])
  let n := unaryVal (ws.getD 1 [])
  let xs := unframeList (ws.getD 3 [])
  let zs := unframeList (ws.getD 4 [])
  let ts := unframeList (ws.getD 6 [])
  let Amat := (List.range n).map fun i => (List.range n).map fun j =>
    anti (xs.getD i []) (zs.getD i []) (xs.getD j []) (zs.getD j [])
  let Rmat := (List.range n).map fun i => (List.range n).map fun j =>
    (i != j) && meets (ts.getD i []) (ts.getD j []) && !(mget Amat i j)
  (m, if hi then 0 else bitsVal p.1, hi, Amat, Rmat)
def trivYes (d : Dat) : Bool := d.hi || d.n == 0 || decide (d.n ≤ d.Lc)
def trivNo (d : Dat) : Bool := decide (d.m * d.L < d.n)
abbrev Vec := List Bool
def frontB (d : Dat) (k j : ℕ) : Bool :=
  decide (j < k) && (List.range d.n).any fun h => decide (k ≤ h) && mget d.Rmat j h
def sigV (d : Dat) (k j : ℕ) : Vec := (List.range d.n).map fun c => decide (k ≤ c) && mget d.Amat j c
def projV (k : ℕ) (v : Vec) : Vec := (List.range v.length).map fun c => decide (c ≠ k) && v.getD c false
def addV (v w : Vec) : Vec := List.zipWith xor v w
def canon (l : List Vec) : List Vec := l.dedup.insertionSort (· ≤ ·)
abbrev SR := List (List Vec) × List (Option ℕ)
def legalR (d : Dat) (k : ℕ) (sr : SR) (t : ℕ) : Bool :=
  (sr.1.getD t []).all (fun v => !(v.getD k false)) &&
    (List.range (min k d.n)).all fun j => !(frontB d k j && mget d.Rmat j k) || (sr.2.getD j none != some t)
def nextR (d : Dat) (k : ℕ) (sr : SR) (t : ℕ) : SR :=
  ((List.range sr.1.length).map fun s =>
      let U := (sr.1.getD s []).map (projV k)
      canon (U ++ if s ≤ t then U.map (addV (sigV d (k + 1) k)) else []),
    (List.range d.n).map fun j =>
      if frontB d (k + 1) j then (if j = k then some t else sr.2.getD j none) else none)
def initR (d : Dat) : SR := (List.replicate d.Lc [List.replicate d.n false], List.replicate d.n none)
def succR (d : Dat) (k : ℕ) (sr : SR) : List SR :=
  (List.range d.Lc).filterMap fun t => if legalR d k sr t then some (nextR d k sr t) else none
def stepsTo (d : Dat) (k : ℕ) (x y : SR) : List ℕ :=
  (List.range d.Lc).filter fun t => legalR d k x t && decide (nextR d k x t = y)
def serB (b : Bool) : List Bool := [true, b]
def serL {α : Type} (f : α → List Bool) (l : List α) : List Bool :=
  l.flatMap (fun a => [false, true] ++ f a) ++ [false, false]
def serO {α : Type} (f : α → List Bool) : Option α → List Bool
  | none => [false, false]
  | some a => [false, true] ++ f a
def serN (k : ℕ) : List Bool := serL serB k.bits
def ser (sr : SR) : List Bool := serL (serL (serL serB)) sr.1 ++ serL (serO serN) sr.2
def keyBit (j : ℕ) (sr : SR) : Bool := (ser sr).getD j false
def encSchedL (l : List ℕ) : List Bool := Encoding.encodeList SqrtLogSpace.countWord l
def vecOf {n : ℕ} (v : Fin n → ZMod 2) : Vec := (List.finRange n).map fun c => decide (v c = 1)
noncomputable def subOf {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2)) : List Vec := by
  classical
  exact canon ((Finset.univ.filter (· ∈ U)).toList.map vecOf)
noncomputable def srOf {I : Instance} {L : ℕ} (st : State I L) : SR :=
  ((List.finRange L).map fun s => subOf (st.1 s), (List.finRange I.n).map fun j => (st.2 j).map Fin.val)
def RepD (I : Instance) (L : ℕ) (d : Dat) : Prop :=
  d.n = I.n ∧ d.m = I.m ∧ d.L = L ∧ d.hi = false ∧ L ≤ I.n ∧
    (∀ i j : Fin I.n, (mget d.Amat i j = true ↔ A I i j = 1)) ∧
    (∀ i j : Fin I.n, (mget d.Rmat i j = true ↔ Residual I i j)) ∧
    d.Rmat.length = I.n
end CutRankSched.Impl
end

section
set_option autoImplicit false
namespace CutRankSched.Impl
def rpass (j : ℕ) (l : List SR) : List SR :=
  l.filter (fun x => !keyBit j x) ++ l.filter (fun x => keyBit j x)
def rsort : ℕ → List SR → List SR
  | 0, l => l
  | j + 1, l => rsort j (rpass j l)
def dedupAdj (l : List SR) : List SR := l.destutter (· ≠ ·)
def keyLen (l : List SR) : ℕ := (l.map fun x => (ser x).length).foldr max 0
end CutRankSched.Impl
end

section
set_option autoImplicit false
namespace CutRankSched.Impl.VM
open Groundwork Groundwork.TM
inductive Slot | A | B | M
  deriving DecidableEq
structure Cfg (C W : Type) where
  ctx : C
  A : List W
  B : List W
  M : List W
variable {C W : Type}
def Cfg.get (c : Cfg C W) : Slot → List W
  | .A => c.A
  | .B => c.B
  | .M => c.M
def Cfg.set (c : Cfg C W) : Slot → List W → Cfg C W
  | .A, l => { c with A := l }
  | .B, l => { c with B := l }
  | .M, l => { c with M := l }
inductive Prog (C W : Type) [Enc C] [Enc W] : Type where
  | upd (f : C → C) (hf : PolyT f)
  | pop (X : Slot) (g : C × W → C) (hg : PolyT g)
  | push (X : Slot) (h : C → C × W) (hh : PolyT h)
  | seq (p q : Prog C W)
  | ite (b : C → Bool) (hb : PolyT b) (p q : Prog C W)
  | loop (b : C → Bool) (hb : PolyT b) (body : Prog C W)
inductive Exec [Enc C] [Enc W] (R : ℕ) : Prog C W → Cfg C W → ℕ → Cfg C W → Prop
  | upd {f : C → C} {hf : PolyT f} {c : Cfg C W} :
      len c.ctx ≤ R → Exec R (.upd f hf) c 1 { c with ctx := f c.ctx }
  | pop {X : Slot} {g : C × W → C} {hg : PolyT g} {c : Cfg C W} {w : W} {rest : List W} :
      c.get X = w :: rest → len c.ctx ≤ R → len w ≤ R →
      Exec R (.pop X g hg) c 1 { c.set X rest with ctx := g (c.ctx, w) }
  | push {X : Slot} {h : C → C × W} {hh : PolyT h} {c : Cfg C W} :
      len c.ctx ≤ R →
      Exec R (.push X h hh) c 1 { c.set X ((h c.ctx).2 :: c.get X) with ctx := (h c.ctx).1 }
  | seq {p q : Prog C W} {c c' c'' : Cfg C W} {n m : ℕ} :
      Exec R p c n c' → Exec R q c' m c'' → Exec R (.seq p q) c (n + m) c''
  | iteT {b : C → Bool} {hb : PolyT b} {p q : Prog C W} {c c' : Cfg C W} {n : ℕ} :
      len c.ctx ≤ R → b c.ctx = true → Exec R p c n c' → Exec R (.ite b hb p q) c (n + 1) c'
  | iteF {b : C → Bool} {hb : PolyT b} {p q : Prog C W} {c c' : Cfg C W} {n : ℕ} :
      len c.ctx ≤ R → b c.ctx = false → Exec R q c n c' → Exec R (.ite b hb p q) c (n + 1) c'
  | loopF {b : C → Bool} {hb : PolyT b} {body : Prog C W} {c : Cfg C W} :
      len c.ctx ≤ R → b c.ctx = false → Exec R (.loop b hb body) c 1 c
  | loopT {b : C → Bool} {hb : PolyT b} {body : Prog C W} {c c' c'' : Cfg C W} {n m : ℕ} :
      len c.ctx ≤ R → b c.ctx = true → Exec R body c n c' → Exec R (.loop b hb body) c' m c'' →
      Exec R (.loop b hb body) c (n + 1 + m) c''
def wds [Enc W] (l : List W) : List Sym := l.flatMap wd
def mwds [Enc W] (l : List W) : List Sym := l.flatMap fun w => mirror (wd w)
def enc [Enc C] [Enc W] (c : Cfg C W) (Mr Ar Br N : List Sym) : Stk → List Sym :=
  st (wd c.ctx ++ wds c.M ++ Mr) (mwds c.A ++ Ar) (mwds c.B ++ Br) N
end CutRankSched.Impl.VM
end


