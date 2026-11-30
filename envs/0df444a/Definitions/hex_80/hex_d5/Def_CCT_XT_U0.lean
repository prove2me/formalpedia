-- Prove2me | Definitions.hex_80.hex_d5.Def_CCT_XT_U0
-- name    : CCT_XT_U0
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:04:08.027395+00:00
-- url     : https://prove2.me/theorems/80d5d779-2086-4b2b-bf1b-5b624534266a
-- title:
--   Structured exact programs: compiler, semantics, and the batching subprograms
-- statement:
--   A structured language for exact programs (integer registers and arrays, an integer external memory, real capacity registers and a real external memory, `flow` oracle calls, conditionals on integer or capacity signs, while loops), its compiler to `ExactProgram`, and the compiler-correctness theorem: an integer-bounded run with values in $[-K,K]$ and $K<2^W$ is reproduced by `ExactRun` at word size $W$ with the same oracle calls. Also included: a program logic with time and call-volume budgets, the data layout of the bisection recursion of Theorem 3.2 (local networks on labels $0,\dots,k-1$, enclosure queries, restriction to a shore relabelled by rank), and verified subprograms building enclosure queries and child networks.
--
--   **Formalization Note** Support unit for the verified batching program (`conditioned_batching`).
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, Theorem 3.2 (conditioned terminal batching) and its proof; verified exact-program implementation.

import Definitions.hex_0f.hex_57.Def_ChenCapacityTerminals_Exact_ExactExecution

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact TrulySubcubicAPSP

inductive XOp where
  | one (i : ℤ)
  | add (i j k : ℤ)
  | sub (i j k : ℤ)
  | mul (i j k : ℤ)
  | load (i j : ℤ)
  | store (i j : ℤ)
  | cone (i : ℤ)
  | cadd (i j k : ℤ)
  | csub (i j k : ℤ)
  | cmul (i j k : ℤ)
  | cload (dst p : ℤ)
  | cstore (p src : ℤ)

def XOp.toInstr : XOp → ExactInstruction
  | .one i => .scalar (.one i)
  | .add i j k => .scalar (.add i j k)
  | .sub i j k => .scalar (.sub i j k)
  | .mul i j k => .scalar (.mul i j k)
  | .load i j => .scalar (.load i j)
  | .store i j => .scalar (.store i j)
  | .cone i => .capacityOne i
  | .cadd i j k => .capacityAdd i j k
  | .csub i j k => .capacitySub i j k
  | .cmul i j k => .capacityMul i j k
  | .cload d p => .capacityLoad d p
  | .cstore p s => .capacityStore p s

structure Cfg where
  j1 : ℤ
  j2 : ℤ
  hne : j1 ≠ j2

inductive XStmt where
  | skip
  | op (o : XOp)
  | flow (req resp : ℤ)
  | seq (a b : XStmt)
  | ite (c : ℤ) (a b : XStmt)
  | rite (c : ℤ) (a b : XStmt)
  | loop (c : ℤ) (body : XStmt)

def jumpCode (c : Cfg) (target : ℕ) : List ExactInstruction :=
  [.scalar (.one c.j1), .scalar (.sub c.j2 c.j1 c.j1), .scalar (.sub c.j2 c.j2 c.j1),
   .scalar (.bltz c.j2 target)]

def XStmt.size : XStmt → ℕ
  | .skip => 0
  | .op _ => 1
  | .flow _ _ => 1
  | .seq a b => a.size + b.size
  | .ite _ a b => 1 + b.size + 4 + a.size
  | .rite _ a b => 1 + b.size + 4 + a.size
  | .loop _ body => 1 + 4 + body.size + 4

def XStmt.code (cfg : Cfg) : XStmt → ℕ → List ExactInstruction
  | .skip, _ => []
  | .op o, _ => [o.toInstr]
  | .flow q r, _ => [.flow q r]
  | .seq a b, base => a.code cfg base ++ b.code cfg (base + a.size)
  | .ite c a b, base =>
      [.scalar (.bltz c (base + 1 + b.size + 4))] ++ b.code cfg (base + 1) ++
        jumpCode cfg (base + 1 + b.size + 4 + a.size) ++ a.code cfg (base + 1 + b.size + 4)
  | .rite c a b, base =>
      [.capacityBltz c (base + 1 + b.size + 4)] ++ b.code cfg (base + 1) ++
        jumpCode cfg (base + 1 + b.size + 4 + a.size) ++ a.code cfg (base + 1 + b.size + 4)
  | .loop c body, base =>
      [.scalar (.bltz c (base + 5))] ++ jumpCode cfg (base + 5 + body.size + 4) ++
        body.code cfg (base + 5) ++ jumpCode cfg base

def XStmt.prog (cfg : Cfg) (s : XStmt) : ExactProgram := s.code cfg 0 ++ [.scalar .accept]

abbrev NV : ℕ := 64
abbrev NA : ℕ := 32
abbrev NC : ℕ := 16

def xcfg : Cfg := ⟨-1, -2, by decide⟩

def TONE : ℤ := -3
def TA : ℤ := -4
def TB : ℤ := -5
def TN : ℤ := -6

def vaddr (x : Fin NV) : ℤ := -(16 + (x : ℤ))

def aaddr (t : Fin NA) (k : ℕ) : ℤ := -(100 + 32 * (k : ℤ) + (t : ℤ))

def cvaddr (x : Fin NC) : ℤ := -(16 + (x : ℤ))

def bnatF (dst : ℤ) : ℕ → ℕ → XStmt
  | 0, _ => .op (.sub dst dst dst)
  | f + 1, n =>
    if n = 0 then .op (.sub dst dst dst)
    else if n % 2 = 0 then .seq (bnatF dst f (n / 2)) (.op (.add dst dst dst))
    else .seq (bnatF dst f (n / 2)) (.seq (.op (.add dst dst dst)) (.op (.add dst dst TONE)))

def bnat (dst : ℤ) (n : ℕ) : XStmt := bnatF dst n n

def bconst (dst : ℤ) (c : ℤ) : XStmt :=
  if 0 ≤ c then .seq (.op (.one TONE)) (bnat dst c.toNat)
  else .seq (.op (.one TONE)) (.seq (bnat dst (-c).toNat)
    (.seq (.op (.sub TN TN TN)) (.op (.sub dst TN dst))))

def addrCode (t : Fin NA) (i : Fin NV) : XStmt :=
  .seq (bconst TA 32) (.seq (.op (.mul TA TA (vaddr i)))
    (.seq (bconst TB (-(100 + (t : ℤ)))) (.op (.sub TB TB TA))))

inductive XS where
  | skip
  | setc (x : Fin NV) (c : ℤ)
  | mov (x y : Fin NV)
  | add (x y z : Fin NV)
  | sub (x y z : Fin NV)
  | mul (x y z : Fin NV)
  | aget (x : Fin NV) (t : Fin NA) (i : Fin NV)
  | aset (t : Fin NA) (i y : Fin NV)
  | eget (x p : Fin NV)
  | eset (p y : Fin NV)
  | rone (x : Fin NC)
  | radd (x y z : Fin NC)
  | rsub (x y z : Fin NC)
  | rmul (x y z : Fin NC)
  | fget (x : Fin NC) (p : Fin NV)
  | fset (p : Fin NV) (x : Fin NC)
  | flow (q r : Fin NV)
  | seq (a b : XS)
  | ite (c : Fin NV) (a b : XS)
  | rite (c : Fin NC) (a b : XS)
  | loop (c : Fin NV) (body : XS)

def XS.compile : XS → XStmt
  | .skip => .skip
  | .setc x c => bconst (vaddr x) c
  | .mov x y => .seq (.op (.sub TA TA TA)) (.op (.add (vaddr x) (vaddr y) TA))
  | .add x y z => .op (.add (vaddr x) (vaddr y) (vaddr z))
  | .sub x y z => .op (.sub (vaddr x) (vaddr y) (vaddr z))
  | .mul x y z => .op (.mul (vaddr x) (vaddr y) (vaddr z))
  | .aget x t i => .seq (addrCode t i) (.op (.load (vaddr x) TB))
  | .aset t i y => .seq (addrCode t i) (.op (.store TB (vaddr y)))
  | .eget x p => .op (.load (vaddr x) (vaddr p))
  | .eset p y => .op (.store (vaddr p) (vaddr y))
  | .rone x => .op (.cone (cvaddr x))
  | .radd x y z => .op (.cadd (cvaddr x) (cvaddr y) (cvaddr z))
  | .rsub x y z => .op (.csub (cvaddr x) (cvaddr y) (cvaddr z))
  | .rmul x y z => .op (.cmul (cvaddr x) (cvaddr y) (cvaddr z))
  | .fget x p => .op (.cload (cvaddr x) (vaddr p))
  | .fset p x => .op (.cstore (vaddr p) (cvaddr x))
  | .flow q r => .flow (vaddr q) (vaddr r)
  | .seq a b => .seq a.compile b.compile
  | .ite c a b => .ite (vaddr c) a.compile b.compile
  | .rite c a b => .rite (cvaddr c) a.compile b.compile
  | .loop c b => .loop (vaddr c) b.compile

def seqs : List XS → XS
  | [] => .skip
  | s :: r => .seq s (seqs r)

def cA (t : Fin NA) : ℕ := (addrCode t 0).size + 1

def cC (c : ℤ) : ℕ := (bconst 0 c).size

theorem cC_m1 : cC (-1) = 6 := by decide
theorem cC_0 : cC 0 = 2 := by decide
theorem cC_1 : cC 1 = 4 := by decide
theorem cA_le (t : Fin NA) : cA t ≤ 30 := by revert t; decide

structure XSt where
  v : Fin NV → ℤ
  a : Fin NA → ℕ → ℤ
  e : ℕ → ℤ
  c : Fin NC → ℝ
  f : ℕ → ℝ

def XSt.setv (A : XSt) (x : Fin NV) (w : ℤ) : XSt := { A with v := Function.update A.v x w }
def XSt.seta (A : XSt) (t : Fin NA) (k : ℕ) (w : ℤ) : XSt :=
  { A with a := Function.update A.a t (Function.update (A.a t) k w) }
def XSt.sete (A : XSt) (n : ℕ) (w : ℤ) : XSt := { A with e := Function.update A.e n w }
def XSt.setc (A : XSt) (x : Fin NC) (w : ℝ) : XSt := { A with c := Function.update A.c x w }
def XSt.setf (A : XSt) (n : ℕ) (w : ℝ) : XSt := { A with f := Function.update A.f n w }

@[simp] theorem XSt.setv_v (A : XSt) (x : Fin NV) (w : ℤ) (y : Fin NV) :
    (A.setv x w).v y = if y = x then w else A.v y := by simp [XSt.setv, Function.update_apply]
@[simp] theorem XSt.setv_a (A : XSt) (x : Fin NV) (w : ℤ) : (A.setv x w).a = A.a := rfl
@[simp] theorem XSt.setv_e (A : XSt) (x : Fin NV) (w : ℤ) : (A.setv x w).e = A.e := rfl
@[simp] theorem XSt.setv_c (A : XSt) (x : Fin NV) (w : ℤ) : (A.setv x w).c = A.c := rfl
@[simp] theorem XSt.setv_f (A : XSt) (x : Fin NV) (w : ℤ) : (A.setv x w).f = A.f := rfl

@[simp] theorem XSt.seta_v (A : XSt) (t : Fin NA) (k : ℕ) (w : ℤ) : (A.seta t k w).v = A.v := rfl
@[simp] theorem XSt.seta_e (A : XSt) (t : Fin NA) (k : ℕ) (w : ℤ) : (A.seta t k w).e = A.e := rfl
@[simp] theorem XSt.seta_c (A : XSt) (t : Fin NA) (k : ℕ) (w : ℤ) : (A.seta t k w).c = A.c := rfl
@[simp] theorem XSt.seta_f (A : XSt) (t : Fin NA) (k : ℕ) (w : ℤ) : (A.seta t k w).f = A.f := rfl
@[simp] theorem XSt.seta_a (A : XSt) (t : Fin NA) (k : ℕ) (w : ℤ) (s : Fin NA) (l : ℕ) :
    (A.seta t k w).a s l = if s = t ∧ l = k then w else A.a s l := by
  simp only [XSt.seta, Function.update_apply]
  by_cases hs : s = t
  · subst hs; simp [Function.update_apply]
  · simp [hs]

@[simp] theorem XSt.sete_v (A : XSt) (n : ℕ) (w : ℤ) : (A.sete n w).v = A.v := rfl
@[simp] theorem XSt.sete_a (A : XSt) (n : ℕ) (w : ℤ) : (A.sete n w).a = A.a := rfl
@[simp] theorem XSt.sete_c (A : XSt) (n : ℕ) (w : ℤ) : (A.sete n w).c = A.c := rfl
@[simp] theorem XSt.sete_f (A : XSt) (n : ℕ) (w : ℤ) : (A.sete n w).f = A.f := rfl
@[simp] theorem XSt.sete_e (A : XSt) (n : ℕ) (w : ℤ) (p : ℕ) :
    (A.sete n w).e p = if p = n then w else A.e p := by simp [XSt.sete, Function.update_apply]

@[simp] theorem XSt.setc_v (A : XSt) (x : Fin NC) (w : ℝ) : (A.setc x w).v = A.v := rfl
@[simp] theorem XSt.setc_a (A : XSt) (x : Fin NC) (w : ℝ) : (A.setc x w).a = A.a := rfl
@[simp] theorem XSt.setc_e (A : XSt) (x : Fin NC) (w : ℝ) : (A.setc x w).e = A.e := rfl
@[simp] theorem XSt.setc_f (A : XSt) (x : Fin NC) (w : ℝ) : (A.setc x w).f = A.f := rfl
@[simp] theorem XSt.setc_c (A : XSt) (x : Fin NC) (w : ℝ) (y : Fin NC) :
    (A.setc x w).c y = if y = x then w else A.c y := by simp [XSt.setc, Function.update_apply]

@[simp] theorem XSt.setf_v (A : XSt) (n : ℕ) (w : ℝ) : (A.setf n w).v = A.v := rfl
@[simp] theorem XSt.setf_a (A : XSt) (n : ℕ) (w : ℝ) : (A.setf n w).a = A.a := rfl
@[simp] theorem XSt.setf_e (A : XSt) (n : ℕ) (w : ℝ) : (A.setf n w).e = A.e := rfl
@[simp] theorem XSt.setf_c (A : XSt) (n : ℕ) (w : ℝ) : (A.setf n w).c = A.c := rfl
@[simp] theorem XSt.setf_f (A : XSt) (n : ℕ) (w : ℝ) (p : ℕ) :
    (A.setf n w).f p = if p = n then w else A.f p := by simp [XSt.setf, Function.update_apply]

def readX (A : XSt) (base : ℕ) : ExactQuery :=
  ⟨⟨Finset.range (A.e base).toNat, (List.range (A.e (base + 1)).toNat).map fun i =>
    ⟨(A.e (base + 4 + 3 * i)).toNat, (A.e (base + 5 + 3 * i)).toNat, A.f (base + 6 + 3 * i)⟩⟩,
    (A.e (base + 2)).toNat, (A.e (base + 3)).toNat⟩

def writeX (A : XSt) (rb : ℕ) (Q : ExactQuery) (Ans : ExactAnswer) : XSt :=
  { A with
    e := fun n => if rb ≤ n ∧ n < rb + Q.graph.vertices.card then
      (if n - rb ∈ Ans.shore then 1 else 0) else A.e n
    f := fun n => if rb ≤ n ∧ n < rb + Q.graph.arcs.length then Ans.flow.getD (n - rb) 0 else A.f n }

def IWin (K : ℕ) (i : ℤ) : Prop := 0 ≤ i ∧ 100 + 32 * i + 32 ≤ (K : ℤ)

inductive XExec (K : ℕ) (O : ExactQuery → ExactAnswer) : XS → XSt → ℕ → List ExactQuery → XSt → Prop where
  | skip (A) : XExec K O .skip A 0 [] A
  | setc (x c A) (h : |c| ≤ (K : ℤ)) : XExec K O (.setc x c) A (cC c) [] (A.setv x c)
  | mov (x y A) : XExec K O (.mov x y) A 2 [] (A.setv x (A.v y))
  | add (x y z A) (h : |A.v y + A.v z| ≤ (K : ℤ)) :
      XExec K O (.add x y z) A 1 [] (A.setv x (A.v y + A.v z))
  | sub (x y z A) (h : |A.v y - A.v z| ≤ (K : ℤ)) :
      XExec K O (.sub x y z) A 1 [] (A.setv x (A.v y - A.v z))
  | mul (x y z A) (h : |A.v y * A.v z| ≤ (K : ℤ)) :
      XExec K O (.mul x y z) A 1 [] (A.setv x (A.v y * A.v z))
  | aget (x t i A) (h : IWin K (A.v i)) :
      XExec K O (.aget x t i) A (cA t) [] (A.setv x (A.a t (A.v i).toNat))
  | aset (t i y A) (h : IWin K (A.v i)) :
      XExec K O (.aset t i y) A (cA t) [] (A.seta t (A.v i).toNat (A.v y))
  | eget (x p A) (h0 : 0 ≤ A.v p) : XExec K O (.eget x p) A 1 [] (A.setv x (A.e (A.v p).toNat))
  | eset (p y A) (h0 : 0 ≤ A.v p) : XExec K O (.eset p y) A 1 [] (A.sete (A.v p).toNat (A.v y))
  | rone (x A) : XExec K O (.rone x) A 1 [] (A.setc x 1)
  | radd (x y z A) : XExec K O (.radd x y z) A 1 [] (A.setc x (A.c y + A.c z))
  | rsub (x y z A) : XExec K O (.rsub x y z) A 1 [] (A.setc x (A.c y - A.c z))
  | rmul (x y z A) : XExec K O (.rmul x y z) A 1 [] (A.setc x (A.c y * A.c z))
  | fget (x p A) (h0 : 0 ≤ A.v p) : XExec K O (.fget x p) A 1 [] (A.setc x (A.f (A.v p).toNat))
  | fset (p x A) (h0 : 0 ≤ A.v p) : XExec K O (.fset p x) A 1 [] (A.setf (A.v p).toNat (A.c x))
  | flow (q r A) (hq : 0 ≤ A.v q) (hr : 0 ≤ A.v r) (valid : (readX A (A.v q).toNat).Valid) :
      XExec K O (.flow q r) A
        (4 + 4 * (readX A (A.v q).toNat).graph.arcs.length +
          2 * (readX A (A.v q).toNat).graph.vertices.card)
        [readX A (A.v q).toNat]
        (writeX A (A.v r).toNat (readX A (A.v q).toNat) (O (readX A (A.v q).toNat)))
  | seq (a b A A1 A2 t1 t2 tr1 tr2) (ha : XExec K O a A t1 tr1 A1) (hb : XExec K O b A1 t2 tr2 A2) :
      XExec K O (.seq a b) A (t1 + t2) (tr1 ++ tr2) A2
  | iteT (c a b A A' t tr) (hc : A.v c < 0) (ha : XExec K O a A t tr A') :
      XExec K O (.ite c a b) A (t + 1) tr A'
  | iteF (c a b A A' t tr) (hc : ¬ A.v c < 0) (hb : XExec K O b A t tr A') :
      XExec K O (.ite c a b) A (t + 5) tr A'
  | riteT (c a b A A' t tr) (hc : A.c c < 0) (ha : XExec K O a A t tr A') :
      XExec K O (.rite c a b) A (t + 1) tr A'
  | riteF (c a b A A' t tr) (hc : ¬ A.c c < 0) (hb : XExec K O b A t tr A') :
      XExec K O (.rite c a b) A (t + 5) tr A'
  | loopF (c body A) (hc : ¬ A.v c < 0) : XExec K O (.loop c body) A 5 [] A
  | loopT (c body A A1 A2 t1 t2 tr1 tr2) (hc : A.v c < 0)
      (hb : XExec K O body A t1 tr1 A1) (hrest : XExec K O (.loop c body) A1 t2 tr2 A2) :
      XExec K O (.loop c body) A (t1 + 5 + t2) (tr1 ++ tr2) A2

def XSt.Bnd (K : ℕ) (A : XSt) : Prop :=
  (∀ x, |A.v x| ≤ (K : ℤ)) ∧ (∀ t k, |A.a t k| ≤ (K : ℤ)) ∧ ∀ n, |A.e n| ≤ K

def XRuns (K : ℕ) (O : ExactQuery → ExactAnswer) (s : XS) (A : XSt) (c V : ℕ) (Post : XSt → Prop) :
    Prop :=
  ∃ t tr A', XExec K O s A t tr A' ∧ Post A' ∧ t ≤ c ∧ exactVolume tr ≤ V

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

theorem exactVolume_append (a b : List ExactQuery) :
    exactVolume (a ++ b) = exactVolume a + exactVolume b := by
  simp [exactVolume, List.map_append, List.sum_append]

@[simp] theorem exactVolume_nil : exactVolume [] = 0 := rfl

theorem exactVolume_single (Q : ExactQuery) : exactVolume [Q] = Q.graph.size := by
  simp [exactVolume]

variable {K : ℕ} {O : ExactQuery → ExactAnswer}

theorem XRuns.seq {s1 s2 : XS} {A : XSt} {c1 c2 V1 V2 : ℕ} {P1 P2 : XSt → Prop}
    (h1 : XRuns K O s1 A c1 V1 P1) (h2 : ∀ A1, P1 A1 → XRuns K O s2 A1 c2 V2 P2) :
    XRuns K O (.seq s1 s2) A (c1 + c2) (V1 + V2) P2 := by
  obtain ⟨t1, tr1, A1, E1, p1, ht1, hv1⟩ := h1
  obtain ⟨t2, tr2, A2, E2, p2, ht2, hv2⟩ := h2 A1 p1
  exact ⟨t1 + t2, tr1 ++ tr2, A2, XExec.seq _ _ _ _ _ _ _ _ _ E1 E2, p2, by omega,
    by rw [exactVolume_append]; omega⟩

theorem XRuns.mono {s : XS} {A : XSt} {c c' V V' : ℕ} {P P' : XSt → Prop}
    (h : XRuns K O s A c V P) (hc : c ≤ c') (hV : V ≤ V') (hP : ∀ A', P A' → P' A') :
    XRuns K O s A c' V' P' := by
  obtain ⟨t, tr, A', E, p, ht, hv⟩ := h
  exact ⟨t, tr, A', E, hP _ p, by omega, by omega⟩

theorem XRuns.seqs_cons {s : XS} {r : List XS} {A : XSt} {c1 c2 V1 V2 : ℕ} {P1 P2 : XSt → Prop}
    (h1 : XRuns K O s A c1 V1 P1) (h2 : ∀ A1, P1 A1 → XRuns K O (seqs r) A1 c2 V2 P2) :
    XRuns K O (seqs (s :: r)) A (c1 + c2) (V1 + V2) P2 := XRuns.seq h1 h2

theorem XRuns.seqs_nil (A : XSt) : XRuns K O (seqs []) A 0 0 (· = A) :=
  ⟨0, [], A, XExec.skip A, rfl, le_refl _, le_refl _⟩

theorem XRuns.skip (A : XSt) : XRuns K O .skip A 0 0 (· = A) :=
  ⟨0, [], A, XExec.skip A, rfl, le_refl _, le_refl _⟩

theorem XRuns.ite {c : Fin NV} {a b : XS} {A : XSt} {ca cb V : ℕ} {P : XSt → Prop}
    (ha : A.v c < 0 → XRuns K O a A ca V P) (hb : ¬ A.v c < 0 → XRuns K O b A cb V P) :
    XRuns K O (.ite c a b) A (max ca cb + 5) V P := by
  by_cases hc : A.v c < 0
  · obtain ⟨t, tr, A', E, p, ht, hv⟩ := ha hc
    exact ⟨t + 1, tr, A', XExec.iteT _ _ _ _ _ _ _ hc E, p, by omega, hv⟩
  · obtain ⟨t, tr, A', E, p, ht, hv⟩ := hb hc
    exact ⟨t + 5, tr, A', XExec.iteF _ _ _ _ _ _ _ hc E, p, by omega, hv⟩

theorem XRuns.rite {c : Fin NC} {a b : XS} {A : XSt} {ca cb V : ℕ} {P : XSt → Prop}
    (ha : A.c c < 0 → XRuns K O a A ca V P) (hb : ¬ A.c c < 0 → XRuns K O b A cb V P) :
    XRuns K O (.rite c a b) A (max ca cb + 5) V P := by
  by_cases hc : A.c c < 0
  · obtain ⟨t, tr, A', E, p, ht, hv⟩ := ha hc
    exact ⟨t + 1, tr, A', XExec.riteT _ _ _ _ _ _ _ hc E, p, by omega, hv⟩
  · obtain ⟨t, tr, A', E, p, ht, hv⟩ := hb hc
    exact ⟨t + 5, tr, A', XExec.riteF _ _ _ _ _ _ _ hc E, p, by omega, hv⟩

theorem XRuns.flow (q r : Fin NV) (A : XSt) (hq : 0 ≤ A.v q) (hr : 0 ≤ A.v r)
    (valid : (readX A (A.v q).toNat).Valid) :
    XRuns K O (.flow q r) A
      (4 + 4 * (readX A (A.v q).toNat).graph.arcs.length +
          2 * (readX A (A.v q).toNat).graph.vertices.card)
      (readX A (A.v q).toNat).graph.size
      (· = writeX A (A.v r).toNat (readX A (A.v q).toNat) (O (readX A (A.v q).toNat))) :=
  ⟨_, _, _, XExec.flow q r A hq hr valid, rfl, le_refl _, by rw [exactVolume_single]⟩

theorem xloop_count (c : Fin NV) (body : XS) (N : ℕ) (cost vol : ℕ → ℕ)
    (Inv : ℕ → XSt → Prop)
    (hc : ∀ k A, k ≤ N → Inv k A → A.v c = (k : ℤ) - N)
    (hstep : ∀ k, k < N → ∀ A, Inv k A → XRuns K O body A (cost k) (vol k) (Inv (k + 1))) :
    ∀ A, Inv 0 A → XRuns K O (.loop c body) A ((∑ k ∈ Finset.range N, (cost k + 5)) + 5)
      (∑ k ∈ Finset.range N, vol k) (Inv N) := by
  suffices H : ∀ j k, k + j = N → ∀ A, Inv k A →
      XRuns K O (.loop c body) A ((∑ i ∈ Finset.Ico k N, (cost i + 5)) + 5)
        (∑ i ∈ Finset.Ico k N, vol i) (Inv N) by
    intro A h; simpa using H N 0 (by omega) A h
  intro j
  induction j with
  | zero =>
    intro k hk A h
    have hkN : k = N := by omega
    subst hkN
    refine ⟨5, [], A, XExec.loopF _ _ _ ?_, h, by simp, by simp⟩
    rw [hc k A le_rfl h]; simp
  | succ j ih =>
    intro k hk A h
    have hlt : k < N := by omega
    obtain ⟨t1, tr1, A1, E1, p1, ht1, hv1⟩ := hstep k hlt A h
    obtain ⟨t2, tr2, A2, E2, p2, ht2, hv2⟩ := ih (k + 1) (by omega) A1 p1
    refine ⟨t1 + 5 + t2, tr1 ++ tr2, A2,
      XExec.loopT c body A A1 A2 t1 t2 tr1 tr2 (by rw [hc k A hlt.le h]; omega) E1 E2, p2, ?_, ?_⟩
    · rw [Finset.sum_eq_sum_Ico_succ_bot hlt]; omega
    · rw [exactVolume_append, Finset.sum_eq_sum_Ico_succ_bot hlt]; omega

theorem xloop_pot (c : Fin NV) (body : XS) (Inv : XSt → Prop) (μ ν : XSt → ℕ)
    (hstep : ∀ A, Inv A → A.v c < 0 →
      ∃ k w, XRuns K O body A k w (fun A' => Inv A' ∧ μ A' + k + 5 ≤ μ A ∧ ν A' + w ≤ ν A)) :
    ∀ A, Inv A → XRuns K O (.loop c body) A (μ A + 5) (ν A) (fun A' => Inv A' ∧ ¬ A'.v c < 0) := by
  intro A
  induction hm : μ A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    intro h
    by_cases hc : A.v c < 0
    · obtain ⟨k, w, t1, tr1, A1, E1, ⟨p1, hμ, hν⟩, ht1, hv1⟩ := hstep A h hc
      obtain ⟨t2, tr2, A2, E2, p2, ht2, hv2⟩ := ih (μ A1) (by omega) A1 rfl p1
      exact ⟨t1 + 5 + t2, tr1 ++ tr2, A2, XExec.loopT c body A A1 A2 t1 t2 tr1 tr2 hc E1 E2, p2,
        by omega, by rw [exactVolume_append]; omega⟩
    · exact ⟨5, [], A, XExec.loopF _ _ _ hc, ⟨h, hc⟩, by omega, by simp⟩

theorem XRuns.setc (x : Fin NV) (c : ℤ) (A : XSt) (h : |c| ≤ (K : ℤ)) :
    XRuns K O (.setc x c) A (cC c) 0 (· = A.setv x c) :=
  ⟨_, _, _, XExec.setc x c A h, rfl, le_refl _, le_refl _⟩

theorem XRuns.add (x y z : Fin NV) (A : XSt) (h : |A.v y + A.v z| ≤ (K : ℤ)) :
    XRuns K O (.add x y z) A 1 0 (· = A.setv x (A.v y + A.v z)) :=
  ⟨_, _, _, XExec.add x y z A h, rfl, le_refl _, le_refl _⟩

theorem XRuns.sub (x y z : Fin NV) (A : XSt) (h : |A.v y - A.v z| ≤ (K : ℤ)) :
    XRuns K O (.sub x y z) A 1 0 (· = A.setv x (A.v y - A.v z)) :=
  ⟨_, _, _, XExec.sub x y z A h, rfl, le_refl _, le_refl _⟩

def wp (K : ℕ) (O : ExactQuery → ExactAnswer) : XS → (XSt → Prop) → XSt → Prop
  | .skip, Q, A => Q A
  | .setc x c, Q, A => |c| ≤ (K : ℤ) ∧ Q (A.setv x c)
  | .mov x y, Q, A => Q (A.setv x (A.v y))
  | .add x y z, Q, A => |A.v y + A.v z| ≤ (K : ℤ) ∧ Q (A.setv x (A.v y + A.v z))
  | .sub x y z, Q, A => |A.v y - A.v z| ≤ (K : ℤ) ∧ Q (A.setv x (A.v y - A.v z))
  | .mul x y z, Q, A => |A.v y * A.v z| ≤ (K : ℤ) ∧ Q (A.setv x (A.v y * A.v z))
  | .aget x t i, Q, A => IWin K (A.v i) ∧ Q (A.setv x (A.a t (A.v i).toNat))
  | .aset t i y, Q, A => IWin K (A.v i) ∧ Q (A.seta t (A.v i).toNat (A.v y))
  | .eget x p, Q, A => 0 ≤ A.v p ∧ Q (A.setv x (A.e (A.v p).toNat))
  | .eset p y, Q, A => 0 ≤ A.v p ∧ Q (A.sete (A.v p).toNat (A.v y))
  | .rone x, Q, A => Q (A.setc x 1)
  | .radd x y z, Q, A => Q (A.setc x (A.c y + A.c z))
  | .rsub x y z, Q, A => Q (A.setc x (A.c y - A.c z))
  | .rmul x y z, Q, A => Q (A.setc x (A.c y * A.c z))
  | .fget x p, Q, A => 0 ≤ A.v p ∧ Q (A.setc x (A.f (A.v p).toNat))
  | .fset p x, Q, A => 0 ≤ A.v p ∧ Q (A.setf (A.v p).toNat (A.c x))
  | .seq a b, Q, A => wp K O a (wp K O b Q) A
  | .ite c a b, Q, A => (A.v c < 0 → wp K O a Q A) ∧ (¬ A.v c < 0 → wp K O b Q A)
  | .rite c a b, Q, A => (A.c c < 0 → wp K O a Q A) ∧ (¬ A.c c < 0 → wp K O b Q A)
  | .loop _ _, _, _ => False
  | .flow _ _, _, _ => False

def wcost : XS → ℕ
  | .skip => 0
  | .setc _ c => cC c
  | .mov _ _ => 2
  | .add _ _ _ => 1
  | .sub _ _ _ => 1
  | .mul _ _ _ => 1
  | .aget _ t _ => cA t
  | .aset t _ _ => cA t
  | .eget _ _ => 1
  | .eset _ _ => 1
  | .rone _ => 1
  | .radd _ _ _ => 1
  | .rsub _ _ _ => 1
  | .rmul _ _ _ => 1
  | .fget _ _ => 1
  | .fset _ _ => 1
  | .seq a b => wcost a + wcost b
  | .ite _ a b => max (wcost a) (wcost b) + 5
  | .rite _ a b => max (wcost a) (wcost b) + 5
  | .loop _ _ => 0
  | .flow _ _ => 0

theorem wp_ok : ∀ (s : XS) (Q : XSt → Prop) (A : XSt), wp K O s Q A → XRuns K O s A (wcost s) 0 Q
  | .skip, Q, A, h => ⟨0, [], A, XExec.skip A, h, le_refl _, le_refl _⟩
  | .setc x c, Q, A, h => ⟨_, _, _, XExec.setc x c A h.1, h.2, le_refl _, le_refl _⟩
  | .mov x y, Q, A, h => ⟨_, _, _, XExec.mov x y A, h, le_refl _, le_refl _⟩
  | .add x y z, Q, A, h => ⟨_, _, _, XExec.add x y z A h.1, h.2, le_refl _, le_refl _⟩
  | .sub x y z, Q, A, h => ⟨_, _, _, XExec.sub x y z A h.1, h.2, le_refl _, le_refl _⟩
  | .mul x y z, Q, A, h => ⟨_, _, _, XExec.mul x y z A h.1, h.2, le_refl _, le_refl _⟩
  | .aget x t i, Q, A, h => ⟨_, _, _, XExec.aget x t i A h.1, h.2, le_refl _, le_refl _⟩
  | .aset t i y, Q, A, h => ⟨_, _, _, XExec.aset t i y A h.1, h.2, le_refl _, le_refl _⟩
  | .eget x p, Q, A, h => ⟨_, _, _, XExec.eget x p A h.1, h.2, le_refl _, le_refl _⟩
  | .eset p y, Q, A, h => ⟨_, _, _, XExec.eset p y A h.1, h.2, le_refl _, le_refl _⟩
  | .rone x, Q, A, h => ⟨_, _, _, XExec.rone x A, h, le_refl _, le_refl _⟩
  | .radd x y z, Q, A, h => ⟨_, _, _, XExec.radd x y z A, h, le_refl _, le_refl _⟩
  | .rsub x y z, Q, A, h => ⟨_, _, _, XExec.rsub x y z A, h, le_refl _, le_refl _⟩
  | .rmul x y z, Q, A, h => ⟨_, _, _, XExec.rmul x y z A, h, le_refl _, le_refl _⟩
  | .fget x p, Q, A, h => ⟨_, _, _, XExec.fget x p A h.1, h.2, le_refl _, le_refl _⟩
  | .fset p x, Q, A, h => ⟨_, _, _, XExec.fset p x A h.1, h.2, le_refl _, le_refl _⟩
  | .seq a b, Q, A, h => (XRuns.seq (wp_ok a _ A h) (fun A1 h1 => wp_ok b Q A1 h1)).mono
      le_rfl (by omega) (fun _ h => h)
  | .ite c a b, Q, A, h => XRuns.ite (fun hc => wp_ok a Q A (h.1 hc)) (fun hc => wp_ok b Q A (h.2 hc))
  | .rite c a b, Q, A, h => XRuns.rite (fun hc => wp_ok a Q A (h.1 hc)) (fun hc => wp_ok b Q A (h.2 hc))
  | .loop _ _, _, _, h => h.elim
  | .flow _ _, _, _, h => h.elim

theorem wp_mono : ∀ (s : XS) (Q Q' : XSt → Prop) (A : XSt), (∀ B, Q B → Q' B) →
    wp K O s Q A → wp K O s Q' A
  | .skip, _, _, _, hQ, h => hQ _ h
  | .setc _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .mov _ _, _, _, _, hQ, h => hQ _ h
  | .add _ _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .sub _ _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .mul _ _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .aget _ _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .aset _ _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .eget _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .eset _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .rone _, _, _, _, hQ, h => hQ _ h
  | .radd _ _ _, _, _, _, hQ, h => hQ _ h
  | .rsub _ _ _, _, _, _, hQ, h => hQ _ h
  | .rmul _ _ _, _, _, _, hQ, h => hQ _ h
  | .fget _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .fset _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .seq a b, Q, Q', A, hQ, h => wp_mono a _ _ A (fun B hB => wp_mono b Q Q' B hQ hB) h
  | .ite _ a b, Q, Q', A, hQ, h => ⟨fun hc => wp_mono a Q Q' A hQ (h.1 hc),
      fun hc => wp_mono b Q Q' A hQ (h.2 hc)⟩
  | .rite _ a b, Q, Q', A, hQ, h => ⟨fun hc => wp_mono a Q Q' A hQ (h.1 hc),
      fun hc => wp_mono b Q Q' A hQ (h.2 hc)⟩
  | .loop _ _, _, _, _, _, h => h.elim
  | .flow _ _, _, _, _, _, h => h.elim

theorem wp_seq_runs (a b : XS) (A : XSt) (c V : ℕ) (Q : XSt → Prop)
    (h : wp K O a (fun B => XRuns K O b B c V Q) A) : XRuns K O (.seq a b) A (wcost a + c) V Q :=
  (XRuns.seq (wp_ok a _ A h) (fun _ h1 => h1)).mono le_rfl (by omega) (fun _ h => h)

def xfor (i c lim one : Fin NV) (body : XS) : XS :=
  seqs [.setc i 0, .setc c 0, .sub c c lim,
        .loop c (seqs [body, .add i i one, .add c c one])]

theorem xfor_runs (i c lim one : Fin NV) (hic : i ≠ c) (hli : lim ≠ i) (hlc : lim ≠ c)
    (body : XS) (N : ℕ) (cost vol : ℕ → ℕ) (Inv : ℕ → XSt → Prop) (A : XSt)
    (hN : A.v lim = N) (hone : A.v one = 1) (hoi : one ≠ i) (hoc : one ≠ c) (hK : N + 1 ≤ K)
    (hInv : ∀ k B w, Inv k B → Inv k (B.setv i w) ∧ Inv k (B.setv c w))
    (h0 : Inv 0 A)
    (hstep : ∀ k, k < N → ∀ B, Inv k B → B.v i = k → B.v c = (k : ℤ) - N → B.v one = 1 →
      XRuns K O body B (cost k) (vol k)
        (fun B' => Inv (k + 1) B' ∧ B'.v i = k ∧ B'.v c = (k : ℤ) - N ∧ B'.v one = 1)) :
    XRuns K O (xfor i c lim one body) A ((∑ k ∈ Finset.range N, (cost k + 7)) + 10)
      (∑ k ∈ Finset.range N, vol k) (Inv N) := by
  unfold xfor
  let Inv' : ℕ → XSt → Prop := fun k B =>
    Inv k B ∧ B.v i = k ∧ B.v c = (k : ℤ) - N ∧ B.v one = 1
  have hbody : ∀ k, k < N → ∀ B, Inv' k B →
      XRuns K O (seqs [body, .add i i one, .add c c one]) B (cost k + 2) (vol k) (Inv' (k + 1)) := by
    intro k hk B hB
    obtain ⟨hI, hi, hc, ho⟩ := hB
    refine (XRuns.seqs_cons (c1 := cost k) (c2 := 2) (V1 := vol k) (V2 := 0)
      (P1 := fun B' => Inv (k + 1) B' ∧ B'.v i = k ∧ B'.v c = (k : ℤ) - N ∧ B'.v one = 1)
      (hstep k hk B hI hi hc ho) ?_).mono le_rfl (by omega) (fun _ h => h)
    intro B1 h1
    obtain ⟨h1I, h1i, h1c, h1o⟩ := h1
    have ha1 : |B1.v i + B1.v one| ≤ (K : ℤ) := by
      rw [h1i, h1o, abs_le]; constructor <;> omega
    refine (XRuns.seqs_cons (c1 := 1) (c2 := 1) (V1 := 0) (V2 := 0)
      (P1 := (· = B1.setv i (B1.v i + B1.v one)))
      (XRuns.add i i one B1 ha1) ?_).mono le_rfl (by omega) (fun _ h => h)
    intro B2 e2
    subst e2
    have ha2 : |(B1.setv i (B1.v i + B1.v one)).v c + (B1.setv i (B1.v i + B1.v one)).v one|
        ≤ (K : ℤ) := by
      simp only [XSt.setv_v, if_neg (Ne.symm hic), if_neg hoi, h1c, h1o]
      rw [abs_le]; constructor <;> omega
    refine (XRuns.seqs_cons (c1 := 1) (c2 := 0) (V1 := 0) (V2 := 0) (P1 := (· = _))
      (XRuns.add c c one _ ha2) ?_).mono le_rfl (by omega) (fun _ h => h)
    intro B3 e3
    subst e3
    refine (XRuns.seqs_nil _).mono (le_refl _) (le_refl _) (fun B4 e4 => ?_)
    subst e4
    refine ⟨(hInv _ _ _ (hInv _ _ _ h1I).1).2, ?_, ?_, ?_⟩
    · simp only [XSt.setv_v, if_neg hic, if_true, h1i, h1o]; push_cast; ring
    · simp only [XSt.setv_v, if_true, if_neg (Ne.symm hic), if_neg hoi, h1c, h1o]; push_cast; ring
    · simp only [XSt.setv_v, if_neg hoc, if_neg hoi, h1o]
  have hloop := xloop_count (K := K) (O := O) c (seqs [body, .add i i one, .add c c one]) N
    (fun k => cost k + 2) vol Inv' (fun k B _ h => h.2.2.1) hbody
  have hK0 : |(0 : ℤ)| ≤ (K : ℤ) := by simp
  let A1 := A.setv i 0
  let A2 := A1.setv c 0
  let A3 := A2.setv c (A2.v c - A2.v lim)
  have hI3 : Inv' 0 A3 := by
    refine ⟨(hInv _ _ _ (hInv _ _ _ (hInv _ _ _ h0).1).2).2, ?_, ?_, ?_⟩
    · simp [A3, A2, A1, XSt.setv_v, if_neg hic]
    · simp only [A3, A2, A1, XSt.setv_v, if_true, if_neg hlc, if_neg hli, hN]; simp
    · simp only [A3, A2, A1, XSt.setv_v, if_neg hoc, if_neg hoi, hone]
  have hs3 : |A2.v c - A2.v lim| ≤ (K : ℤ) := by
    simp only [A2, A1, XSt.setv_v, if_true, if_neg hlc, if_neg hli, hN]
    rw [abs_le]; constructor <;> omega
  have e : (∑ k ∈ Finset.range N, (cost k + 7)) + 10 =
      cC 0 + (cC 0 + (1 + (((∑ k ∈ Finset.range N, (cost k + 2 + 5)) + 5) + 0))) := by
    have hs : (∑ k ∈ Finset.range N, (cost k + 2 + 5)) = ∑ k ∈ Finset.range N, (cost k + 7) :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    rw [cC_0, hs]; omega
  rw [e]
  refine (XRuns.seqs_cons (V1 := 0) (V2 := ∑ k ∈ Finset.range N, vol k) (P1 := (· = A1)) (XRuns.setc i 0 A hK0) ?_).mono le_rfl
    (by simp) (fun _ h => h)
  intro B1 e1; subst e1
  refine (XRuns.seqs_cons (V1 := 0) (V2 := ∑ k ∈ Finset.range N, vol k) (P1 := (· = A2)) (XRuns.setc c 0 _ hK0) ?_).mono le_rfl
    (by simp) (fun _ h => h)
  intro B2 e2; subst e2
  refine (XRuns.seqs_cons (V1 := 0) (V2 := ∑ k ∈ Finset.range N, vol k) (P1 := (· = A3)) (XRuns.sub c c lim _ hs3) ?_).mono le_rfl
    (by simp) (fun _ h => h)
  intro B3 e3; subst e3
  refine (XRuns.seqs_cons (V1 := ∑ k ∈ Finset.range N, vol k) (V2 := 0) (P1 := Inv' N) (hloop _ hI3) ?_).mono le_rfl (by simp) (fun _ h => h)
  intro B4 h4
  exact (XRuns.seqs_nil _).mono (le_refl _) (le_refl _) (fun B5 e5 => e5 ▸ h4.1)

theorem xfor_runs_le (i c lim one : Fin NV) (hic : i ≠ c) (hli : lim ≠ i) (hlc : lim ≠ c)
    (body : XS) (N : ℕ) (cost vol : ℕ) (Inv : ℕ → XSt → Prop) (A : XSt)
    (hN : A.v lim = N) (hone : A.v one = 1) (hoi : one ≠ i) (hoc : one ≠ c) (hK : N + 1 ≤ K)
    (hInv : ∀ k B w, Inv k B → Inv k (B.setv i w) ∧ Inv k (B.setv c w))
    (h0 : Inv 0 A)
    (hstep : ∀ k, k < N → ∀ B, Inv k B → B.v i = k → B.v c = (k : ℤ) - N → B.v one = 1 →
      XRuns K O body B cost vol
        (fun B' => Inv (k + 1) B' ∧ B'.v i = k ∧ B'.v c = (k : ℤ) - N ∧ B'.v one = 1)) :
    XRuns K O (xfor i c lim one body) A (N * (cost + 7) + 10) (N * vol) (Inv N) := by
  have := xfor_runs (K := K) (O := O) i c lim one hic hli hlc body N (fun _ => cost) (fun _ => vol)
    Inv A hN hone hoi hoc hK hInv h0 hstep
  simpa [Finset.sum_const, Finset.card_range] using this

def VOnly (ws : List (Fin NV)) (cs : List (Fin NC)) (A B : XSt) : Prop :=
  B.a = A.a ∧ B.e = A.e ∧ B.f = A.f ∧ (∀ z, z ∉ ws → B.v z = A.v z) ∧ ∀ z, z ∉ cs → B.c z = A.c z

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact TrulySubcubicAPSP

inductive XSteps (P : ExactProgram) (O : ExactQuery → ExactAnswer) (W : ℕ) :
    ℕ → ExactMemory → ℕ → ExactMemory → ℕ → List ExactQuery → Prop where
  | refl (pc m) : XSteps P O W pc m pc m 0 []
  | scalar (pc pc' pc'' m m' m'' time trace i)
      (h : P[pc]? = some i) (step : exactNext i pc m = some (pc', m'))
      (bounded : IntegerBounded W m) (boundedNext : IntegerBounded W m')
      (rest : XSteps P O W pc' m' pc'' m'' time trace) :
      XSteps P O W pc m pc'' m'' (time + 1) trace
  | flow (pc pc'' m m'' time trace request response)
      (h : P[pc]? = some (.flow request response)) (valid : (readExactQuery m request).Valid)
      (bounded : IntegerBounded W m)
      (rest : XSteps P O W (pc + 1)
        (writeExactAnswer m (m.integer response) (readExactQuery m request)
          (O (readExactQuery m request))) pc'' m'' time trace) :
      XSteps P O W pc m pc'' m'' (time + 4 + 4 * (readExactQuery m request).graph.arcs.length +
        2 * (readExactQuery m request).graph.vertices.card) (readExactQuery m request :: trace)

theorem XSteps.trans {P : ExactProgram} {O : ExactQuery → ExactAnswer} {W : ℕ}
    {pc1 pc2 pc3 : ℕ} {m1 m2 m3 : ExactMemory} {t1 t2 : ℕ} {tr1 tr2 : List ExactQuery}
    (h1 : XSteps P O W pc1 m1 pc2 m2 t1 tr1) (h2 : XSteps P O W pc2 m2 pc3 m3 t2 tr2) :
    XSteps P O W pc1 m1 pc3 m3 (t1 + t2) (tr1 ++ tr2) := by
  induction h1 with
  | refl => simpa using h2
  | scalar pc pc' pc'' m m' m'' time trace i h step b1 b2 rest ih =>
    have := XSteps.scalar pc pc' pc3 m m' m3 (time + t2) (trace ++ tr2) i h step b1 b2 (ih h2)
    convert this using 1 <;> first | omega | simp
  | flow pc pc'' m m'' time trace request response h valid b rest ih =>
    have := XSteps.flow pc pc3 m m3 (time + t2) (trace ++ tr2) request response h valid b (ih h2)
    convert this using 1 <;> first | omega | simp

theorem XSteps.run {P : ExactProgram} {O : ExactQuery → ExactAnswer} {W : ℕ}
    {pc1 pc2 : ℕ} {m1 m2 out : ExactMemory} {t1 t2 : ℕ} {tr1 tr2 : List ExactQuery}
    (h1 : XSteps P O W pc1 m1 pc2 m2 t1 tr1) (h2 : ExactRun P O W pc2 m2 t2 tr2 out) :
    ExactRun P O W pc1 m1 (t1 + t2) (tr1 ++ tr2) out := by
  induction h1 with
  | refl => simpa using h2
  | scalar pc pc' pc'' m m' m'' time trace i h step b1 b2 rest ih =>
    have := ExactRun.scalar pc pc' m m' out (time + t2) (trace ++ tr2) i h step b1 b2 (ih h2)
    convert this using 1 <;> first | omega | simp
  | flow pc pc'' m m'' time trace request response h valid b rest ih =>
    have := ExactRun.flow pc m out (time + t2) (trace ++ tr2) request response h valid b (ih h2)
    convert this using 1 <;> first | omega | simp

def upd (m : ExactMemory) (a v : ℤ) : ExactMemory :=
  ⟨fun x => if x = a then v else m.integer x, m.capacity⟩

noncomputable def cupd (m : ExactMemory) (a : ℤ) (v : ℝ) : ExactMemory :=
  ⟨m.integer, fun x => if x = a then v else m.capacity x⟩

@[simp] theorem upd_integer (m : ExactMemory) (a v x : ℤ) :
    (upd m a v).integer x = if x = a then v else m.integer x := rfl
@[simp] theorem upd_capacity (m : ExactMemory) (a v : ℤ) : (upd m a v).capacity = m.capacity := rfl
@[simp] theorem cupd_integer (m : ExactMemory) (a : ℤ) (v : ℝ) : (cupd m a v).integer = m.integer :=
  rfl
@[simp] theorem cupd_capacity (m : ExactMemory) (a : ℤ) (v : ℝ) (x : ℤ) :
    (cupd m a v).capacity x = if x = a then v else m.capacity x := rfl

noncomputable def XOp.eval (o : XOp) (m : ExactMemory) : ExactMemory :=
  match o with
  | .one a => upd m a 1
  | .add a b c => upd m a (m.integer b + m.integer c)
  | .sub a b c => upd m a (m.integer b - m.integer c)
  | .mul a b c => upd m a (m.integer b * m.integer c)
  | .load a b => upd m a (m.integer (m.integer b))
  | .store a b => upd m (m.integer a) (m.integer b)
  | .cone a => cupd m a 1
  | .cadd a b c => cupd m a (m.capacity b + m.capacity c)
  | .csub a b c => cupd m a (m.capacity b - m.capacity c)
  | .cmul a b c => cupd m a (m.capacity b * m.capacity c)
  | .cload d p => cupd m d (m.capacity (m.integer p))
  | .cstore p s => cupd m (m.integer p) (m.capacity s)

theorem XOp.next (o : XOp) (pc : ℕ) (m : ExactMemory) :
    exactNext o.toInstr pc m = some (pc + 1, o.eval m) := by
  cases o <;> rfl

def MB (K : ℕ) (m : ExactMemory) : Prop := ∀ a, |m.integer a| ≤ (K : ℤ)

theorem MB.ib {K W : ℕ} (hK : K < 2 ^ W) {m : ExactMemory} (h : MB K m) : IntegerBounded W m := by
  intro a
  have : ((K : ℕ) : ℤ) < (2 : ℤ) ^ W := by exact_mod_cast hK
  exact lt_of_le_of_lt (h a) this

theorem MB.upd {K : ℕ} {m : ExactMemory} (h : MB K m) (a v : ℤ) (hv : |v| ≤ (K : ℤ)) :
    MB K (upd m a v) := by
  intro x; simp only [upd_integer]; split_ifs
  · exact hv
  · exact h x

theorem MB.cupd {K : ℕ} {m : ExactMemory} (h : MB K m) (a : ℤ) (v : ℝ) : MB K (cupd m a v) := h

def setJ (c : Cfg) (m : ExactMemory) : ExactMemory :=
  upd (upd (upd m c.j1 1) c.j2 (1 - 1)) c.j2 ((1 - 1) - 1)

theorem setJ_eq (c : Cfg) (m : ExactMemory) :
    setJ c m = (XOp.sub c.j2 c.j2 c.j1).eval ((XOp.sub c.j2 c.j1 c.j1).eval ((XOp.one c.j1).eval m)) := by
  have h1 := c.hne
  simp only [setJ, XOp.eval]
  congr 1
  · simp [upd_integer, h1, Ne.symm h1]
  · simp [upd_integer, h1, Ne.symm h1]

theorem MB.setJ {K : ℕ} (hK1 : 1 ≤ K) (c : Cfg) {m : ExactMemory} (h : MB K m) : MB K (setJ c m) := by
  unfold XV.setJ
  refine ((h.upd _ _ ?_).upd _ _ ?_).upd _ _ ?_ <;> norm_num <;> exact_mod_cast hK1

theorem MB.write {K : ℕ} (hK1 : 1 ≤ K) {m : ExactMemory} (h : MB K m) (b : ℤ) (Q : ExactQuery)
    (A : ExactAnswer) : MB K (writeExactAnswer m b Q A) := by
  intro x
  unfold writeExactAnswer
  simp only
  split_ifs
  · norm_num; exact_mod_cast hK1
  · norm_num
  · exact h x

inductive XLExec (cfg : Cfg) (O : ExactQuery → ExactAnswer) (K : ℕ) :
    XStmt → ExactMemory → ℕ → List ExactQuery → ExactMemory → Prop where
  | skip (m) : XLExec cfg O K .skip m 0 [] m
  | op (o m) (hb : MB K (o.eval m)) : XLExec cfg O K (.op o) m 1 [] (o.eval m)
  | flow (q r m) (valid : (readExactQuery m q).Valid) :
      XLExec cfg O K (.flow q r) m
        (4 + 4 * (readExactQuery m q).graph.arcs.length +
          2 * (readExactQuery m q).graph.vertices.card)
        [readExactQuery m q]
        (writeExactAnswer m (m.integer r) (readExactQuery m q) (O (readExactQuery m q)))
  | seq (a b m m1 m2 t1 t2 tr1 tr2) (ha : XLExec cfg O K a m t1 tr1 m1)
      (hb : XLExec cfg O K b m1 t2 tr2 m2) :
      XLExec cfg O K (.seq a b) m (t1 + t2) (tr1 ++ tr2) m2
  | iteT (c a b m m' t tr) (hc : m.integer c < 0) (ha : XLExec cfg O K a m t tr m') :
      XLExec cfg O K (.ite c a b) m (t + 1) tr m'
  | iteF (c a b m m' t tr) (hc : ¬ m.integer c < 0) (hb : XLExec cfg O K b m t tr m') :
      XLExec cfg O K (.ite c a b) m (t + 5) tr (setJ cfg m')
  | riteT (c a b m m' t tr) (hc : m.capacity c < 0) (ha : XLExec cfg O K a m t tr m') :
      XLExec cfg O K (.rite c a b) m (t + 1) tr m'
  | riteF (c a b m m' t tr) (hc : ¬ m.capacity c < 0) (hb : XLExec cfg O K b m t tr m') :
      XLExec cfg O K (.rite c a b) m (t + 5) tr (setJ cfg m')
  | loopF (c body m) (hc : ¬ m.integer c < 0) : XLExec cfg O K (.loop c body) m 5 [] (setJ cfg m)
  | loopT (c body m m1 m2 t1 t2 tr1 tr2) (hc : m.integer c < 0)
      (hb : XLExec cfg O K body m t1 tr1 m1)
      (hrest : XLExec cfg O K (.loop c body) (setJ cfg m1) t2 tr2 m2) :
      XLExec cfg O K (.loop c body) m (t1 + 5 + t2) (tr1 ++ tr2) m2

theorem XLExec.mb {cfg : Cfg} {O : ExactQuery → ExactAnswer} {K : ℕ} (hK1 : 1 ≤ K)
    {s : XStmt} {m m' : ExactMemory} {t : ℕ} {tr : List ExactQuery}
    (h : XLExec cfg O K s m t tr m') : MB K m → MB K m' := by
  induction h with
  | skip m => exact id
  | op o m hb => exact fun _ => hb
  | flow q r m valid => exact fun h => h.write hK1 _ _ _
  | seq a b m m1 m2 t1 t2 tr1 tr2 _ _ iha ihb => exact fun h => ihb (iha h)
  | iteT c a b m m' t tr hc _ ih => exact ih
  | iteF c a b m m' t tr hc _ ih => exact fun h => (ih h).setJ hK1 cfg
  | riteT c a b m m' t tr hc _ ih => exact ih
  | riteF c a b m m' t tr hc _ ih => exact fun h => (ih h).setJ hK1 cfg
  | loopF c body m hc => exact fun h => h.setJ hK1 cfg
  | loopT c body m m1 m2 t1 t2 tr1 tr2 hc _ _ ihb ihr => exact fun h => ihr ((ihb h).setJ hK1 cfg)

theorem XStmt.code_length (cfg : Cfg) (s : XStmt) (base : ℕ) :
    (s.code cfg base).length = s.size := by
  induction s generalizing base with
  | skip => rfl
  | op => rfl
  | flow => rfl
  | seq a b iha ihb => simp [XStmt.code, XStmt.size, iha, ihb]
  | ite c a b iha ihb => simp [XStmt.code, XStmt.size, iha, ihb, jumpCode]; omega
  | rite c a b iha ihb => simp [XStmt.code, XStmt.size, iha, ihb, jumpCode]; omega
  | loop c body ih => simp [XStmt.code, XStmt.size, ih, jumpCode]; omega

def XContains (P : ExactProgram) (base : ℕ) (code : List ExactInstruction) : Prop :=
  ∀ i < code.length, P[base + i]? = code[i]?

theorem XContains.left {P : ExactProgram} {base : ℕ} {a b : List ExactInstruction}
    (h : XContains P base (a ++ b)) : XContains P base a := by
  intro i hi
  have := h i (by simp; omega)
  rw [this, List.getElem?_append_left hi]

theorem XContains.right {P : ExactProgram} {base : ℕ} {a b : List ExactInstruction}
    (h : XContains P base (a ++ b)) : XContains P (base + a.length) b := by
  intro i hi
  have := h (a.length + i) (by simp; omega)
  rw [← Nat.add_assoc] at this
  rw [this, List.getElem?_append_right (by omega)]
  simp

theorem XContains.at {P : ExactProgram} {base : ℕ} {a : List ExactInstruction}
    (h : XContains P base a) (i : ℕ) (hi : i < a.length) : P[base + i]? = some a[i] := by
  rw [h i hi]; simp [hi]

theorem XContains.congr {P : ExactProgram} {b b' : ℕ} {c : List ExactInstruction}
    (h : XContains P b c) (e : b = b') : XContains P b' c := e ▸ h

theorem XSteps.congr {P : ExactProgram} {O : ExactQuery → ExactAnswer} {W : ℕ}
    {pc pc' pc'' : ℕ} {m m' : ExactMemory} {t t' : ℕ} {tr : List ExactQuery}
    (h : XSteps P O W pc m pc' m' t tr) (e1 : pc' = pc'') (e2 : t = t') :
    XSteps P O W pc m pc'' m' t' tr := e1 ▸ e2 ▸ h

theorem xjump_steps (cfg : Cfg) (P : ExactProgram) (O : ExactQuery → ExactAnswer) {K W : ℕ}
    (hK : K < 2 ^ W) (hK1 : 1 ≤ K)
    (base target : ℕ) (h : XContains P base (jumpCode cfg target)) (m : ExactMemory)
    (hm : MB K m) :
    XSteps P O W base m target (setJ cfg m) 4 [] := by
  have e0 := h.at 0 (by simp [jumpCode])
  have e1 := h.at 1 (by simp [jumpCode])
  have e2 := h.at 2 (by simp [jumpCode])
  have e3 := h.at 3 (by simp [jumpCode])
  simp only [jumpCode, List.getElem_cons_zero, List.getElem_cons_succ] at e0 e1 e2 e3
  have hne := cfg.hne
  have b1 : MB K ((XOp.one cfg.j1).eval m) := hm.upd _ _ (by norm_num; exact hK1)
  have b2 : MB K ((XOp.sub cfg.j2 cfg.j1 cfg.j1).eval ((XOp.one cfg.j1).eval m)) :=
    b1.upd _ _ (by simp)
  have b3 := (setJ_eq cfg m) ▸ hm.setJ hK1 cfg
  refine XSteps.scalar _ _ _ _ _ _ _ _ (.scalar (.one cfg.j1)) e0
    ((XOp.one cfg.j1).next base m) (hm.ib hK) (b1.ib hK) ?_
  refine XSteps.scalar _ _ _ _ _ _ _ _ (.scalar (.sub cfg.j2 cfg.j1 cfg.j1)) e1
    ((XOp.sub cfg.j2 cfg.j1 cfg.j1).next _ _) (b1.ib hK) (b2.ib hK) ?_
  refine XSteps.scalar _ _ _ _ _ _ _ _ (.scalar (.sub cfg.j2 cfg.j2 cfg.j1)) e2
    ((XOp.sub cfg.j2 cfg.j2 cfg.j1).next _ _) (b2.ib hK) (b3.ib hK) ?_
  have hneg : (setJ cfg m).integer cfg.j2 < 0 := by
    simp [setJ, upd_integer]
  rw [← setJ_eq]
  have := XSteps.scalar (P := P) (O := O) (W := W) (base + 3) target target (setJ cfg m)
    (setJ cfg m) (setJ cfg m) 0 []
    (.scalar (.bltz cfg.j2 target)) e3 (by simp [exactNext, exactScalarNext, hneg])
    ((hm.setJ hK1 cfg).ib hK) ((hm.setJ hK1 cfg).ib hK) (XSteps.refl _ _)
  simpa using this

theorem xbltz_taken {P : ExactProgram} {O : ExactQuery → ExactAnswer} {W : ℕ}
    {pc : ℕ} {c : ℤ} {l : ℕ} {m : ExactMemory} (h : P[pc]? = some (.scalar (.bltz c l)))
    (hc : m.integer c < 0) (hb : IntegerBounded W m) : XSteps P O W pc m l m 1 [] := by
  have := XSteps.scalar (P := P) (O := O) pc l l m m m 0 [] (.scalar (.bltz c l)) h
    (by simp [exactNext, exactScalarNext, hc]) hb hb (XSteps.refl _ _)
  simpa using this

theorem xbltz_not {P : ExactProgram} {O : ExactQuery → ExactAnswer} {W : ℕ}
    {pc : ℕ} {c : ℤ} {l : ℕ} {m : ExactMemory} (h : P[pc]? = some (.scalar (.bltz c l)))
    (hc : ¬ m.integer c < 0) (hb : IntegerBounded W m) : XSteps P O W pc m (pc + 1) m 1 [] := by
  have := XSteps.scalar (P := P) (O := O) pc (pc + 1) (pc + 1) m m m 0 [] (.scalar (.bltz c l)) h
    (by simp [exactNext, exactScalarNext, hc]) hb hb (XSteps.refl _ _)
  simpa using this

theorem xcbltz_taken {P : ExactProgram} {O : ExactQuery → ExactAnswer} {W : ℕ}
    {pc : ℕ} {c : ℤ} {l : ℕ} {m : ExactMemory} (h : P[pc]? = some (.capacityBltz c l))
    (hc : m.capacity c < 0) (hb : IntegerBounded W m) : XSteps P O W pc m l m 1 [] := by
  have := XSteps.scalar (P := P) (O := O) pc l l m m m 0 [] (.capacityBltz c l) h
    (by simp [exactNext, hc]) hb hb (XSteps.refl _ _)
  simpa using this

theorem xcbltz_not {P : ExactProgram} {O : ExactQuery → ExactAnswer} {W : ℕ}
    {pc : ℕ} {c : ℤ} {l : ℕ} {m : ExactMemory} (h : P[pc]? = some (.capacityBltz c l))
    (hc : ¬ m.capacity c < 0) (hb : IntegerBounded W m) : XSteps P O W pc m (pc + 1) m 1 [] := by
  have := XSteps.scalar (P := P) (O := O) pc (pc + 1) (pc + 1) m m m 0 [] (.capacityBltz c l) h
    (by simp [exactNext, hc]) hb hb (XSteps.refl _ _)
  simpa using this

theorem XStmt.steps (cfg : Cfg) {O : ExactQuery → ExactAnswer} {K W : ℕ} (hK : K < 2 ^ W)
    (hK1 : 1 ≤ K) {s : XStmt} {m m' : ExactMemory} {t : ℕ} {tr : List ExactQuery}
    (hex : XLExec cfg O K s m t tr m') :
    MB K m → ∀ (P : ExactProgram) (base : ℕ), XContains P base (s.code cfg base) →
      XSteps P O W base m (base + s.size) m' t tr := by
  induction hex with
  | skip m => intro _ P base _; simpa [XStmt.size] using XSteps.refl (P := P) (O := O) (W := W) base m
  | op o m hb =>
    intro hm P base hP
    have e := hP.at 0 (by simp [XStmt.code])
    simp only [XStmt.code, List.getElem_cons_zero, Nat.add_zero] at e
    have := XSteps.scalar (P := P) (O := O) (W := W) base (base + 1) (base + 1) m (o.eval m)
      (o.eval m) 0 [] o.toInstr e (o.next base m) (hm.ib hK) (hb.ib hK) (XSteps.refl _ _)
    simpa [XStmt.size] using this
  | flow q r m valid =>
    intro hm P base hP
    have e := hP.at 0 (by simp [XStmt.code])
    simp only [XStmt.code, List.getElem_cons_zero, Nat.add_zero] at e
    have := XSteps.flow (P := P) (O := O) (W := W) base (base + 1) m _ 0 [] q r e valid (hm.ib hK)
      (XSteps.refl _ _)
    simpa [XStmt.size] using this
  | seq a b m m1 m2 t1 t2 tr1 tr2 ha hb iha ihb =>
    intro hm P base hP
    simp only [XStmt.code] at hP
    have h1 := iha hm P base hP.left
    have h2 := ihb (ha.mb hK1 hm) P (base + a.size) (by
      have := hP.right; rwa [XStmt.code_length] at this)
    have := h1.trans h2
    simpa [XStmt.size, Nat.add_assoc] using this
  | iteT c a b m m' t tr hc ha iha =>
    intro hm P base hP
    simp only [XStmt.code] at hP
    have e := hP.left.left.left.at 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at e
    have h1 := xbltz_taken (O := O) e hc (hm.ib hK)
    have hA := hP.right.congr (b' := base + 1 + b.size + 4)
      (by simp [XStmt.code_length, jumpCode]; omega)
    have h2 := iha hm P (base + 1 + b.size + 4) hA
    have := h1.trans h2
    simp only [List.nil_append] at this
    refine XSteps.congr this ?_ ?_
    · simp [XStmt.size]; omega
    · omega
  | iteF c a b m m' t tr hc hb ihb =>
    intro hm P base hP
    simp only [XStmt.code] at hP
    have e := hP.left.left.left.at 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at e
    have h1 := xbltz_not (O := O) e hc (hm.ib hK)
    have hB := hP.left.left.right.congr (b' := base + 1) (by simp)
    have h2 := ihb hm P (base + 1) hB
    have hJ := hP.left.right.congr (b' := base + 1 + b.size) (by simp [XStmt.code_length]; omega)
    have h3 := xjump_steps cfg P O hK hK1 _ _ hJ m' (hb.mb hK1 hm)
    have := (h1.trans h2).trans h3
    simp only [List.nil_append, List.append_nil] at this
    refine XSteps.congr this ?_ ?_
    · simp [XStmt.size]; omega
    · omega
  | riteT c a b m m' t tr hc ha iha =>
    intro hm P base hP
    simp only [XStmt.code] at hP
    have e := hP.left.left.left.at 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at e
    have h1 := xcbltz_taken (O := O) e hc (hm.ib hK)
    have hA := hP.right.congr (b' := base + 1 + b.size + 4)
      (by simp [XStmt.code_length, jumpCode]; omega)
    have h2 := iha hm P (base + 1 + b.size + 4) hA
    have := h1.trans h2
    simp only [List.nil_append] at this
    refine XSteps.congr this ?_ ?_
    · simp [XStmt.size]; omega
    · omega
  | riteF c a b m m' t tr hc hb ihb =>
    intro hm P base hP
    simp only [XStmt.code] at hP
    have e := hP.left.left.left.at 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at e
    have h1 := xcbltz_not (O := O) e hc (hm.ib hK)
    have hB := hP.left.left.right.congr (b' := base + 1) (by simp)
    have h2 := ihb hm P (base + 1) hB
    have hJ := hP.left.right.congr (b' := base + 1 + b.size) (by simp [XStmt.code_length]; omega)
    have h3 := xjump_steps cfg P O hK hK1 _ _ hJ m' (hb.mb hK1 hm)
    have := (h1.trans h2).trans h3
    simp only [List.nil_append, List.append_nil] at this
    refine XSteps.congr this ?_ ?_
    · simp [XStmt.size]; omega
    · omega
  | loopF c body m hc =>
    intro hm P base hP
    simp only [XStmt.code] at hP
    have e := hP.left.left.left.at 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at e
    have h1 := xbltz_not (O := O) e hc (hm.ib hK)
    have hJ := hP.left.left.right.congr (b' := base + 1) (by simp)
    have h3 := xjump_steps cfg P O hK hK1 _ _ hJ m hm
    have := h1.trans h3
    simp only [List.nil_append, List.append_nil] at this
    refine XSteps.congr this ?_ ?_
    · simp [XStmt.size]; omega
    · omega
  | loopT c body m m1 m2 t1 t2 tr1 tr2 hc hb hrest ihb ihrest =>
    intro hm P base hP
    have hP0 := hP
    simp only [XStmt.code] at hP
    have e := hP.left.left.left.at 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at e
    have h1 := xbltz_taken (O := O) e hc (hm.ib hK)
    have hBd := hP.left.right.congr (b' := base + 5) (by simp [jumpCode])
    have h2 := ihb hm P (base + 5) hBd
    have hJ := hP.right.congr (b' := base + 5 + body.size)
      (by simp [jumpCode, XStmt.code_length]; omega)
    have hm1 := hb.mb hK1 hm
    have h3 := xjump_steps cfg P O hK hK1 _ base hJ m1 hm1
    have h4 := ihrest (hm1.setJ hK1 cfg) P base hP0
    have := ((h1.trans h2).trans h3).trans h4
    simp only [List.nil_append, List.append_nil] at this
    refine XSteps.congr this rfl ?_
    omega

theorem XStmt.prog_run (cfg : Cfg) {O : ExactQuery → ExactAnswer} {K W : ℕ} (hK : K < 2 ^ W)
    (hK1 : 1 ≤ K) {s : XStmt} {m m' : ExactMemory} {t : ℕ} {tr : List ExactQuery}
    (hex : XLExec cfg O K s m t tr m') (hm : MB K m) :
    ExactRun (s.prog cfg) O W 0 m (t + 1) tr m' := by
  have hC : XContains (s.prog cfg) 0 (s.code cfg 0) := by
    intro i hi; simp only [XStmt.prog, Nat.zero_add]; rw [List.getElem?_append_left hi]
  have h1 := XStmt.steps cfg hK hK1 hex hm (s.prog cfg) 0 hC
  have h2 : ExactRun (s.prog cfg) O W (0 + s.size) m' 1 [] m' := by
    apply ExactRun.halt
    · simp only [XStmt.prog, Nat.zero_add]
      rw [List.getElem?_append_right (by rw [XStmt.code_length])]
      simp [XStmt.code_length]
    · exact (hex.mb hK1 hm).ib hK
  simpa using h1.run h2

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact TrulySubcubicAPSP

def Tmp (a : ℤ) : Prop := -15 ≤ a ∧ a ≤ -1

theorem upd_upd (m : ExactMemory) (a v w : ℤ) : upd (upd m a v) a w = upd m a w := by
  simp only [upd, ExactMemory.mk.injEq, and_true]; funext x; split_ifs <;> rfl

theorem XLExec.op' {O : ExactQuery → ExactAnswer} {K : ℕ} (o : XOp) (m m' : ExactMemory)
    (he : o.eval m = m') (hb : MB K m') : XLExec xcfg O K (.op o) m 1 [] m' := by
  subst he; exact XLExec.op o m hb

theorem bnatF_fuel (dst : ℤ) : ∀ f g n : ℕ, n ≤ f → n ≤ g → bnatF dst f n = bnatF dst g n := by
  intro f
  induction f with
  | zero =>
    intro g n hf _
    have : n = 0 := by omega
    subst this; cases g <;> simp [bnatF]
  | succ f ih =>
    intro g n hf hg
    by_cases hn : n = 0
    · subst hn; cases g <;> simp [bnatF]
    · obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      simp only [bnatF, if_neg hn]
      rw [ih g' (n / 2) (by omega) (by omega)]

theorem bnat_zero (dst : ℤ) : bnat dst 0 = .op (.sub dst dst dst) := rfl

theorem bnat_succ (dst : ℤ) (k : ℕ) : bnat dst (k + 1) =
    if (k + 1) % 2 = 0 then .seq (bnat dst ((k + 1) / 2)) (.op (.add dst dst dst))
    else .seq (bnat dst ((k + 1) / 2)) (.seq (.op (.add dst dst dst)) (.op (.add dst dst TONE))) := by
  unfold bnat
  rw [bnatF, if_neg (Nat.succ_ne_zero k), bnatF_fuel dst k ((k + 1) / 2) ((k + 1) / 2) (by omega) le_rfl]

theorem bnat_exec (O : ExactQuery → ExactAnswer) (K : ℕ) (dst : ℤ) (hd : dst ≠ TONE) (n : ℕ)
    (hn : (n : ℤ) ≤ K) :
    ∀ m : ExactMemory, m.integer TONE = 1 → MB K m →
      XLExec xcfg O K (bnat dst n) m (bnat dst n).size [] (upd m dst n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hone hm
    have hK0 : (0 : ℤ) ≤ K := by positivity
    match n with
    | 0 =>
      rw [bnat_zero]
      refine XLExec.op' _ _ _ (by simp [XOp.eval]) (hm.upd _ _ (by simpa using hK0))
    | k + 1 =>
      have hlt : (k + 1) / 2 < k + 1 := by omega
      have hh : (((k + 1) / 2 : ℕ) : ℤ) ≤ K := by
        have : (k + 1) / 2 ≤ k + 1 := Nat.div_le_self _ _
        have : (((k + 1) / 2 : ℕ) : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by exact_mod_cast this
        omega
      have E := ih _ hlt hh m hone hm
      set h2 : ℤ := (((k + 1) / 2 : ℕ) : ℤ) with hh2
      have hcast : ((k + 1 : ℕ) : ℤ) = h2 + h2 ∨ ((k + 1 : ℕ) : ℤ) = h2 + h2 + 1 := by
        rw [hh2]; omega
      have hpos : 0 ≤ h2 := by rw [hh2]; positivity
      by_cases hev : (k + 1) % 2 = 0
      · rw [bnat_succ, if_pos hev]
        have hv : h2 + h2 = ((k + 1 : ℕ) : ℤ) := by rw [hh2]; omega
        have E2 := XLExec.op' (O := O) (K := K) (.add dst dst dst) (upd m dst h2)
          (upd m dst ((k + 1 : ℕ) : ℤ)) (by simp [XOp.eval, upd_upd, hv])
          (hm.upd _ _ (by rw [abs_le]; constructor <;> omega))
        have E3 := XLExec.seq _ _ _ _ _ _ _ _ _ E E2
        simpa [XStmt.size] using E3
      · rw [bnat_succ, if_neg hev]
        have hv : h2 + h2 + 1 = ((k + 1 : ℕ) : ℤ) := by rw [hh2]; omega
        have hd' : TONE ≠ dst := Ne.symm hd
        have E2 := XLExec.op' (O := O) (K := K) (.add dst dst dst) (upd m dst h2)
          (upd m dst (h2 + h2)) (by simp [XOp.eval, upd_upd])
          (hm.upd _ _ (by rw [abs_le]; constructor <;> omega))
        have E3 := XLExec.op' (O := O) (K := K) (.add dst dst TONE) (upd m dst (h2 + h2))
          (upd m dst ((k + 1 : ℕ) : ℤ)) (by simp [XOp.eval, upd_upd, hd', hone, hv])
          (hm.upd _ _ (by rw [abs_le]; constructor <;> omega))
        have E4 := XLExec.seq _ _ _ _ _ _ _ _ _ E (XLExec.seq _ _ _ _ _ _ _ _ _ E2 E3)
        simpa [XStmt.size, Nat.add_assoc] using E4

theorem bconst_exec (O : ExactQuery → ExactAnswer) {K : ℕ} (hK1 : 1 ≤ K) (dst : ℤ)
    (hd : dst ≠ TONE) (hdn : dst ≠ TN) (c : ℤ) (hc : |c| ≤ (K : ℤ)) (m : ExactMemory)
    (hm : MB K m) :
    ∃ m', XLExec xcfg O K (bconst dst c) m (bconst dst c).size [] m' ∧ m'.integer dst = c ∧
      (∀ x, x ≠ dst → x ≠ TONE → x ≠ TN → m'.integer x = m.integer x) ∧
      m'.capacity = m.capacity := by
  have hK1' : (1 : ℤ) ≤ K := by exact_mod_cast hK1
  have hm1 : MB K (upd m TONE 1) := hm.upd _ _ (by simpa using hK1')
  have E1 := XLExec.op' (O := O) (K := K) (.one TONE) m (upd m TONE 1) rfl hm1
  have h1 : (upd m TONE 1).integer TONE = 1 := by simp
  rw [abs_le] at hc
  by_cases hc0 : 0 ≤ c
  · simp only [bconst, if_pos hc0]
    have E2 := bnat_exec O K dst hd c.toNat (by omega) _ h1 hm1
    refine ⟨_, by simpa [XStmt.size] using XLExec.seq _ _ _ _ _ _ _ _ _ E1 E2, ?_, ?_, ?_⟩
    · simp; omega
    · intro x h1 h2 _; simp [h1, h2]
    · rfl
  · simp only [bconst, if_neg hc0]
    have E2 := bnat_exec O K dst hd (-c).toNat (by omega) _ h1 hm1
    set m2 := upd (upd m TONE 1) dst ((-c).toNat : ℤ)
    have hm2 : MB K m2 := hm1.upd _ _ (by rw [abs_le]; constructor <;> omega)
    have E3 := XLExec.op' (O := O) (K := K) (.sub TN TN TN) m2 (upd m2 TN 0)
      (by simp [XOp.eval]) (hm2.upd _ _ (by simp))
    have E4 := XLExec.op' (O := O) (K := K) (.sub dst TN dst) (upd m2 TN 0) (upd (upd m2 TN 0) dst c)
      (by simp only [XOp.eval]; congr 1; simp [hdn, m2]; omega)
      ((hm2.upd _ _ (by simp)).upd _ _ (by rw [abs_le]; constructor <;> omega))
    have E5 := XLExec.seq _ _ _ _ _ _ _ _ _ E1 (XLExec.seq _ _ _ _ _ _ _ _ _ E2
      (XLExec.seq _ _ _ _ _ _ _ _ _ E3 E4))
    refine ⟨_, by simpa [XStmt.size] using E5, ?_, ?_, ?_⟩
    · simp
    · intro x h1 h2 h3
      simp [h1, h2, h3, m2]
    · rfl

theorem bconst_size_indep (d d' : ℤ) (c : ℤ) : (bconst d c).size = (bconst d' c).size := by
  have hn : ∀ n : ℕ, (bnat d n).size = (bnat d' n).size := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => simp [bnat_zero, XStmt.size]
      | k + 1 =>
        rw [bnat_succ, bnat_succ]
        split_ifs <;> simp [XStmt.size, ih ((k + 1) / 2) (by omega)]
  unfold bconst; split_ifs <;> simp [XStmt.size, hn]

def Rep (m : ExactMemory) (A : XSt) : Prop :=
  (∀ x, m.integer (vaddr x) = A.v x) ∧ (∀ t k, m.integer (aaddr t k) = A.a t k) ∧
    (∀ n : ℕ, m.integer n = A.e n) ∧ (∀ x, m.capacity (cvaddr x) = A.c x) ∧
    (∀ n : ℕ, m.capacity n = A.f n)

theorem vaddr_ne_aaddr (x : Fin NV) (t : Fin NA) (k : ℕ) : vaddr x ≠ aaddr t k := by
  unfold vaddr aaddr; have : (x : ℕ) < 64 := x.isLt; omega
theorem vaddr_ne_nat (x : Fin NV) (n : ℕ) : vaddr x ≠ (n : ℤ) := by unfold vaddr; omega
theorem aaddr_ne_nat (t : Fin NA) (k n : ℕ) : aaddr t k ≠ (n : ℤ) := by unfold aaddr; omega
theorem cvaddr_ne_nat (x : Fin NC) (n : ℕ) : cvaddr x ≠ (n : ℤ) := by unfold cvaddr; omega
theorem vaddr_inj {x y : Fin NV} (h : vaddr x = vaddr y) : x = y := by
  unfold vaddr at h; ext; omega
theorem cvaddr_inj {x y : Fin NC} (h : cvaddr x = cvaddr y) : x = y := by
  unfold cvaddr at h; ext; omega
theorem aaddr_inj {t s : Fin NA} {k l : ℕ} (h : aaddr t k = aaddr s l) : t = s ∧ k = l := by
  unfold aaddr at h; have : (t : ℕ) < 32 := t.isLt; have : (s : ℕ) < 32 := s.isLt
  constructor
  · ext; omega
  · omega
theorem tmp_ne_vaddr {a : ℤ} (h : Tmp a) (x : Fin NV) : a ≠ vaddr x := by
  unfold Tmp at h; unfold vaddr; omega
theorem tmp_ne_aaddr {a : ℤ} (h : Tmp a) (t : Fin NA) (k : ℕ) : a ≠ aaddr t k := by
  unfold Tmp at h; unfold aaddr; omega
theorem tmp_ne_nat {a : ℤ} (h : Tmp a) (n : ℕ) : a ≠ (n : ℤ) := by unfold Tmp at h; omega

theorem Rep.of_eq {m m' : ExactMemory} {A : XSt} (h : Rep m A)
    (hm : ∀ x, ¬ Tmp x → m'.integer x = m.integer x) (hc : m'.capacity = m.capacity) :
    Rep m' A := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun x => ?_, fun t k => ?_, fun n => ?_, fun x => ?_, fun n => ?_⟩
  · rw [hm _ (fun h => tmp_ne_vaddr h x rfl), h1]
  · rw [hm _ (fun h => tmp_ne_aaddr h t k rfl), h2]
  · rw [hm _ (fun h => tmp_ne_nat h n rfl), h3]
  · rw [hc, h4]
  · rw [hc, h5]

theorem Rep.tmp {m : ExactMemory} {A : XSt} (h : Rep m A) {a : ℤ} (ha : Tmp a)
    (w : ℤ) : Rep (upd m a w) A :=
  h.of_eq (fun x hx => by simp only [upd_integer]; rw [if_neg]; rintro rfl; exact hx ha) rfl

theorem Rep.jump {m : ExactMemory} {A : XSt} (h : Rep m A) : Rep (setJ xcfg m) A := by
  unfold setJ
  exact ((h.tmp (by unfold Tmp xcfg; decide) _).tmp (by unfold Tmp xcfg; decide) _).tmp
    (by unfold Tmp xcfg; decide) _

theorem Rep.setv {m : ExactMemory} {A : XSt} (h : Rep m A) (x : Fin NV) (w : ℤ) :
    Rep (upd m (vaddr x) w) (A.setv x w) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun y => ?_, fun t k => ?_, fun n => ?_, h4, h5⟩
  · simp only [upd_integer, XSt.setv_v]
    by_cases hy : y = x
    · subst hy; simp
    · rw [if_neg (fun e => hy (vaddr_inj e)), if_neg hy, h1]
  · simp only [upd_integer, XSt.setv_a]; rw [if_neg (fun e => vaddr_ne_aaddr x t k e.symm), h2]
  · simp only [upd_integer, XSt.setv_e]; rw [if_neg (fun e => vaddr_ne_nat x n e.symm), h3]

theorem Rep.seta {m : ExactMemory} {A : XSt} (h : Rep m A) (t : Fin NA) (k : ℕ)
    (w : ℤ) : Rep (upd m (aaddr t k) w) (A.seta t k w) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun y => ?_, fun s l => ?_, fun n => ?_, h4, h5⟩
  · simp only [upd_integer, XSt.seta_v]; rw [if_neg (vaddr_ne_aaddr y t k), h1]
  · simp only [upd_integer, XSt.seta_a]
    by_cases hs : s = t ∧ l = k
    · obtain ⟨rfl, rfl⟩ := hs; simp
    · rw [if_neg (fun e => hs (aaddr_inj e)), if_neg hs, h2]
  · simp only [upd_integer, XSt.seta_e]; rw [if_neg (fun e => aaddr_ne_nat t k n e.symm), h3]

theorem Rep.sete {m : ExactMemory} {A : XSt} (h : Rep m A) (n : ℕ)
    (w : ℤ) : Rep (upd m (n : ℤ) w) (A.sete n w) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun y => ?_, fun s l => ?_, fun p => ?_, h4, h5⟩
  · simp only [upd_integer, XSt.sete_v]; rw [if_neg (vaddr_ne_nat y n), h1]
  · simp only [upd_integer, XSt.sete_a]; rw [if_neg (aaddr_ne_nat s l n), h2]
  · simp only [upd_integer, XSt.sete_e]
    by_cases hp : p = n
    · subst hp; simp
    · rw [if_neg (fun e => hp (by exact_mod_cast e)), if_neg hp, h3]

theorem Rep.setc {m : ExactMemory} {A : XSt} (h : Rep m A) (x : Fin NC) (w : ℝ) :
    Rep (cupd m (cvaddr x) w) (A.setc x w) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, fun y => ?_, fun n => ?_⟩
  · simp only [cupd_capacity, XSt.setc_c]
    by_cases hy : y = x
    · subst hy; simp
    · rw [if_neg (fun e => hy (cvaddr_inj e)), if_neg hy, h4]
  · simp only [cupd_capacity, XSt.setc_f]; rw [if_neg (fun e => cvaddr_ne_nat x n e.symm), h5]

theorem Rep.setf {m : ExactMemory} {A : XSt} (h : Rep m A) (n : ℕ)
    (w : ℝ) : Rep (cupd m (n : ℤ) w) (A.setf n w) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, fun y => ?_, fun p => ?_⟩
  · simp only [cupd_capacity, XSt.setf_c]; rw [if_neg (cvaddr_ne_nat y n), h4]
  · simp only [cupd_capacity, XSt.setf_f]
    by_cases hp : p = n
    · subst hp; simp
    · rw [if_neg (fun e => hp (by exact_mod_cast e)), if_neg hp, h5]

theorem Rep.mb_v {m : ExactMemory} {A : XSt} {K : ℕ} (h : Rep m A) (hm : MB K m) (x : Fin NV) :
    |A.v x| ≤ (K : ℤ) := by rw [← h.1]; exact hm _

theorem readQuery_rep {m : ExactMemory} {A : XSt} (h : Rep m A) (q : Fin NV)
    (hq : 0 ≤ A.v q) : readExactQuery m (vaddr q) = readX A (A.v q).toNat := by
  obtain ⟨h1, -, h3, -, h5⟩ := h
  set N := (A.v q).toNat
  have hb : m.integer (vaddr q) = (N : ℤ) := by rw [h1]; omega
  unfold readExactQuery readX
  simp only [hb]
  have e0 : m.integer (N : ℤ) = A.e N := h3 _
  have k1 : m.integer ((N : ℤ) + 1) = A.e (N + 1) := by rw [← h3]; push_cast; rfl
  have k2 : m.integer ((N : ℤ) + 2) = A.e (N + 2) := by rw [← h3]; push_cast; rfl
  have k3 : m.integer ((N : ℤ) + 3) = A.e (N + 3) := by rw [← h3]; push_cast; rfl
  have e4 : ∀ i : ℕ, m.integer ((N : ℤ) + 4 + 3 * (i : ℤ)) = A.e (N + 4 + 3 * i) := fun i => by
    rw [← h3]; push_cast; rfl
  have e5 : ∀ i : ℕ, m.integer ((N : ℤ) + 5 + 3 * (i : ℤ)) = A.e (N + 5 + 3 * i) := fun i => by
    rw [← h3]; push_cast; rfl
  have e6 : ∀ i : ℕ, m.capacity ((N : ℤ) + 6 + 3 * (i : ℤ)) = A.f (N + 6 + 3 * i) := fun i => by
    rw [← h5]; push_cast; rfl
  have hl : ∀ c : ℕ, (do let a ← List.range c; pure (a:ℤ) : List ℤ) =
      (List.range c).map (fun a : ℕ => (a:ℤ)) := by
    intro c; simp only [List.pure_def, List.bind_eq_flatMap]
    induction (List.range c) <;> simp_all
  simp only [hl, List.map_map, Function.comp_def, e0, k1, k2, k3, e4, e5, e6]

theorem Rep.write {m : ExactMemory} {A : XSt} (h : Rep m A) (b : ℕ)
    (Q : ExactQuery) (Ans : ExactAnswer) :
    Rep (writeExactAnswer m (b : ℤ) Q Ans) (writeX A b Q Ans) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun y => ?_, fun s l => ?_, fun p => ?_, fun y => ?_, fun p => ?_⟩
  · unfold writeExactAnswer writeX; simp only
    rw [if_neg (by unfold vaddr; omega), h1]
  · unfold writeExactAnswer writeX; simp only
    rw [if_neg (by unfold aaddr; omega), h2]
  · unfold writeExactAnswer writeX; simp only
    have c1 : ((p : ℤ) - b).toNat = p - b := by omega
    by_cases a1 : b ≤ p ∧ p < b + Q.graph.vertices.card
    · rw [if_pos (by omega), if_pos a1, c1]
    · rw [if_neg (by omega), if_neg a1, h3]
  · unfold writeExactAnswer writeX; simp only
    rw [if_neg (by unfold cvaddr; omega), h4]
  · unfold writeExactAnswer writeX; simp only
    have c1 : ((p : ℤ) - b).toNat = p - b := by omega
    by_cases a1 : b ≤ p ∧ p < b + Q.graph.arcs.length
    · rw [if_pos (by omega), if_pos a1, c1]
    · rw [if_neg (by omega), if_neg a1, h5]

theorem addrCode_exec (O : ExactQuery → ExactAnswer) {K : ℕ} (hK1 : 1 ≤ K) (m : ExactMemory)
    (A : XSt) (h : Rep m A) (hm : MB K m) (t : Fin NA) (i : Fin NV) (hw : IWin K (A.v i)) :
    ∃ m', XLExec xcfg O K (addrCode t i) m (addrCode t i).size [] m' ∧ Rep m' A ∧
      m'.integer TB = aaddr t (A.v i).toNat := by
  unfold IWin at hw
  have ht : (t : ℤ) < 32 := by have : (t : ℕ) < 32 := t.isLt; omega
  have ht0 : (0 : ℤ) ≤ t := by positivity
  obtain ⟨m1, E1, v1, o1, c1⟩ := bconst_exec O hK1 TA (by decide) (by decide) 32
    (by rw [abs_le]; constructor <;> omega) m hm
  have hm1 := E1.mb hK1 hm
  have hTmpA : Tmp TA := by unfold Tmp TA; decide
  have hTmpB : Tmp TB := by unfold Tmp TB; decide
  have hR1 : Rep m1 A := h.of_eq (fun x hx => by
    apply o1 <;> rintro rfl <;> exact hx (by simp [Tmp, TA, TONE, TN])) c1
  set m2 := upd m1 TA (32 * A.v i)
  have E2 := XLExec.op' (O := O) (K := K) (.mul TA TA (vaddr i)) m1 m2
    (by simp only [XOp.eval, v1, hR1.1]; rfl)
    (hm1.upd _ _ (by rw [abs_le]; constructor <;> omega))
  have hm2 := E2.mb hK1 hm1
  obtain ⟨m3, E3, v3, o3, c3⟩ := bconst_exec O hK1 TB (by decide) (by decide) (-(100 + (t : ℤ)))
    (by rw [abs_le]; constructor <;> omega) m2 hm2
  have hm3 := E3.mb hK1 hm2
  have hR2 : Rep m2 A := hR1.tmp hTmpA _
  have hR3 : Rep m3 A := hR2.of_eq (fun x hx => by
    apply o3 <;> rintro rfl <;> exact hx (by simp [Tmp, TB, TONE, TN])) c3
  have a3 : m3.integer TA = 32 * A.v i := by
    rw [o3 TA (by decide) (by decide) (by decide)]; simp [m2]
  have hval : -(100 + (t : ℤ)) - 32 * A.v i = aaddr t (A.v i).toNat := by
    unfold aaddr; omega
  have E4 := XLExec.op' (O := O) (K := K) (.sub TB TB TA) m3 (upd m3 TB (aaddr t (A.v i).toNat))
    (by simp only [XOp.eval, v3, a3, hval])
    (hm3.upd _ _ (by unfold aaddr; rw [abs_le]; constructor <;> omega))
  have E := XLExec.seq _ _ _ _ _ _ _ _ _ E1 (XLExec.seq _ _ _ _ _ _ _ _ _ E2
    (XLExec.seq _ _ _ _ _ _ _ _ _ E3 E4))
  simp only [List.append_nil] at E
  have hs : (addrCode t i).size = (bconst TA 32).size +
      (1 + ((bconst TB (-(100 + (t : ℤ)))).size + 1)) := by simp [addrCode, XStmt.size]
  refine ⟨_, by rw [hs]; exact E, hR3.tmp hTmpB _, by simp⟩

theorem XExec.sim {K : ℕ} (hK1 : 1 ≤ K) {O : ExactQuery → ExactAnswer} {s : XS} {A A' : XSt}
    {t : ℕ} {tr : List ExactQuery} (h : XExec K O s A t tr A') :
    ∀ m, Rep m A → MB K m → ∃ m', XLExec xcfg O K s.compile m t tr m' ∧ Rep m' A' := by
  induction h with
  | skip A => intro m hm _; exact ⟨m, XLExec.skip m, hm⟩
  | setc x c A hc =>
    intro m hm hb
    obtain ⟨m', E, v, o, cc⟩ := bconst_exec O hK1 (vaddr x) (by unfold vaddr TONE; omega)
      (by unfold vaddr TN; omega) c hc m hb
    refine ⟨m', by rw [cC, bconst_size_indep 0 (vaddr x)]; exact E, ?_⟩
    have hR : Rep (upd m' (vaddr x) (m.integer (vaddr x))) A := by
      refine hm.of_eq (fun y hy => ?_) cc
      simp only [upd_integer]; split_ifs with e
      · rw [e]
      · exact o y e (by rintro rfl; exact hy (by simp [Tmp, TONE]))
          (by rintro rfl; exact hy (by simp [Tmp, TN]))
    have := hR.setv x c
    rw [upd_upd] at this
    refine this.of_eq (fun y _ => ?_) rfl
    simp only [upd_integer]; split_ifs with e
    · rw [e, v]
    · rfl
  | mov x y A =>
    intro m hm hb
    have hT : Tmp TA := by unfold Tmp TA; decide
    have E1 := XLExec.op' (O := O) (K := K) (.sub TA TA TA) m (upd m TA 0) (by simp [XOp.eval])
      (hb.upd _ _ (by simp))
    have hb1 := E1.mb hK1 hb
    have hR1 := hm.tmp hT 0
    have E2 := XLExec.op' (O := O) (K := K) (.add (vaddr x) (vaddr y) TA) (upd m TA 0)
      (upd (upd m TA 0) (vaddr x) (A.v y))
      (by simp only [XOp.eval]; rw [hR1.1 y]; simp)
      (hb1.upd _ _ (hm.mb_v hb y))
    exact ⟨_, by simpa [XS.compile] using XLExec.seq _ _ _ _ _ _ _ _ _ E1 E2, hR1.setv x _⟩
  | add x y z A hc =>
    intro m hm hb
    refine ⟨_, XLExec.op' (O := O) (K := K) _ m (upd m (vaddr x) (A.v y + A.v z))
      (by simp only [XOp.eval, hm.1]) (hb.upd _ _ hc), hm.setv x _⟩
  | sub x y z A hc =>
    intro m hm hb
    refine ⟨_, XLExec.op' (O := O) (K := K) _ m (upd m (vaddr x) (A.v y - A.v z))
      (by simp only [XOp.eval, hm.1]) (hb.upd _ _ hc), hm.setv x _⟩
  | mul x y z A hc =>
    intro m hm hb
    refine ⟨_, XLExec.op' (O := O) (K := K) _ m (upd m (vaddr x) (A.v y * A.v z))
      (by simp only [XOp.eval, hm.1]) (hb.upd _ _ hc), hm.setv x _⟩
  | aget x t i A hw =>
    intro m hm hb
    obtain ⟨m1, E1, R1, hTB⟩ := addrCode_exec O hK1 m A hm hb t i hw
    have hb1 := E1.mb hK1 hb
    have E2 := XLExec.op' (O := O) (K := K) (.load (vaddr x) TB) m1
      (upd m1 (vaddr x) (A.a t (A.v i).toNat)) (by simp only [XOp.eval, hTB, R1.2.1])
      (hb1.upd _ _ (by rw [← R1.2.1]; exact hb1 _))
    have E := XLExec.seq _ _ _ _ _ _ _ _ _ E1 E2
    refine ⟨_, by rw [cA, show (addrCode t 0).size = (addrCode t i).size by
      simp [addrCode, XStmt.size]]; simpa [XS.compile] using E, R1.setv x _⟩
  | aset t i y A hw =>
    intro m hm hb
    obtain ⟨m1, E1, R1, hTB⟩ := addrCode_exec O hK1 m A hm hb t i hw
    have hb1 := E1.mb hK1 hb
    have E2 := XLExec.op' (O := O) (K := K) (.store TB (vaddr y)) m1
      (upd m1 (aaddr t (A.v i).toNat) (A.v y)) (by simp only [XOp.eval, hTB, R1.1])
      (hb1.upd _ _ (R1.mb_v hb1 y))
    have E := XLExec.seq _ _ _ _ _ _ _ _ _ E1 E2
    refine ⟨_, by rw [cA, show (addrCode t 0).size = (addrCode t i).size by
      simp [addrCode, XStmt.size]]; simpa [XS.compile] using E, R1.seta t _ _⟩
  | eget x p A h0 =>
    intro m hm hb
    have : m.integer (A.v p) = A.e (A.v p).toNat := by
      rw [← hm.2.2.1]; congr 1; omega
    refine ⟨_, XLExec.op' (O := O) (K := K) _ m (upd m (vaddr x) (A.e (A.v p).toNat))
      (by simp only [XOp.eval, hm.1, this]) (hb.upd _ _ (by rw [← this]; exact hb _)), hm.setv x _⟩
  | eset p y A h0 =>
    intro m hm hb
    have : A.v p = (((A.v p).toNat : ℕ) : ℤ) := by omega
    refine ⟨_, XLExec.op' (O := O) (K := K) _ m (upd m (((A.v p).toNat : ℕ) : ℤ) (A.v y))
      (by simp only [XOp.eval, hm.1]; rw [← this]) (hb.upd _ _ (hm.mb_v hb y)), hm.sete _ _⟩
  | rone x A =>
    intro m hm hb
    exact ⟨_, XLExec.op' (O := O) (K := K) _ m (cupd m (cvaddr x) 1) rfl (hb.cupd _ _),
      hm.setc x _⟩
  | radd x y z A =>
    intro m hm hb
    exact ⟨_, XLExec.op' (O := O) (K := K) _ m (cupd m (cvaddr x) (A.c y + A.c z))
      (by simp only [XOp.eval, hm.2.2.2.1]) (hb.cupd _ _), hm.setc x _⟩
  | rsub x y z A =>
    intro m hm hb
    exact ⟨_, XLExec.op' (O := O) (K := K) _ m (cupd m (cvaddr x) (A.c y - A.c z))
      (by simp only [XOp.eval, hm.2.2.2.1]) (hb.cupd _ _), hm.setc x _⟩
  | rmul x y z A =>
    intro m hm hb
    exact ⟨_, XLExec.op' (O := O) (K := K) _ m (cupd m (cvaddr x) (A.c y * A.c z))
      (by simp only [XOp.eval, hm.2.2.2.1]) (hb.cupd _ _), hm.setc x _⟩
  | fget x p A h0 =>
    intro m hm hb
    have : m.capacity (A.v p) = A.f (A.v p).toNat := by
      rw [← hm.2.2.2.2]; congr 1; omega
    exact ⟨_, XLExec.op' (O := O) (K := K) _ m (cupd m (cvaddr x) (A.f (A.v p).toNat))
      (by simp only [XOp.eval, hm.1, this]) (hb.cupd _ _), hm.setc x _⟩
  | fset p x A h0 =>
    intro m hm hb
    have : A.v p = (((A.v p).toNat : ℕ) : ℤ) := by omega
    exact ⟨_, XLExec.op' (O := O) (K := K) _ m (cupd m (((A.v p).toNat : ℕ) : ℤ) (A.c x))
      (by simp only [XOp.eval, hm.1, hm.2.2.2.1]; rw [← this]) (hb.cupd _ _), hm.setf _ _⟩
  | flow q r A hq hr valid =>
    intro m hm hb
    have hrq := readQuery_rep hm q hq
    have E := XLExec.flow (cfg := xcfg) (O := O) (K := K) (vaddr q) (vaddr r) m
      (by rw [hrq]; exact valid)
    rw [hrq] at E
    have : m.integer (vaddr r) = (((A.v r).toNat : ℕ) : ℤ) := by rw [hm.1]; omega
    rw [this] at E
    exact ⟨_, E, hm.write _ _ _⟩
  | seq a b A A1 A2 t1 t2 tr1 tr2 _ _ iha ihb =>
    intro m hm hb
    obtain ⟨m1, E1, R1⟩ := iha m hm hb
    obtain ⟨m2, E2, R2⟩ := ihb m1 R1 (E1.mb hK1 hb)
    exact ⟨m2, XLExec.seq _ _ _ _ _ _ _ _ _ E1 E2, R2⟩
  | iteT c a b A A' t tr hc _ ih =>
    intro m hm hb
    obtain ⟨m1, E1, R1⟩ := ih m hm hb
    exact ⟨m1, XLExec.iteT _ _ _ _ _ _ _ (by rw [hm.1]; exact hc) E1, R1⟩
  | iteF c a b A A' t tr hc _ ih =>
    intro m hm hb
    obtain ⟨m1, E1, R1⟩ := ih m hm hb
    exact ⟨_, XLExec.iteF _ _ _ _ _ _ _ (by rw [hm.1]; exact hc) E1, R1.jump⟩
  | riteT c a b A A' t tr hc _ ih =>
    intro m hm hb
    obtain ⟨m1, E1, R1⟩ := ih m hm hb
    exact ⟨m1, XLExec.riteT _ _ _ _ _ _ _ (by rw [hm.2.2.2.1]; exact hc) E1, R1⟩
  | riteF c a b A A' t tr hc _ ih =>
    intro m hm hb
    obtain ⟨m1, E1, R1⟩ := ih m hm hb
    exact ⟨_, XLExec.riteF _ _ _ _ _ _ _ (by rw [hm.2.2.2.1]; exact hc) E1, R1.jump⟩
  | loopF c body A hc =>
    intro m hm _
    exact ⟨_, XLExec.loopF _ _ _ (by rw [hm.1]; exact hc), hm.jump⟩
  | loopT c body A A1 A2 t1 t2 tr1 tr2 hc _ _ ihb ihr =>
    intro m hm hb
    obtain ⟨m1, E1, R1⟩ := ihb m hm hb
    obtain ⟨m2, E2, R2⟩ := ihr _ R1.jump ((E1.mb hK1 hb).setJ hK1 xcfg)
    exact ⟨m2, XLExec.loopT _ _ _ _ _ _ _ _ _ (by rw [hm.1]; exact hc) E1 E2, R2⟩

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact TrulySubcubicAPSP

def X0 (m0 : ExactMemory) : XSt :=
  ⟨fun _ => 0, fun _ _ => 0, fun n => m0.integer n, fun _ => 0, fun n => m0.capacity n⟩

theorem rep_X0 (m0 : ExactMemory) (hneg : ∀ a : ℤ, a < 0 → m0.integer a = 0 ∧ m0.capacity a = 0) :
    Rep m0 (X0 m0) := by
  refine ⟨fun x => ?_, fun t k => ?_, fun n => rfl, fun x => ?_, fun n => rfl⟩
  · exact (hneg _ (by unfold vaddr; omega)).1
  · exact (hneg _ (by unfold aaddr; omega)).1
  · exact (hneg _ (by unfold cvaddr; omega)).2

theorem xrun_of_xexec_exact {K W : ℕ} (hK : K < 2 ^ W) (hK1 : 1 ≤ K)
    (O : ExactQuery → ExactAnswer) (s : XS)
    (m0 : ExactMemory) (hneg : ∀ a : ℤ, a < 0 → m0.integer a = 0 ∧ m0.capacity a = 0)
    (hb0 : ∀ a, |m0.integer a| ≤ (K : ℤ))
    {t : ℕ} {tr : List ExactQuery} {A' : XSt} (h : XExec K O s (X0 m0) t tr A') :
    ∃ out, ExactRun (s.compile.prog xcfg) O W 0 m0 (t + 1) tr out ∧
      ∀ n : ℕ, out.integer n = A'.e n ∧ out.capacity n = A'.f n := by
  obtain ⟨m', E, R'⟩ := XExec.sim hK1 h m0 (rep_X0 m0 hneg) hb0
  exact ⟨m', XStmt.prog_run xcfg hK hK1 E hb0, fun n => ⟨R'.2.2.1 n, R'.2.2.2.2 n⟩⟩

theorem xrun_of_xexec {K W : ℕ} (hK : K < 2 ^ W) (hK1 : 1 ≤ K) (O : ExactQuery → ExactAnswer)
    (s : XS) (m0 : ExactMemory) (hneg : ∀ a : ℤ, a < 0 → m0.integer a = 0 ∧ m0.capacity a = 0)
    (hb0 : ∀ a, |m0.integer a| ≤ (K : ℤ))
    {t : ℕ} {tr : List ExactQuery} {A' : XSt} (h : XExec K O s (X0 m0) t tr A') :
    ∃ out t', t' ≤ t + 1 ∧ ExactRun (s.compile.prog xcfg) O W 0 m0 t' tr out ∧
      ∀ n : ℕ, out.integer n = A'.e n ∧ out.capacity n = A'.f n := by
  obtain ⟨out, E, H⟩ := xrun_of_xexec_exact hK hK1 O s m0 hneg hb0 h
  exact ⟨out, t + 1, le_rfl, E, H⟩

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

structure Node where
  k : ℕ
  rt : ℕ
  arcs : List Arc
  J : List ℕ
  phi : List ℕ

def Node.net (nd : Node) : Network := ⟨Finset.range nd.k, nd.arcs⟩

def Node.ph (nd : Node) (x : ℕ) : ℕ := nd.phi.getD x 0

def subL (J : List ℕ) (lo hi : ℕ) : List ℕ := (J.drop lo).take (hi - lo)

def Node.half1 (nd : Node) : List ℕ := subL nd.J 0 (nd.J.length / 2)
def Node.half2 (nd : Node) : List ℕ := subL nd.J (nd.J.length / 2) nd.J.length

noncomputable def encQ (nd : Node) (H : List ℕ) (U : ℝ) : ExactQuery :=
  ⟨⟨Finset.range (nd.k + 1), nd.arcs ++ H.map (fun t => ⟨t, nd.k, U⟩)⟩, nd.rt, nd.k⟩

def leafQ (nd : Node) (t : ℕ) : ExactQuery := ⟨nd.net, nd.rt, t⟩

def rank (S : Finset ℕ) (x : ℕ) : ℕ := ((List.range x).filter (· ∈ S)).length

def Node.child (nd : Node) (H : List ℕ) (S : Finset ℕ) : Node :=
  let B := (List.range nd.k).filter (· ∈ S)
  { k := B.length + 1
    rt := B.length
    arcs := (nd.arcs.filter (fun e => e.head ∈ S ∧ e.head < nd.k)).map (fun e =>
      ⟨if e.tail ∈ S ∧ e.tail < nd.k then rank S e.tail else B.length, rank S e.head, e.capacity⟩)
    J := (H.filter (fun t => t ∈ S ∧ t < nd.k)).map (rank S)
    phi := B.map nd.ph ++ [nd.ph nd.rt] }

noncomputable def leafCut (nd : Node) (S : Finset ℕ) : ℝ :=
  (nd.arcs.map (fun e => if e.head ∈ S ∧ e.tail ∉ S then e.capacity else 0)).sum

noncomputable def rootNode (G : Network) (r : ℕ) (J : Finset ℕ) : Node :=
  ⟨G.vertices.card, r, G.arcs, J.toList, List.range G.vertices.card⟩

theorem child_J_length_le (nd : Node) (H : List ℕ) (S : Finset ℕ) :
    (nd.child H S).J.length ≤ H.length := by
  simp only [Node.child, List.length_map]; exact List.length_filter_le _ _

theorem half1_length_lt (nd : Node) (h : 2 ≤ nd.J.length) : nd.half1.length < nd.J.length := by
  simp only [Node.half1, subL, List.drop_zero, List.length_take]; omega

theorem half2_length_lt (nd : Node) (h : 2 ≤ nd.J.length) : nd.half2.length < nd.J.length := by
  simp only [Node.half2, subL, List.length_take, List.length_drop]; omega

noncomputable def treeC (O : ExactQuery → ExactAnswer) (U : ℝ) (w : ℕ) (nd : Node) : ℕ :=
  if h : nd.J.length ≤ 1 then (leafQ nd (nd.J.headD 0)).graph.size + w
  else
    ((encQ nd nd.half1 U).graph.size + w +
      (if (nd.child nd.half1 (O (encQ nd nd.half1 U)).shore).J = [] then 0
       else treeC O U w (nd.child nd.half1 (O (encQ nd nd.half1 U)).shore))) +
    ((encQ nd nd.half2 U).graph.size + w +
      (if (nd.child nd.half2 (O (encQ nd nd.half2 U)).shore).J = [] then 0
       else treeC O U w (nd.child nd.half2 (O (encQ nd nd.half2 U)).shore)))
termination_by nd.J.length
decreasing_by
  · exact lt_of_le_of_lt (child_J_length_le _ _ _) (half1_length_lt nd (by omega))
  · exact lt_of_le_of_lt (child_J_length_le _ _ _) (half2_length_lt nd (by omega))

def NodeWF (N M NJ : ℕ) (nd : Node) : Prop :=
  nd.rt < nd.k ∧ (∀ e ∈ nd.arcs, e.tail < nd.k ∧ e.head < nd.k ∧ 0 ≤ e.capacity) ∧
  nd.J.Nodup ∧ (∀ t ∈ nd.J, t < nd.k ∧ t ≠ nd.rt) ∧ nd.phi.length = nd.k ∧
  (∀ x ∈ nd.phi, x < N) ∧ nd.k ≤ N ∧ nd.arcs.length ≤ M ∧ nd.J.length ≤ NJ

def nodeSize (nd : Node) : ℕ := 5 + 3 * nd.arcs.length + nd.J.length + nd.k
def jBase (p : ℕ) (nd : Node) : ℕ := p + 5 + 3 * nd.arcs.length
def phBase (p : ℕ) (nd : Node) : ℕ := jBase p nd + nd.J.length

structure NodeAt (A : XSt) (p : ℕ) (nd : Node) : Prop where
  hk : A.e p = nd.k
  hm : A.e (p + 1) = nd.arcs.length
  hrt : A.e (p + 2) = nd.rt
  hnj : A.e (p + 4 + 3 * nd.arcs.length) = nd.J.length
  harc : ∀ i, i < nd.arcs.length →
    A.e (p + 4 + 3 * i) = ((nd.arcs.getD i default).tail : ℤ) ∧
    A.e (p + 5 + 3 * i) = ((nd.arcs.getD i default).head : ℤ) ∧
    A.f (p + 6 + 3 * i) = (nd.arcs.getD i default).capacity
  hJ : ∀ j, j < nd.J.length → A.e (jBase p nd + j) = (nd.J.getD j 0 : ℤ)
  hph : ∀ x, x < nd.k → A.e (phBase p nd + x) = (nd.ph x : ℤ)

theorem NodeAt.frame {A B : XSt} {p : ℕ} {nd : Node} (h : NodeAt A p nd)
    (he : ∀ n, p ≤ n → n < p + nodeSize nd → n ≠ p + 3 → B.e n = A.e n)
    (hf : ∀ n, p ≤ n → n < p + nodeSize nd → B.f n = A.f n) : NodeAt B p nd := by
  have hs : ∀ i, i < nd.arcs.length → p + 6 + 3 * i < p + nodeSize nd := by
    intro i hi; unfold nodeSize; omega
  refine ⟨?_, ?_, ?_, ?_, fun i hi => ?_, fun j hj => ?_, fun x hx => ?_⟩
  · rw [he p le_rfl (by unfold nodeSize; omega) (by omega)]; exact h.hk
  · rw [he (p + 1) (by omega) (by unfold nodeSize; omega) (by omega)]; exact h.hm
  · rw [he (p + 2) (by omega) (by unfold nodeSize; omega) (by omega)]; exact h.hrt
  · rw [he _ (by omega) (by unfold nodeSize; omega) (by omega)]; exact h.hnj
  · have := hs i hi
    obtain ⟨h1, h2, h3⟩ := h.harc i hi
    refine ⟨?_, ?_, ?_⟩
    · rw [he _ (by omega) (by omega) (by omega)]; exact h1
    · rw [he _ (by omega) (by omega) (by omega)]; exact h2
    · rw [hf _ (by omega) (by omega)]; exact h3
  · rw [he _ (by unfold jBase; omega) (by unfold jBase nodeSize; omega) (by unfold jBase; omega)]
    exact h.hJ j hj
  · rw [he _ (by unfold phBase jBase; omega) (by unfold phBase jBase nodeSize; omega)
      (by unfold phBase jBase; omega)]
    exact h.hph x hx

def vONE : Fin NV := 0
def vN : Fin NV := 1
def vFP : Fin NV := 2
def vSP : Fin NV := 3
def vP : Fin NV := 4
def vBF : Fin NV := 5
def vBRB : Fin NV := 6
def vBK : Fin NV := 7
def vBPH : Fin NV := 8
def vGO : Fin NV := 9
def vLO : Fin NV := 10
def vHI : Fin NV := 11
def vQ : Fin NV := 12
def vRB : Fin NV := 13
def vCJ : Fin NV := 14
def vCP : Fin NV := 15

def cU : Fin NC := 0
def cBest : Fin NC := 1

def aStk : Fin NA := 0
def aMap : Fin NA := 1

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

def Room (K S fp : ℕ) : Prop := 64 * (fp + 8 * S + 100) ≤ K

def GKeep (ws : List (Fin NV)) (A B : XSt) : Prop :=
  ∀ x : Fin NV, x.val < 16 → x ∉ ws → B.v x = A.v x

noncomputable def p0Of (G : Network) (J : Finset ℕ) : ℕ :=
  4 + 3 * G.arcs.length + J.card + 2 * G.vertices.card

def InitSpec (init : XS) : Prop :=
  ∀ (K : ℕ) (O : ExactQuery → ExactAnswer) (G : Network) (r : ℕ) (J : Finset ℕ) (U : ℝ),
    G.vertices = Finset.range G.vertices.card → (∀ e ∈ G.arcs, e.tail < G.vertices.card ∧
      e.head < G.vertices.card) → r < G.vertices.card → (∀ t ∈ J, t < G.vertices.card) →
    Room K (G.vertices.card + G.arcs.length + J.card + 1) (p0Of G J + nodeSize (rootNode G r J)) →
    XRuns K O init (X0 (batchingInput G r J U))
      (300 * (G.vertices.card + G.arcs.length + J.card + 1)) 0 (fun B =>
        NodeAt B (p0Of G J) (rootNode G r J) ∧ B.a aStk 0 = p0Of G J ∧ B.v vSP = 1 ∧
        B.v vFP = p0Of G J + nodeSize (rootNode G r J) ∧
        (∀ v, v < 2 * G.vertices.card → B.e v = 0) ∧ B.v vBF = 0 ∧ B.v vONE = 1 ∧
        B.v vN = G.vertices.card ∧ B.c cU = U)

def EncSpec (enc : XS) : Prop :=
  ∀ (K : ℕ) (O : ExactQuery → ExactAnswer) (A : XSt) (p : ℕ) (nd : Node) (N M NJ lo hi q : ℕ)
    (U : ℝ),
    NodeAt A p nd → NodeWF N M NJ nd → A.v vP = p → A.v vLO = lo → A.v vHI = hi → lo ≤ hi →
    hi ≤ nd.J.length → A.v vFP = q → p + nodeSize nd ≤ q → A.v vONE = 1 → A.c cU = U →
    Room K (N + M + NJ + 1) q →
    XRuns K O enc A (200 * (nd.k + nd.arcs.length + (hi - lo) + 1)) 0 (fun B =>
      readX B q = encQ nd (subL nd.J lo hi) U ∧
      B.v vFP = q + 4 + 3 * (nd.arcs.length + (hi - lo)) ∧
      (∀ n, n < q → B.e n = A.e n) ∧ (∀ n, n < q → B.f n = A.f n) ∧
      B.a = A.a ∧ GKeep [vFP] A B ∧ B.c cU = A.c cU ∧ B.c cBest = A.c cBest)

def ChildSpec (child : XS) : Prop :=
  ∀ (K : ℕ) (O : ExactQuery → ExactAnswer) (A : XSt) (p : ℕ) (nd : Node) (N M NJ lo hi rb c : ℕ)
    (S : Finset ℕ),
    NodeAt A p nd → NodeWF N M NJ nd → A.v vP = p → A.v vLO = lo → A.v vHI = hi → lo ≤ hi →
    hi ≤ nd.J.length → A.v vRB = rb → p + nodeSize nd ≤ rb →
    (∀ x, x < nd.k + 1 → A.e (rb + x) = if x ∈ S then 1 else 0) → nd.rt ∉ S →
    A.v vFP = c → rb + nd.k + 1 ≤ c → A.v vONE = 1 → Room K (N + M + NJ + 1) c →
    XRuns K O child A (400 * (nd.k + nd.arcs.length + (hi - lo) + 1)) 0 (fun B =>
      NodeAt B c (nd.child (subL nd.J lo hi) S) ∧ B.v vCP = c ∧
      B.v vCJ = (nd.child (subL nd.J lo hi) S).J.length ∧
      B.v vFP = c + nodeSize (nd.child (subL nd.J lo hi) S) ∧
      (∀ n, n < c → B.e n = A.e n) ∧ (∀ n, n < c → B.f n = A.f n) ∧
      (∀ t : Fin NA, t ≠ aMap → B.a t = A.a t) ∧ GKeep [vFP, vCJ, vCP] A B ∧
      B.c cU = A.c cU ∧ B.c cBest = A.c cBest)

def LeafSpec (leaf : XS) : Prop :=
  ∀ (K : ℕ) (O : ExactQuery → ExactAnswer) (A : XSt) (p : ℕ) (nd : Node) (N M NJ t rb : ℕ),
    NodeAt A p nd → NodeWF N M NJ nd → nd.J = [t] → (leafQ nd t).Valid →
    A.v vP = p → A.v vFP = rb → p + nodeSize nd ≤ rb → A.v vONE = 1 → A.v vN = N →
    2 * N ≤ p → (A.v vBF = 0 ∨ A.v vBF = 1) → Room K (N + M + NJ + 1) rb →
    XRuns K O leaf A (600 * (nd.k + nd.arcs.length + 1)) (nd.k + nd.arcs.length) (fun B =>
      B.v vFP = rb + nd.k + nd.arcs.length + 1 ∧
      (∀ x, x < nd.k → B.e (rb + x) = if x ∈ (O (leafQ nd t)).shore then 1 else 0) ∧
      (∀ n, n < rb → n ≠ p + 3 → n ≠ nd.ph t → B.e n = A.e n) ∧
      (∀ n, n < rb → n ≠ nd.ph t → B.f n = A.f n) ∧
      (if leafCut nd (O (leafQ nd t)).shore < A.c cU then
          B.e (nd.ph t) = 1 ∧ B.f (nd.ph t) = leafCut nd (O (leafQ nd t)).shore
        else B.e (nd.ph t) = A.e (nd.ph t) ∧ B.f (nd.ph t) = A.f (nd.ph t)) ∧
      (if leafCut nd (O (leafQ nd t)).shore < A.c cU ∧
          (A.v vBF = 0 ∨ leafCut nd (O (leafQ nd t)).shore < A.c cBest) then
          B.v vBF = 1 ∧ B.c cBest = leafCut nd (O (leafQ nd t)).shore ∧ B.v vBRB = rb ∧
          B.v vBK = nd.k ∧ B.v vBPH = phBase p nd
        else B.v vBF = A.v vBF ∧ B.c cBest = A.c cBest ∧ B.v vBRB = A.v vBRB ∧
          B.v vBK = A.v vBK ∧ B.v vBPH = A.v vBPH) ∧
      B.a = A.a ∧ GKeep [vFP, vBF, vBRB, vBK, vBPH] A B ∧ B.c cU = A.c cU)

def FinalSpec (fin : XS) : Prop :=
  ∀ (K : ℕ) (O : ExactQuery → ExactAnswer) (A : XSt) (N S fp : ℕ),
    A.v vN = N → A.v vONE = 1 → (A.v vBF = 0 ∨ A.v vBF = 1) → N ≤ S → Room K S fp →
    (A.v vBF = 1 → 0 ≤ A.v vBRB ∧ 0 ≤ A.v vBK ∧ 0 ≤ A.v vBPH ∧
      2 * N ≤ (A.v vBRB).toNat ∧ 2 * N ≤ (A.v vBPH).toNat ∧ (A.v vBK).toNat ≤ S ∧
      (A.v vBRB).toNat + (A.v vBK).toNat ≤ fp ∧ (A.v vBPH).toNat + (A.v vBK).toNat ≤ fp ∧
      ∀ x, x < (A.v vBK).toNat → 0 ≤ A.e ((A.v vBPH).toNat + x) ∧ A.e ((A.v vBPH).toNat + x) < N) →
    XRuns K O fin A (100 * (S + 1)) 0 (fun B =>
      (∀ v, v < N → B.e (N + v) =
        if A.v vBF = 1 ∧ ∃ x, x < (A.v vBK).toNat ∧ A.e ((A.v vBRB).toNat + x) = 1 ∧
          A.e ((A.v vBPH).toNat + x) = v then 1 else A.e (N + v)) ∧
      (∀ n, (n < N ∨ 2 * N ≤ n) → B.e n = A.e n) ∧ B.f = A.f)

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

structure EncOut (nd : Node) (lo hi q : ℕ) (U : ℝ) (B : XSt) : Prop where
  h0 : B.e q = ((nd.k + 1 : ℕ) : ℤ)
  h1 : B.e (q + 1) = ((nd.arcs.length + (hi - lo) : ℕ) : ℤ)
  h2 : B.e (q + 2) = ((nd.rt : ℕ) : ℤ)
  h3 : B.e (q + 3) = ((nd.k : ℕ) : ℤ)
  arc : ∀ i, i < nd.arcs.length →
    B.e (q + 4 + 3 * i) = ((nd.arcs.getD i default).tail : ℤ) ∧
    B.e (q + 5 + 3 * i) = ((nd.arcs.getD i default).head : ℤ) ∧
    B.f (q + 6 + 3 * i) = (nd.arcs.getD i default).capacity
  hs : ∀ j, j < hi - lo →
    B.e (q + 4 + 3 * (nd.arcs.length + j)) = ((nd.J.getD (lo + j) 0 : ℕ) : ℤ) ∧
    B.e (q + 5 + 3 * (nd.arcs.length + j)) = ((nd.k : ℕ) : ℤ) ∧
    B.f (q + 6 + 3 * (nd.arcs.length + j)) = U

theorem encOut_readX {nd : Node} {lo hi q : ℕ} {U : ℝ} {B : XSt} (hlo : lo ≤ hi)
    (hhi : hi ≤ nd.J.length) (h : EncOut nd lo hi q U B) :
    readX B q = encQ nd (subL nd.J lo hi) U := by
  unfold readX encQ
  rw [h.h0, h.h1, h.h2, h.h3]
  simp only [Int.toNat_natCast, ExactQuery.mk.injEq, Network.mk.injEq, true_and, and_true]
  have hlen : (subL nd.J lo hi).length = hi - lo := by
    simp only [subL, List.length_take, List.length_drop]; omega
  apply List.ext_getElem
  · simp [hlen]
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getElem_append]
    split_ifs with hn
    · obtain ⟨a1, a2, a3⟩ := h.arc n hn
      rw [a1, a2, a3, List.getD_eq_getElem _ _ hn]
      simp only [Int.toNat_natCast]
    · have hj : n - nd.arcs.length < hi - lo := by simp at h1; omega
      obtain ⟨a1, a2, a3⟩ := h.hs (n - nd.arcs.length) hj
      have e : nd.arcs.length + (n - nd.arcs.length) = n := by omega
      rw [e] at a1 a2 a3
      rw [a1, a2, a3]
      simp only [Int.toNat_natCast, List.getElem_map, subL, List.getElem_take, List.getElem_drop]
      rw [List.getD_eq_getElem _ _ (by omega)]
end ChenCapacityTerminals.Exact.XV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

def encHead : XS := seqs [
  .mov 27 vFP,
  .add 20 vP vONE, .eget 18 20,
  .eget 19 vP,
  .setc 25 2, .add 20 vP 25, .eget 24 20,
  .sub 23 vHI vLO,
  .add 20 19 vONE, .eset 27 20,
  .add 20 18 23, .add 21 27 vONE, .eset 21 20,
  .add 21 27 25, .eset 21 24,
  .setc 25 3, .add 21 27 25, .eset 21 19 ]

def encArcBody : XS := seqs [
  .setc 25 3, .mul 20 25 16, .add 21 vP 20, .add 22 27 20,
  .setc 25 4, .add 21 21 25, .add 22 22 25,
  .eget 20 21, .add 21 21 vONE, .eget 24 21, .add 21 21 vONE, .fget 2 21,
  .eset 22 20, .add 22 22 vONE, .eset 22 24, .add 22 22 vONE, .fset 22 2 ]

def encMid : XS := seqs [ .setc 25 3, .mul 26 25 18, .add 26 26 vP, .setc 25 5, .add 26 26 25,
  .add 26 26 vLO ]

def encHBody : XS := seqs [
  .add 21 26 16, .eget 20 21,
  .add 25 18 16, .setc 22 3, .mul 22 22 25, .add 22 22 27, .setc 25 4, .add 22 22 25,
  .eset 22 20, .add 22 22 vONE, .eset 22 19, .add 22 22 vONE, .fset 22 cU ]

def encTail : XS := seqs [ .add 20 18 23, .setc 25 3, .mul 20 20 25, .add 20 20 27, .setc 25 4,
  .add 20 20 25, .mov vFP 20 ]

def encProg : XS := seqs [encHead, xfor 16 17 18 vONE encArcBody, encMid,
  xfor 16 17 23 vONE encHBody, encTail]

theorem enc_wcosts : wcost encHead ≤ 60 ∧ wcost encArcBody ≤ 60 ∧ wcost encMid ≤ 40 ∧
    wcost encHBody ≤ 60 ∧ wcost encTail ≤ 40 := by decide

structure EFr (A : XSt) (q : ℕ) (B : XSt) : Prop where
  e : ∀ n, n < q → B.e n = A.e n
  f : ∀ n, n < q → B.f n = A.f n
  a : B.a = A.a
  v : ∀ x : Fin NV, x.val < 16 → B.v x = A.v x
  c0 : B.c 0 = A.c 0
  c1 : B.c 1 = A.c 1

theorem EFr.setv {A B : XSt} {q : ℕ} (h : EFr A q B) (x : Fin NV) (w : ℤ) (hx : 16 ≤ x.val) :
    EFr A q (B.setv x w) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, fun y hy => ?_, h5, h6⟩
  have : y ≠ x := by intro e; subst e; omega
  simp only [XSt.setv_v, if_neg this]; exact h4 y hy

theorem EFr.sete {A B : XSt} {q : ℕ} (h : EFr A q B) (n : ℕ) (w : ℤ) (hn : q ≤ n) :
    EFr A q (B.sete n w) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun m hm => ?_, h2, h3, h4, h5, h6⟩
  simp only [XSt.sete_e, if_neg (show m ≠ n by omega)]; exact h1 m hm

theorem EFr.setf {A B : XSt} {q : ℕ} (h : EFr A q B) (n : ℕ) (w : ℝ) (hn : q ≤ n) :
    EFr A q (B.setf n w) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, fun m hm => ?_, h3, h4, h5, h6⟩
  simp only [XSt.setf_f, if_neg (show m ≠ n by omega)]; exact h2 m hm

theorem EFr.setc {A B : XSt} {q : ℕ} (h : EFr A q B) (x : Fin NC) (w : ℝ) (hx : 2 ≤ x.val) :
    EFr A q (B.setc x w) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · have : (0 : Fin NC) ≠ x := by intro e; subst e; simp at hx
    simp only [XSt.setc_c, if_neg this]; exact h5
  · have : (1 : Fin NC) ≠ x := by intro e; subst e; simp at hx
    simp only [XSt.setc_c, if_neg this]; exact h6

theorem EFr.refl (A : XSt) (q : ℕ) : EFr A q A :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, rfl⟩

section
variable {K : ℕ} {O : ExactQuery → ExactAnswer}

set_option maxHeartbeats 4000000 in
theorem enc_head_runs (A : XSt) (p q k m rt lo hi : ℕ) (hp : A.v 4 = p) (hq : A.v 2 = q)
    (hlo : A.v 10 = lo) (hhi : A.v 11 = hi) (hone : A.v 0 = 1) (hlh : lo ≤ hi)
    (hk : A.e p = k) (hm : A.e (p + 1) = m) (hrt : A.e (p + 2) = rt) (hpq : p + 3 ≤ q)
    (hK : q + p + k + m + hi + 10 ≤ K) :
    XRuns K O encHead A (wcost encHead) 0 (fun B => EFr A q B ∧ B.v 18 = m ∧ B.v 19 = k ∧
      B.v 23 = ((hi - lo : ℕ) : ℤ) ∧ B.v 27 = q ∧ B.e q = ((k + 1 : ℕ) : ℤ) ∧
      B.e (q + 1) = ((m + (hi - lo) : ℕ) : ℤ) ∧ B.e (q + 2) = rt ∧ B.e (q + 3) = k) := by
  refine wp_ok _ _ A ?_
  have t1 : ((p : ℤ) + 1).toNat = p + 1 := by omega
  have t2 : ((p : ℤ) + 2).toNat = p + 2 := by omega
  have t3 : ((q : ℤ) + 1).toNat = q + 1 := by omega
  have t4 : ((q : ℤ) + 2).toNat = q + 2 := by omega
  have t5 : ((q : ℤ) + 3).toNat = q + 3 := by omega
  simp (config := {decide := true}) only [encHead, seqs, wp, XSt.setv_v, XSt.setv_a, XSt.setv_e,
    XSt.sete_v, XSt.sete_e, vFP, vP, vONE, vHI, vLO, if_true, if_false, hp, hq, hlo, hhi, hone,
    Int.toNat_natCast, t1, t2, t3, t4, t5, hk, hm, hrt]
  have hK' : (q : ℤ) + p + k + m + hi + 10 ≤ K := by exact_mod_cast hK
  simp only [abs_le]
  repeat' (first | exact True.intro | (refine And.intro ?_ ?_))
  all_goals first
    | omega
    | (split_ifs <;> omega)
    | (repeat (first
        | exact EFr.refl _ _
        | (refine EFr.setv ?_ _ _ (by decide))
        | (refine EFr.sete ?_ _ _ (by omega))
        | (refine EFr.setf ?_ _ _ (by omega))
        | (refine EFr.setc ?_ _ _ (by decide))))
end

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

structure ArcInv (A : XSt) (p q m kk len rt j : ℕ) (B : XSt) : Prop where
  fr : EFr A q B
  v18 : B.v 18 = m
  v19 : B.v 19 = kk
  v23 : B.v 23 = len
  v27 : B.v 27 = q
  h0 : B.e q = ((kk + 1 : ℕ) : ℤ)
  h1 : B.e (q + 1) = ((m + len : ℕ) : ℤ)
  h2 : B.e (q + 2) = rt
  h3 : B.e (q + 3) = kk
  arc : ∀ i, i < j → B.e (q + 4 + 3 * i) = A.e (p + 4 + 3 * i) ∧
    B.e (q + 5 + 3 * i) = A.e (p + 5 + 3 * i) ∧ B.f (q + 6 + 3 * i) = A.f (p + 6 + 3 * i)

theorem ArcInv.setv {A B : XSt} {p q m kk len rt j : ℕ} (h : ArcInv A p q m kk len rt j B)
    (x : Fin NV) (w : ℤ) (hx : 16 ≤ x.val) (h18 : x ≠ 18) (h19 : x ≠ 19) (h23 : x ≠ 23)
    (h27 : x ≠ 27) : ArcInv A p q m kk len rt j (B.setv x w) := by
  obtain ⟨fr, a1, a2, a3, a4, b0, b1, b2, b3, arc⟩ := h
  refine ⟨fr.setv x w hx, ?_, ?_, ?_, ?_, b0, b1, b2, b3, arc⟩ <;>
    simp only [XSt.setv_v, if_neg h18.symm, if_neg h19.symm, if_neg h23.symm, if_neg h27.symm] <;>
    assumption

section
variable {K : ℕ} {O : ExactQuery → ExactAnswer}

set_option maxHeartbeats 4000000 in
theorem enc_arc_step (A : XSt) (p q m kk len rt : ℕ) (hp : A.v 4 = p) (hpq : p + 3 * m + 6 ≤ q)
    (hK : q + p + 3 * m + 10 ≤ K) (k : ℕ) (hk : k < m) (B : XSt)
    (hI : ArcInv A p q m kk len rt k B) (hi : B.v 16 = k) (hc : B.v 17 = (k : ℤ) - m)
    (ho : B.v 0 = 1) :
    XRuns K O encArcBody B (wcost encArcBody) 0 (fun B' => ArcInv A p q m kk len rt (k + 1) B' ∧
      B'.v 16 = k ∧ B'.v 17 = (k : ℤ) - m ∧ B'.v 0 = 1) := by
  refine wp_ok _ _ B ?_
  have hp' : B.v 4 = p := by rw [hI.fr.v 4 (by decide)]; exact hp
  have hq' : B.v 27 = q := hI.v27
  have t1 : ((p : ℤ) + 3 * k + 4).toNat = p + 4 + 3 * k := by omega
  have t2 : ((p : ℤ) + 3 * k + 4 + 1).toNat = p + 5 + 3 * k := by omega
  have t3 : ((p : ℤ) + 3 * k + 4 + 1 + 1).toNat = p + 6 + 3 * k := by omega
  have t4 : ((q : ℤ) + 3 * k + 4).toNat = q + 4 + 3 * k := by omega
  have t5 : ((q : ℤ) + 3 * k + 4 + 1).toNat = q + 5 + 3 * k := by omega
  have t6 : ((q : ℤ) + 3 * k + 4 + 1 + 1).toNat = q + 6 + 3 * k := by omega
  have r1 : B.e (p + 4 + 3 * k) = A.e (p + 4 + 3 * k) := hI.fr.e _ (by omega)
  have r2 : B.e (p + 5 + 3 * k) = A.e (p + 5 + 3 * k) := hI.fr.e _ (by omega)
  have r3 : B.f (p + 6 + 3 * k) = A.f (p + 6 + 3 * k) := hI.fr.f _ (by omega)
  simp (config := {decide := true}) only [encArcBody, seqs, wp, XSt.setv_v, XSt.setv_e,
    XSt.sete_v, XSt.sete_e, XSt.setc_v, XSt.setc_e, XSt.setc_c, XSt.setv_f, XSt.setc_f,
    XSt.sete_f, XSt.setv_c, XSt.sete_c, vP, vONE, if_true, if_false, hp', hq', hi, hc, ho,
    Int.toNat_natCast, t1, t2, t3, t4, t5, t6, r1, r2, r3]
  have hK' : (q : ℤ) + p + 3 * m + 10 ≤ K := by exact_mod_cast hK
  simp only [abs_le]
  repeat' (first | exact True.intro | (refine And.intro ?_ ?_))
  all_goals try omega
  obtain ⟨fr, a1, a2, a3, a4, b0, b1, b2, b3, arc⟩ := hI
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat (first
        | exact fr
        | (refine EFr.setv ?_ _ _ (by decide))
        | (refine EFr.sete ?_ _ _ (by omega))
        | (refine EFr.setf ?_ _ _ (by omega))
        | (refine EFr.setc ?_ _ _ (by decide)))
  all_goals try (simp (config := {decide := true}) only [XSt.setv_v, XSt.sete_v, XSt.setc_v,
    XSt.setf_v, if_true, if_false]; assumption)
  all_goals try (simp only [XSt.setv_e, XSt.sete_e, XSt.setc_e, XSt.setf_e]
                 split_ifs <;> first | omega | assumption)
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
  · obtain ⟨x1, x2, x3⟩ := arc i hi'
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [XSt.setv_e, XSt.sete_e, XSt.setc_e, XSt.setf_e, XSt.setv_f, XSt.sete_f,
        XSt.setc_f, XSt.setf_f] <;>
      split_ifs <;> first | omega | assumption
  · refine ⟨?_, ?_, ?_⟩ <;>
      simp only [XSt.setv_e, XSt.sete_e, XSt.setc_e, XSt.setf_e, XSt.setv_f, XSt.sete_f,
        XSt.setc_f, XSt.setf_f] <;>
      split_ifs <;> first | omega | rfl

theorem enc_arc_runs (A B : XSt) (p q m kk len rt : ℕ) (hp : A.v 4 = p) (hpq : p + 3 * m + 6 ≤ q)
    (hK : q + p + 3 * m + 10 ≤ K) (hI : ArcInv A p q m kk len rt 0 B) (ho : B.v 0 = 1) :
    XRuns K O (xfor 16 17 18 vONE encArcBody) B (m * (wcost encArcBody + 7) + 10) 0
      (ArcInv A p q m kk len rt m) := by
  have := xfor_runs_le (K := K) (O := O) 16 17 18 vONE (by decide) (by decide) (by decide)
    encArcBody m (wcost encArcBody) 0 (ArcInv A p q m kk len rt) B hI.v18 ho (by decide) (by decide)
    (by omega) (fun k B' w h => ⟨h.setv 16 w (by decide) (by decide) (by decide) (by decide)
      (by decide), h.setv 17 w (by decide) (by decide) (by decide) (by decide) (by decide)⟩) hI
    (fun k hk B' hB hi hc ho => enc_arc_step A p q m kk len rt hp hpq hK k hk B' hB hi hc ho)
  simpa using this
end

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

structure HInv (A : XSt) (p q m kk len rt jb : ℕ) (U : ℝ) (j : ℕ) (B : XSt) : Prop where
  base : ArcInv A p q m kk len rt m B
  v26 : B.v 26 = jb
  hs : ∀ i, i < j → B.e (q + 4 + 3 * (m + i)) = A.e (jb + i) ∧
    B.e (q + 5 + 3 * (m + i)) = kk ∧ B.f (q + 6 + 3 * (m + i)) = U

theorem HInv.setv {A B : XSt} {p q m kk len rt jb : ℕ} {U : ℝ} {j : ℕ}
    (h : HInv A p q m kk len rt jb U j B)
    (x : Fin NV) (w : ℤ) (hx : 16 ≤ x.val) (h18 : x ≠ 18) (h19 : x ≠ 19) (h23 : x ≠ 23)
    (h27 : x ≠ 27) (h26 : x ≠ 26) : HInv A p q m kk len rt jb U j (B.setv x w) := by
  obtain ⟨b, v, hs⟩ := h
  refine ⟨b.setv x w hx h18 h19 h23 h27, ?_, hs⟩
  simp only [XSt.setv_v, if_neg h26.symm]; exact v

section
variable {K : ℕ} {O : ExactQuery → ExactAnswer}

set_option maxHeartbeats 4000000 in
theorem enc_mid_runs (A B : XSt) (p q m kk len rt lo : ℕ) (U : ℝ) (hp : A.v 4 = p)
    (hlo : A.v 10 = lo) (hK : p + 3 * m + lo + 10 ≤ K) (hI : ArcInv A p q m kk len rt m B) :
    XRuns K O encMid B (wcost encMid) 0 (HInv A p q m kk len rt (p + 5 + 3 * m + lo) U 0) := by
  refine wp_ok _ _ B ?_
  have hp' : B.v 4 = p := by rw [hI.fr.v 4 (by decide)]; exact hp
  have hlo' : B.v 10 = lo := by rw [hI.fr.v 10 (by decide)]; exact hlo
  have h18 := hI.v18
  simp (config := {decide := true}) only [encMid, seqs, wp, XSt.setv_v, vP, vLO, if_true,
    if_false, hp', hlo', h18]
  have hK' : (p : ℤ) + 3 * m + lo + 10 ≤ K := by exact_mod_cast hK
  simp only [abs_le]
  repeat' (first | exact True.intro | (refine And.intro ?_ ?_))
  all_goals try omega
  refine ⟨?_, ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · repeat (first
      | exact hI
      | (refine ArcInv.setv ?_ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)))
  · simp (config := {decide := true}) only [XSt.setv_v, if_true]; push_cast; ring

set_option maxHeartbeats 4000000 in
theorem enc_h_step (A : XSt) (p q m kk len rt jb : ℕ) (U : ℝ) (hU : A.c 0 = U)
    (hjq : jb + len ≤ q) (hK : q + jb + 3 * (m + len) + 10 ≤ K) (k : ℕ) (hk : k < len) (B : XSt)
    (hI : HInv A p q m kk len rt jb U k B) (hi : B.v 16 = k) (hc : B.v 17 = (k : ℤ) - len)
    (ho : B.v 0 = 1) :
    XRuns K O encHBody B (wcost encHBody) 0 (fun B' => HInv A p q m kk len rt jb U (k + 1) B' ∧
      B'.v 16 = k ∧ B'.v 17 = (k : ℤ) - len ∧ B'.v 0 = 1) := by
  refine wp_ok _ _ B ?_
  have h26 : B.v 26 = jb := hI.v26
  have h18 : B.v 18 = m := hI.base.v18
  have h19 : B.v 19 = kk := hI.base.v19
  have h27 : B.v 27 = q := hI.base.v27
  have hc0 : B.c 0 = U := by rw [hI.base.fr.c0]; exact hU
  have t1 : ((jb : ℤ) + k).toNat = jb + k := by omega
  have t4 : (3 * ((m : ℤ) + k) + q + 4).toNat = q + 4 + 3 * (m + k) := by omega
  have t5 : (3 * ((m : ℤ) + k) + q + 4 + 1).toNat = q + 5 + 3 * (m + k) := by omega
  have t6 : (3 * ((m : ℤ) + k) + q + 4 + 1 + 1).toNat = q + 6 + 3 * (m + k) := by omega
  have r1 : B.e (jb + k) = A.e (jb + k) := hI.base.fr.e _ (by omega)
  simp (config := {decide := true}) only [encHBody, seqs, wp, XSt.setv_v, XSt.setv_e,
    XSt.sete_v, XSt.setv_c, XSt.sete_c, XSt.setv_f, XSt.sete_f, vONE, cU, if_true, if_false,
    hi, ho, h26, h18, h19, h27, hc0, t1, t4, t5, t6, r1]
  have hK' : (q : ℤ) + jb + 3 * (m + len) + 10 ≤ K := by exact_mod_cast hK
  simp only [abs_le]
  repeat' (first | exact True.intro | (refine And.intro ?_ ?_))
  all_goals try omega
  obtain ⟨⟨fr, a1, a2, a3, a4, b0, b1, b2, b3, arc⟩, v26, hs⟩ := hI
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · repeat (first
        | exact fr
        | (refine EFr.setv ?_ _ _ (by decide))
        | (refine EFr.sete ?_ _ _ (by omega))
        | (refine EFr.setf ?_ _ _ (by omega))
        | (refine EFr.setc ?_ _ _ (by decide)))
  all_goals try (simp (config := {decide := true}) only [XSt.setv_v, XSt.sete_v, XSt.setc_v,
    XSt.setf_v, if_false]; assumption)
  all_goals try (simp only [XSt.setv_e, XSt.sete_e, XSt.setc_e, XSt.setf_e]
                 split_ifs <;> first | omega | assumption)
  · intro i hi
    obtain ⟨x1, x2, x3⟩ := arc i hi
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [XSt.setv_e, XSt.sete_e, XSt.setc_e, XSt.setf_e, XSt.setv_f, XSt.sete_f,
        XSt.setc_f, XSt.setf_f] <;>
      split_ifs <;> first | omega | assumption
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · obtain ⟨x1, x2, x3⟩ := hs i hi'
      refine ⟨?_, ?_, ?_⟩ <;>
        simp only [XSt.setv_e, XSt.sete_e, XSt.setc_e, XSt.setf_e, XSt.setv_f, XSt.sete_f,
          XSt.setc_f, XSt.setf_f] <;>
        split_ifs <;> first | omega | assumption
    · refine ⟨?_, ?_, ?_⟩ <;>
        simp only [XSt.setv_e, XSt.sete_e, XSt.setc_e, XSt.setf_e, XSt.setv_f, XSt.sete_f,
          XSt.setc_f, XSt.setf_f] <;>
        split_ifs <;> first | omega | rfl

theorem enc_h_runs (A B : XSt) (p q m kk len rt jb : ℕ) (U : ℝ) (hU : A.c 0 = U)
    (hjq : jb + len ≤ q) (hK : q + jb + 3 * (m + len) + 10 ≤ K)
    (hI : HInv A p q m kk len rt jb U 0 B) (ho : B.v 0 = 1) :
    XRuns K O (xfor 16 17 23 vONE encHBody) B (len * (wcost encHBody + 7) + 10) 0
      (HInv A p q m kk len rt jb U len) := by
  have := xfor_runs_le (K := K) (O := O) 16 17 23 vONE (by decide) (by decide) (by decide)
    encHBody len (wcost encHBody) 0 (HInv A p q m kk len rt jb U) B hI.base.v23 ho (by decide)
    (by decide) (by omega) (fun k B' w h => ⟨h.setv 16 w (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), h.setv 17 w (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)⟩) hI
    (fun k hk B' hB hi hc ho => enc_h_step A p q m kk len rt jb U hU hjq hK k hk B' hB hi hc ho)
  simpa using this

set_option maxHeartbeats 4000000 in
theorem enc_tail_runs (B : XSt) (q m len : ℕ) (h18 : B.v 18 = m) (h23 : B.v 23 = len)
    (h27 : B.v 27 = q) (hK : q + 3 * (m + len) + 10 ≤ K) :
    XRuns K O encTail B (wcost encTail) 0 (fun B' => B'.e = B.e ∧ B'.f = B.f ∧ B'.a = B.a ∧
      B'.c = B.c ∧ (∀ x : Fin NV, x.val < 16 → x ≠ 2 → B'.v x = B.v x) ∧
      B'.v 2 = ((q + 4 + 3 * (m + len) : ℕ) : ℤ)) := by
  refine wp_ok _ _ B ?_
  simp (config := {decide := true}) only [encTail, seqs, wp, XSt.setv_v, XSt.setv_e, XSt.setv_f,
    XSt.setv_a, XSt.setv_c, vFP, if_true, if_false, h18, h23, h27]
  have hK' : (q : ℤ) + 3 * (m + len) + 10 ≤ K := by exact_mod_cast hK
  simp only [abs_le]
  repeat' (first | exact True.intro | (refine And.intro ?_ ?_))
  all_goals try omega
  · intro x hx h2
    have h20 : x ≠ 20 := by intro e; subst e; revert hx; decide
    have h25 : x ≠ 25 := by intro e; subst e; revert hx; decide
    simp only [if_neg h2, if_neg h20, if_neg h25]
end

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

set_option maxHeartbeats 4000000 in
theorem enc_ok : EncSpec encProg := by
  intro K O A p nd N M NJ lo hi q U hN hW hP hLO hHI hlh hhi hFP hpq hONE hcU hRoom
  obtain ⟨_, _, _, _, _, _, hkN, hmM, hJN⟩ := hW
  have hp : A.v 4 = p := hP
  have hq : A.v 2 = q := hFP
  have hlo : A.v 10 = lo := hLO
  have hhi' : A.v 11 = hi := hHI
  have hone : A.v 0 = 1 := hONE
  have hU : A.c 0 = U := hcU
  have hk : A.e p = ((nd.k : ℕ) : ℤ) := hN.hk
  have hm : A.e (p + 1) = ((nd.arcs.length : ℕ) : ℤ) := hN.hm
  have hrt : A.e (p + 2) = ((nd.rt : ℕ) : ℤ) := hN.hrt
  unfold nodeSize at hpq
  unfold Room at hRoom
  have hjl : hi - lo ≤ nd.J.length := by omega
  have key : XRuns K O encProg A
      (wcost encHead + (nd.arcs.length * (wcost encArcBody + 7) + 10 + (wcost encMid +
        ((hi - lo) * (wcost encHBody + 7) + 10 + (wcost encTail + 0)))))
      (0 + (0 + (0 + (0 + (0 + 0))))) (fun B =>
      readX B q = encQ nd (subL nd.J lo hi) U ∧
      B.v vFP = q + 4 + 3 * (nd.arcs.length + (hi - lo)) ∧
      (∀ n, n < q → B.e n = A.e n) ∧ (∀ n, n < q → B.f n = A.f n) ∧
      B.a = A.a ∧ GKeep [vFP] A B ∧ B.c cU = A.c cU ∧ B.c cBest = A.c cBest) := by
    unfold encProg
    refine XRuns.seqs_cons (enc_head_runs A p q nd.k nd.arcs.length nd.rt lo hi hp hq hlo hhi'
      hone hlh hk hm hrt (by omega) (by omega)) (fun B1 h1 => ?_)
    obtain ⟨fr1, a18, a19, a23, a27, b0, b1, b2, b3⟩ := h1
    have I1 : ArcInv A p q nd.arcs.length nd.k (hi - lo) nd.rt 0 B1 :=
      ⟨fr1, a18, a19, a23, a27, b0, b1, b2, b3, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    have ho1 : B1.v 0 = 1 := by rw [fr1.v 0 (by decide)]; exact hone
    refine XRuns.seqs_cons (enc_arc_runs A B1 p q nd.arcs.length nd.k (hi - lo) nd.rt hp
      (by omega) (by omega) I1 ho1) (fun B2 h2 => ?_)
    refine XRuns.seqs_cons (enc_mid_runs A B2 p q nd.arcs.length nd.k (hi - lo) nd.rt lo U hp hlo
      (by omega) h2) (fun B3 h3 => ?_)
    have ho3 : B3.v 0 = 1 := by rw [h3.base.fr.v 0 (by decide)]; exact hone
    refine XRuns.seqs_cons (enc_h_runs A B3 p q nd.arcs.length nd.k (hi - lo) nd.rt
      (p + 5 + 3 * nd.arcs.length + lo) U hU (by omega) (by omega) h3 ho3) (fun B4 h4 => ?_)
    refine XRuns.seqs_cons (enc_tail_runs B4 q nd.arcs.length (hi - lo) h4.base.v18 h4.base.v23
      h4.base.v27 (by omega)) (fun B5 h5 => ?_)
    refine (XRuns.seqs_nil B5).mono le_rfl le_rfl (fun B6 e6 => ?_)
    rw [e6]
    obtain ⟨he, hf, ha, hc, hv, hv2⟩ := h5
    obtain ⟨⟨fr, _, _, _, _, c0, c1, c2, c3, arc⟩, _, hs⟩ := h4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine encOut_readX hlh hhi ⟨?_, ?_, ?_, ?_, fun i hi => ?_, fun j hj => ?_⟩
      · rw [he]; exact c0
      · rw [he]; exact c1
      · rw [he]; exact c2
      · rw [he]; exact c3
      · obtain ⟨x1, x2, x3⟩ := arc i hi
        obtain ⟨y1, y2, y3⟩ := hN.harc i hi
        rw [he, hf, x1, x2, x3, y1, y2, y3]
        exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨x1, x2, x3⟩ := hs j hj
        have e : p + 5 + 3 * nd.arcs.length + lo + j = jBase p nd + (lo + j) := by
          unfold jBase; omega
        rw [he, hf, x1, x2, x3, e, hN.hJ (lo + j) (by omega)]
        exact ⟨rfl, rfl, rfl⟩
    · show B5.v 2 = _
      rw [hv2]; push_cast; omega
    · intro n hn; rw [he]; exact fr.e n hn
    · intro n hn; rw [hf]; exact fr.f n hn
    · rw [ha]; exact fr.a
    · intro x hx hx'
      have h2 : x ≠ 2 := by intro e; subst e; simp [vFP] at hx'
      rw [hv x hx h2]; exact fr.v x hx
    · show B5.c 0 = A.c 0
      rw [hc]; exact fr.c0
    · show B5.c 1 = A.c 1
      rw [hc]; exact fr.c1
  obtain ⟨w1, w2, w3, w4, w5⟩ := enc_wcosts
  have m1 : nd.arcs.length * (wcost encArcBody + 7) ≤ nd.arcs.length * 67 :=
    Nat.mul_le_mul_left _ (by omega)
  have m2 : (hi - lo) * (wcost encHBody + 7) ≤ (hi - lo) * 67 :=
    Nat.mul_le_mul_left _ (by omega)
  exact key.mono (by omega) (by omega) (fun _ h => h)

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

def XS.wv : XS → List (Fin NV)
  | .setc x _ => [x]
  | .mov x _ => [x]
  | .add x _ _ => [x]
  | .sub x _ _ => [x]
  | .mul x _ _ => [x]
  | .aget x _ _ => [x]
  | .eget x _ => [x]
  | .seq a b => a.wv ++ b.wv
  | .ite _ a b => a.wv ++ b.wv
  | .rite _ a b => a.wv ++ b.wv
  | .loop _ b => b.wv
  | _ => []

def XS.wc : XS → List (Fin NC)
  | .rone x => [x]
  | .radd x _ _ => [x]
  | .rsub x _ _ => [x]
  | .rmul x _ _ => [x]
  | .fget x _ => [x]
  | .seq a b => a.wc ++ b.wc
  | .ite _ a b => a.wc ++ b.wc
  | .rite _ a b => a.wc ++ b.wc
  | .loop _ b => b.wc
  | _ => []

def XS.wa : XS → List (Fin NA)
  | .aset t _ _ => [t]
  | .seq a b => a.wa ++ b.wa
  | .ite _ a b => a.wa ++ b.wa
  | .rite _ a b => a.wa ++ b.wa
  | .loop _ b => b.wa
  | _ => []

theorem XExec.frame {K : ℕ} {O : ExactQuery → ExactAnswer} {s : XS} {A B : XSt} {t : ℕ}
    {tr : List ExactQuery} (h : XExec K O s A t tr B) :
    (∀ z, z ∉ s.wv → B.v z = A.v z) ∧ (∀ z, z ∉ s.wc → B.c z = A.c z) ∧
      (∀ z, z ∉ s.wa → B.a z = A.a z) := by
  induction h with
  | skip => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | setc x c A h =>
    refine ⟨fun z hz => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    simp only [XS.wv, List.mem_singleton] at hz; simp [hz]
  | mov x y A =>
    refine ⟨fun z hz => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    simp only [XS.wv, List.mem_singleton] at hz; simp [hz]
  | add x y z A h =>
    refine ⟨fun w hw => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    simp only [XS.wv, List.mem_singleton] at hw; simp [hw]
  | sub x y z A h =>
    refine ⟨fun w hw => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    simp only [XS.wv, List.mem_singleton] at hw; simp [hw]
  | mul x y z A h =>
    refine ⟨fun w hw => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    simp only [XS.wv, List.mem_singleton] at hw; simp [hw]
  | aget x t i A h =>
    refine ⟨fun w hw => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    simp only [XS.wv, List.mem_singleton] at hw; simp [hw]
  | aset t i y A h =>
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun w hw => ?_⟩
    simp only [XS.wa, List.mem_singleton] at hw
    funext l; simp [hw]
  | eget x p A h0 =>
    refine ⟨fun w hw => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    simp only [XS.wv, List.mem_singleton] at hw; simp [hw]
  | eset p y A h0 => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | rone x A =>
    refine ⟨fun _ _ => rfl, fun w hw => ?_, fun _ _ => rfl⟩
    simp only [XS.wc, List.mem_singleton] at hw; simp [hw]
  | radd x y z A =>
    refine ⟨fun _ _ => rfl, fun w hw => ?_, fun _ _ => rfl⟩
    simp only [XS.wc, List.mem_singleton] at hw; simp [hw]
  | rsub x y z A =>
    refine ⟨fun _ _ => rfl, fun w hw => ?_, fun _ _ => rfl⟩
    simp only [XS.wc, List.mem_singleton] at hw; simp [hw]
  | rmul x y z A =>
    refine ⟨fun _ _ => rfl, fun w hw => ?_, fun _ _ => rfl⟩
    simp only [XS.wc, List.mem_singleton] at hw; simp [hw]
  | fget x p A h0 =>
    refine ⟨fun _ _ => rfl, fun w hw => ?_, fun _ _ => rfl⟩
    simp only [XS.wc, List.mem_singleton] at hw; simp [hw]
  | fset p x A h0 => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | flow q r A hq hr valid => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | seq a b A A1 A2 t1 t2 tr1 tr2 ha hb iha ihb =>
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩ <;>
      simp only [XS.wv, XS.wc, XS.wa, List.mem_append, not_or] at hz
    · rw [ihb.1 z hz.2, iha.1 z hz.1]
    · rw [ihb.2.1 z hz.2, iha.2.1 z hz.1]
    · rw [ihb.2.2 z hz.2, iha.2.2 z hz.1]
  | iteT c a b A A' t tr hc ha ih =>
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩ <;>
      simp only [XS.wv, XS.wc, XS.wa, List.mem_append, not_or] at hz
    · exact ih.1 z hz.1
    · exact ih.2.1 z hz.1
    · exact ih.2.2 z hz.1
  | iteF c a b A A' t tr hc hb ih =>
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩ <;>
      simp only [XS.wv, XS.wc, XS.wa, List.mem_append, not_or] at hz
    · exact ih.1 z hz.2
    · exact ih.2.1 z hz.2
    · exact ih.2.2 z hz.2
  | riteT c a b A A' t tr hc ha ih =>
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩ <;>
      simp only [XS.wv, XS.wc, XS.wa, List.mem_append, not_or] at hz
    · exact ih.1 z hz.1
    · exact ih.2.1 z hz.1
    · exact ih.2.2 z hz.1
  | riteF c a b A A' t tr hc hb ih =>
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩ <;>
      simp only [XS.wv, XS.wc, XS.wa, List.mem_append, not_or] at hz
    · exact ih.1 z hz.2
    · exact ih.2.1 z hz.2
    · exact ih.2.2 z hz.2
  | loopF c body A hc => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | loopT c body A A1 A2 t1 t2 tr1 tr2 hc hb hrest ihb ihr =>
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
    · rw [ihr.1 z hz, ihb.1 z hz]
    · rw [ihr.2.1 z hz, ihb.2.1 z hz]
    · rw [ihr.2.2 z hz, ihb.2.2 z hz]

theorem XRuns.frame {K : ℕ} {O : ExactQuery → ExactAnswer} {s : XS} {A : XSt} {c V : ℕ}
    {P : XSt → Prop} (h : XRuns K O s A c V P) :
    XRuns K O s A c V (fun B => P B ∧ (∀ z, z ∉ s.wv → B.v z = A.v z) ∧
      (∀ z, z ∉ s.wc → B.c z = A.c z) ∧ (∀ z, z ∉ s.wa → B.a z = A.a z)) := by
  obtain ⟨t, tr, B, E, hP, ht, hV⟩ := h
  exact ⟨t, tr, B, E, ⟨hP, XExec.frame E⟩, ht, hV⟩

def chA : XS := seqs [.eget 30 4, .setc 31 0, .mov 32 13]

def body1 : XS := seqs [.eget 35 32, .add 36 31 0, .mul 36 36 35, .sub 36 36 0, .aset 1 28 36,
  .add 31 31 35, .add 32 32 0]

def chB : XS := seqs [.add 35 4 0, .eget 30 35, .setc 35 4, .add 32 4 35, .add 33 2 35,
  .setc 34 0]

def body2 : XS := seqs [.add 35 32 0, .eget 36 35, .aget 37 1 36,
  .ite 37 .skip (seqs [.eget 38 32, .aget 38 1 38, .ite 38 (.mov 38 31) .skip, .eset 33 38,
       .add 35 33 0, .eset 35 37, .add 35 35 0, .add 36 32 0, .add 36 36 0, .fget 6 36,
       .fset 35 6, .add 33 35 0, .add 34 34 0]),
  .setc 35 3, .add 32 32 35]

def chC : XS := seqs [.add 35 31 0, .eset 2 35, .add 36 2 0, .eset 36 34, .add 36 36 0,
  .eset 36 31, .mov 41 33, .add 33 33 0, .mov 40 32, .add 32 32 0, .add 32 32 10,
  .sub 30 11 10, .setc 39 0]

def body3 : XS := seqs [.eget 35 32, .aget 36 1 35,
  .ite 36 .skip (seqs [.eset 33 36, .add 33 33 0, .add 39 39 0]), .add 32 32 0]

def chD : XS := seqs [.eset 41 39, .eget 35 40, .add 40 40 0, .add 40 40 35,
  .add 35 4 0, .add 35 35 0, .eget 35 35, .add 41 40 35, .eget 43 41, .eget 30 4, .mov 32 13]

def body4 : XS := seqs [.eget 35 32, .sub 35 35 0,
  .ite 35 .skip (seqs [.eget 36 40, .eset 33 36, .add 33 33 0]), .add 32 32 0, .add 40 40 0]

def chE : XS := seqs [.eset 33 43, .add 33 33 0, .mov 15 2, .mov 2 33, .mov 14 39]

def childProg : XS := seqs [chA, xfor 28 29 30 0 body1, chB, xfor 28 29 30 0 body2, chC,
  xfor 28 29 30 0 body3, chD, xfor 28 29 30 0 body4, chE]

theorem wcost_body1 : wcost body1 = 33 := by decide
theorem wcost_body2 : wcost body2 = 86 := by decide
theorem wcost_body3 : wcost body3 = 37 := by decide
theorem wcost_body4 : wcost body4 = 12 := by decide
theorem wcost_chA : wcost chA = 5 := by decide
theorem wcost_chB : wcost chB = 12 := by decide
theorem wcost_chC : wcost chC = 16 := by decide
theorem wcost_chD : wcost chD = 12 := by decide
theorem wcost_chE : wcost chE = 8 := by decide

theorem rank_succ (S : Finset ℕ) (x : ℕ) :
    rank S (x + 1) = rank S x + if x ∈ S then 1 else 0 := by
  unfold rank
  rw [List.range_succ, List.filter_append]
  by_cases hx : x ∈ S <;> simp [hx]

theorem rank_mono (S : Finset ℕ) {x y : ℕ} (h : x ≤ y) : rank S x ≤ rank S y := by
  induction y with
  | zero => have : x = 0 := by omega
            subst this; exact le_rfl
  | succ y ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h) with h' | h'
    · rw [rank_succ]; have := ih (by omega); omega
    · rw [h']

theorem rank_le (S : Finset ℕ) (x : ℕ) : rank S x ≤ x := by
  unfold rank
  exact (List.length_filter_le _ _).trans (by simp)

theorem rank_lt_of_mem (S : Finset ℕ) {x y : ℕ} (hx : x ∈ S) (h : x < y) :
    rank S x < rank S y := by
  have h1 := rank_succ S x
  rw [if_pos hx] at h1
  have := rank_mono S (show x + 1 ≤ y by omega)
  omega

theorem take_succ_filter {α : Type} (L : List α) (P : α → Bool) (i : ℕ) (d : α)
    (hi : i < L.length) :
    (L.take (i + 1)).filter P = (L.take i).filter P ++ (if P (L.getD i d) then [L.getD i d] else []) := by
  rw [List.take_add_one, List.filter_append]
  congr 1
  rw [List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]
  simp [List.filter_cons]

theorem getD_append_single {α : Type} (l : List α) (a d : α) (r : ℕ) :
    (l ++ [a]).getD r d = if r < l.length then l.getD r d else if r = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · subst h2; simp
  · rw [List.getElem?_eq_none (by simp; omega)]; simp [List.getElem?_eq_none (by omega : l.length ≤ r)]

theorem getD_append_nil {α : Type} (l : List α) (d : α) (r : ℕ) : (l ++ []).getD r d = l.getD r d := by
  simp

theorem bA0 {n K : ℕ} (h : n ≤ K) : |(n : ℤ)| ≤ (K : ℤ) := by
  rw [abs_of_nonneg (by positivity)]; exact_mod_cast h
theorem bA1 {n K : ℕ} (h : n + 1 ≤ K) : |(n : ℤ) + 1| ≤ (K : ℤ) := by
  rw [abs_of_nonneg (by positivity)]; exact_mod_cast h
theorem bA2 {n K : ℕ} (h : n + 2 ≤ K) : |(n : ℤ) + 1 + 1| ≤ (K : ℤ) := by
  rw [abs_of_nonneg (by positivity)]; omega
theorem bA3 {n K : ℕ} (h : n + 3 ≤ K) : |(n : ℤ) + 1 + 1 + 1| ≤ (K : ℤ) := by
  rw [abs_of_nonneg (by positivity)]; omega
theorem bA3' {n K : ℕ} (h : n + 3 ≤ K) : |(n : ℤ) + 3| ≤ (K : ℤ) := by
  rw [abs_of_nonneg (by positivity)]; omega
theorem bA4 {n m K : ℕ} (h : n + m ≤ K) : |(n : ℤ) + (m : ℤ)| ≤ (K : ℤ) := by
  rw [abs_of_nonneg (by positivity)]; exact_mod_cast h
theorem bAc {K : ℕ} (h : 4 ≤ K) : |(3 : ℤ)| ≤ (K : ℤ) := by
  norm_num; omega
theorem bAc4 {K : ℕ} (h : 4 ≤ K) : |(4 : ℤ)| ≤ (K : ℤ) := by
  norm_num; omega
theorem bAc0 {K : ℕ} : |(0 : ℤ)| ≤ (K : ℤ) := by simp
theorem bP1 (n : ℕ) : (0 : ℤ) ≤ (n : ℤ) + 1 := by positivity
theorem bP2 (n : ℕ) : (0 : ℤ) ≤ (n : ℤ) + 1 + 1 := by positivity
theorem bP0 (n : ℕ) : (0 : ℤ) ≤ (n : ℤ) := by positivity
theorem bIW {n K : ℕ} (h : 100 + 32 * n + 32 ≤ K) : IWin K (n : ℤ) :=
  ⟨by positivity, by exact_mod_cast h⟩

@[simp] theorem toNat_c1 (n : ℕ) : ((n : ℤ) + 1).toNat = n + 1 := by omega
@[simp] theorem toNat_c2 (n : ℕ) : ((n : ℤ) + 1 + 1).toNat = n + 2 := by omega

structure ChCtx (K : ℕ) (A : XSt) (p : ℕ) (nd : Node) (N M NJ lo hi rb c : ℕ) (S : Finset ℕ) :
    Prop where
  nat : NodeAt A p nd
  wf : NodeWF N M NJ nd
  vp : A.v vP = p
  vlo : A.v vLO = lo
  vhi : A.v vHI = hi
  lohi : lo ≤ hi
  hiJ : hi ≤ nd.J.length
  vrb : A.v vRB = rb
  prb : p + nodeSize nd ≤ rb
  shore : ∀ x, x < nd.k + 1 → A.e (rb + x) = if x ∈ S then 1 else 0
  rtS : nd.rt ∉ S
  vfp : A.v vFP = c
  rbc : rb + nd.k + 1 ≤ c
  one : A.v vONE = 1
  room : Room K (N + M + NJ + 1) c

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

variable {K : ℕ} {O : ExactQuery → ExactAnswer}

theorem ChCtx.K_ge {A : XSt} {p : ℕ} {nd : Node} {N M NJ lo hi rb c : ℕ} {S : Finset ℕ}
    (h : ChCtx K A p nd N M NJ lo hi rb c S) :
    64 * (c + 8 * (N + M + NJ + 1) + 100) ≤ K ∧ nd.k ≤ N ∧ nd.arcs.length ≤ M ∧
      nd.J.length ≤ NJ ∧ rb + nd.k + 1 ≤ c ∧ p + nodeSize nd ≤ rb :=
  ⟨h.room, h.wf.2.2.2.2.2.2.1, h.wf.2.2.2.2.2.2.2.1, h.wf.2.2.2.2.2.2.2.2, h.rbc, h.prb⟩

theorem chA_runs {A : XSt} {p : ℕ} {nd : Node} {N M NJ lo hi rb c : ℕ} {S : Finset ℕ}
    (h : ChCtx K A p nd N M NJ lo hi rb c S) :
    XRuns K O chA A (wcost chA) 0 (fun B => B.v 30 = nd.k ∧ B.v 31 = 0 ∧ B.v 32 = rb ∧
      B.e = A.e ∧ B.f = A.f ∧ B.v 0 = 1) := by
  apply wp_ok
  have h4 : A.v 4 = p := h.vp
  have h13 : A.v 13 = rb := h.vrb
  have h0 : A.v 0 = 1 := h.one
  have hk := h.nat.hk
  simp (config := {decide := true}) only [chA, seqs, wp, XSt.setv_v, XSt.setv_e, XSt.setv_f,
    if_true, if_false, h4, h13, h0, Int.toNat_natCast, hk]
  simp

def Inv1 (A : XSt) (rb : ℕ) (S : Finset ℕ) (f0 : ℕ → ℝ) (x : ℕ) (B : XSt) : Prop :=
  B.v 31 = rank S x ∧ B.v 32 = ((rb + x : ℕ) : ℤ) ∧
    (∀ y, y < x → B.a 1 y = if y ∈ S then (rank S y : ℤ) else -1) ∧ B.e = A.e ∧ B.f = f0

set_option maxHeartbeats 4000000 in
theorem loop1_runs {A : XSt} {p : ℕ} {nd : Node} {N M NJ lo hi rb c : ℕ} {S : Finset ℕ}
    (h : ChCtx K A p nd N M NJ lo hi rb c S) (B : XSt) (h30 : B.v 30 = nd.k) (h31 : B.v 31 = 0)
    (h32 : B.v 32 = rb) (h0 : B.v 0 = 1) (he : B.e = A.e) :
    XRuns K O (xfor 28 29 30 0 body1) B (nd.k * (33 + 7) + 10) 0 (fun B' =>
      B'.v 31 = rank S nd.k ∧
      (∀ y, y < nd.k → B'.a 1 y = if y ∈ S then (rank S y : ℤ) else -1) ∧
      B'.e = A.e ∧ B'.f = B.f) := by
  obtain ⟨hR, hkN, -, -, hrbc, -⟩ := h.K_ge
  refine (xfor_runs_le 28 29 30 0 (by decide) (by decide) (by decide) body1 nd.k 33 0
    (Inv1 A rb S B.f) B h30 h0 (by decide) (by decide) (by omega) ?_ ?_ ?_).mono le_rfl
    (by simp) (fun B' h' => ⟨h'.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2⟩)
  · intro k B w hI
    obtain ⟨a1, a2, a3, a4, a5⟩ := hI
    exact ⟨⟨by simpa using a1, by simpa using a2, a3, a4, a5⟩,
      ⟨by simpa using a1, by simpa using a2, a3, a4, a5⟩⟩
  · refine ⟨by simp [h31, rank], by simp [h32], fun y hy => absurd hy (Nat.not_lt_zero _), he, rfl⟩
  · intro x hx B' hI hi hc ho
    obtain ⟨a1, a2, a3, a4, a5⟩ := hI
    refine (wp_ok _ _ B' ?_).mono (by rw [wcost_body1]) le_rfl (fun _ h => h)
    have i31 : B'.v 31 = rank S x := a1
    have i32 : B'.v 32 = ((rb + x : ℕ) : ℤ) := a2
    have i28 : B'.v 28 = x := hi
    have i29 : B'.v 29 = (x : ℤ) - nd.k := hc
    have i0 : B'.v 0 = 1 := ho
    have hs : B'.e (rb + x) = if x ∈ S then 1 else 0 := by
      rw [a4]; exact h.shore x (by omega)
    have hrk := rank_le S x
    simp (config := {decide := true}) only [body1, seqs, wp, XSt.setv_v, XSt.setv_e, XSt.setv_f,
      XSt.setv_a, XSt.seta_v, XSt.seta_e, XSt.seta_f, if_true, if_false, i31, i32, i28, i29, i0,
      Int.toNat_natCast, hs]
    have hKz : (64 * (c + 8 * (N + M + NJ + 1) + 100) : ℤ) ≤ K := by exact_mod_cast hR
    have hrb' : ((rb : ℤ) + nd.k + 1) ≤ c := by exact_mod_cast hrbc
    have hkN' : (nd.k : ℤ) ≤ N := by exact_mod_cast hkN
    have hrk' : (rank S x : ℤ) ≤ x := by exact_mod_cast hrk
    have hx' : (x : ℤ) < nd.k := by exact_mod_cast hx
    by_cases hxS : x ∈ S <;>
      simp only [hxS, if_true, if_false, mul_one, mul_zero, zero_sub, add_zero] <;>
      refine ⟨by positivity, ?_, ?_, ?_, ⟨by positivity, by omega⟩, ?_, ?_, ?_, trivial⟩ <;>
      try (rw [abs_le]; constructor <;> push_cast <;> omega)
    all_goals
      unfold Inv1
      simp (config := {decide := true}) only [XSt.setv_v, XSt.seta_v, XSt.setv_e, XSt.seta_e,
        XSt.setv_f, XSt.seta_f, XSt.setv_a, XSt.seta_a, if_true, if_false, true_and, a4, a5,
        and_true, rank_succ, hxS]
      refine ⟨by push_cast; ring, by push_cast; ring, fun y hy => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hy with hy | hy
      · rw [if_neg (by omega)]; exact a3 y hy
      · subst hy; simp [hxS]

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

variable {K : ℕ} {O : ExactQuery → ExactAnswer}

def OA (nd : Node) (S : Finset ℕ) (i : ℕ) : List Arc :=
  ((nd.arcs.take i).filter (fun e => decide (e.head ∈ S ∧ e.head < nd.k))).map (fun e =>
    (⟨if e.tail ∈ S ∧ e.tail < nd.k then rank S e.tail else rank S nd.k, rank S e.head,
      e.capacity⟩ : Arc))

theorem OA_full (nd : Node) (H : List ℕ) (S : Finset ℕ) :
    OA nd S nd.arcs.length = (nd.child H S).arcs := by
  simp only [OA, List.take_length]; rfl

theorem OA_zero (nd : Node) (S : Finset ℕ) : OA nd S 0 = [] := by simp [OA]

theorem OA_succ (nd : Node) (S : Finset ℕ) (i : ℕ) (hi : i < nd.arcs.length) :
    OA nd S (i + 1) = OA nd S i ++
      (if (nd.arcs.getD i default).head ∈ S ∧ (nd.arcs.getD i default).head < nd.k then
        [(⟨if (nd.arcs.getD i default).tail ∈ S ∧ (nd.arcs.getD i default).tail < nd.k then
            rank S (nd.arcs.getD i default).tail else rank S nd.k,
          rank S (nd.arcs.getD i default).head, (nd.arcs.getD i default).capacity⟩ : Arc)]
       else []) := by
  unfold OA
  rw [take_succ_filter _ _ i default hi, List.map_append]
  congr 1
  by_cases h : (nd.arcs.getD i default).head ∈ S ∧ (nd.arcs.getD i default).head < nd.k
  · have h1 := h.1
    have h2 := h.2
    simp only [decide_eq_true_eq, h1, h2, and_self, if_true, List.map_cons, List.map_nil]
  · simp only [decide_eq_true_eq, h, if_false, List.map_nil]

def Inv2 (nd : Node) (S : Finset ℕ) (p c : ℕ) (B0 : XSt) (i : ℕ) (B : XSt) : Prop :=
  B.v 31 = rank S nd.k ∧ B.v 32 = ((p + 4 + 3 * i : ℕ) : ℤ) ∧
    B.v 33 = ((c + 4 + 3 * (OA nd S i).length : ℕ) : ℤ) ∧ B.v 34 = (OA nd S i).length ∧
    B.a = B0.a ∧
    (∀ n, (n < c + 4 ∨ c + 4 + 3 * (OA nd S i).length ≤ n) → B.e n = B0.e n) ∧
    (∀ n, (n < c + 4 ∨ c + 4 + 3 * (OA nd S i).length ≤ n) → B.f n = B0.f n) ∧
    ∀ r, r < (OA nd S i).length →
      B.e (c + 4 + 3 * r) = (((OA nd S i).getD r default).tail : ℤ) ∧
      B.e (c + 5 + 3 * r) = (((OA nd S i).getD r default).head : ℤ) ∧
      B.f (c + 6 + 3 * r) = ((OA nd S i).getD r default).capacity

set_option maxHeartbeats 8000000 in
theorem loop2_runs {A : XSt} {p : ℕ} {nd : Node} {N M NJ lo hi rb c : ℕ} {S : Finset ℕ}
    (h : ChCtx K A p nd N M NJ lo hi rb c S) (B : XSt) (h30 : B.v 30 = nd.arcs.length)
    (h31 : B.v 31 = rank S nd.k) (h32 : B.v 32 = ((p + 4 : ℕ) : ℤ))
    (h33 : B.v 33 = ((c + 4 : ℕ) : ℤ)) (h34 : B.v 34 = 0) (h0 : B.v 0 = 1)
    (hmap : ∀ y, y < nd.k → B.a 1 y = if y ∈ S then (rank S y : ℤ) else -1)
    (he : ∀ n, n < c → B.e n = A.e n) (hf : ∀ n, n < c → B.f n = A.f n) :
    XRuns K O (xfor 28 29 30 0 body2) B (nd.arcs.length * (86 + 7) + 10) 0
      (Inv2 nd S p c B nd.arcs.length) := by
  obtain ⟨hR, hkN, hmM, -, hrbc, hprb⟩ := h.K_ge
  refine (xfor_runs_le 28 29 30 0 (by decide) (by decide) (by decide) body2 nd.arcs.length 86 0
    (Inv2 nd S p c B) B h30 h0 (by decide) (by decide) (by omega) ?_ ?_ ?_).mono le_rfl
    (by simp) (fun B' h' => h')
  · intro k B w hI
    obtain ⟨a1, a2, a3, a4, a5⟩ := hI
    exact ⟨⟨by simpa using a1, by simpa using a2, by simpa using a3, by simpa using a4, a5⟩,
      ⟨by simpa using a1, by simpa using a2, by simpa using a3, by simpa using a4, a5⟩⟩
  · refine ⟨h31, by simp [h32], by simp [OA_zero, h33], by simp [OA_zero, h34], rfl,
      fun _ _ => rfl, fun _ _ => rfl, fun r hr => absurd hr (by simp [OA_zero])⟩
  · intro i hi B' hI hii hc ho
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hI
    refine (wp_ok _ _ B' ?_).mono (by rw [wcost_body2]) le_rfl (fun _ h => h)
    have i31 : B'.v 31 = rank S nd.k := a1
    have i32 : B'.v 32 = ((p + 4 + 3 * i : ℕ) : ℤ) := a2
    have i33 : B'.v 33 = ((c + 4 + 3 * (OA nd S i).length : ℕ) : ℤ) := a3
    have i34 : B'.v 34 = (OA nd S i).length := a4
    have i28 : B'.v 28 = i := hii
    have i29 : B'.v 29 = (i : ℤ) - nd.arcs.length := hc
    have i0 : B'.v 0 = 1 := ho
    obtain ⟨eT, eH, eC⟩ := h.nat.harc i hi
    have hsz : p + 6 + 3 * i < c := by unfold nodeSize at hprb; omega
    have eT' : B'.e (p + 4 + 3 * i) = ((nd.arcs.getD i default).tail : ℤ) := by
      rw [a6 _ (by omega), he _ (by omega)]; exact eT
    have eH' : B'.e (p + 4 + 3 * i + 1) = ((nd.arcs.getD i default).head : ℤ) := by
      rw [a6 _ (by omega), he _ (by omega), show p + 4 + 3 * i + 1 = p + 5 + 3 * i by ring]; exact eH
    have eC' : B'.f (p + 4 + 3 * i + 2) = (nd.arcs.getD i default).capacity := by
      rw [a7 _ (by omega), hf _ (by omega), show p + 4 + 3 * i + 2 = p + 6 + 3 * i by ring]; exact eC
    have hmem : nd.arcs.getD i default ∈ nd.arcs := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    obtain ⟨hTk, hHk, -⟩ := h.wf.2.1 _ hmem
    have mH := hmap _ hHk
    have mT := hmap _ hTk
    have hL : (OA nd S i).length ≤ i := by
      unfold OA; rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    have hneg : (-1 : ℤ) < 0 := by norm_num
    have hnn : ∀ n : ℕ, ¬ ((n : ℤ) < 0) := fun n => by omega
    simp (config := {decide := true}) only [body2, seqs, wp, XSt.setv_v, XSt.setv_e, XSt.setv_f,
      XSt.setv_a, XSt.setv_c, XSt.sete_v, XSt.sete_a, XSt.sete_e, XSt.sete_c, XSt.sete_f,
      XSt.setc_v, XSt.setc_e, XSt.setc_a, XSt.setc_c, XSt.setc_f, XSt.setf_v, XSt.setf_e,
      XSt.setf_a, XSt.setf_c, XSt.setf_f,
      if_true, if_false, i31, i32, i33, i34, i28, i29, i0, Int.toNat_natCast, toNat_c1, toNat_c2,
      eT', eH', eC', a5, mH, mT]
    simp (disch := omega) only [bA0, bA1, bA2, bA3, bA3', bAc, bP0, bP1, bP2, bIW, true_and,
      and_true]
    by_cases hhS : (nd.arcs.getD i default).head ∈ S
    · have hOA : OA nd S (i + 1) = OA nd S i ++
          [(⟨if (nd.arcs.getD i default).tail ∈ S then rank S (nd.arcs.getD i default).tail
              else rank S nd.k, rank S (nd.arcs.getD i default).head,
              (nd.arcs.getD i default).capacity⟩ : Arc)] := by
        rw [OA_succ _ _ _ hi, if_pos ⟨hhS, hHk⟩]; simp only [hTk, and_true]
      have hlen : (OA nd S (i + 1)).length = (OA nd S i).length + 1 := by rw [hOA]; simp
      have hg : ∀ r, (OA nd S (i + 1)).getD r default =
          if r < (OA nd S i).length then (OA nd S i).getD r default
          else if r = (OA nd S i).length then
            (⟨if (nd.arcs.getD i default).tail ∈ S then rank S (nd.arcs.getD i default).tail
              else rank S nd.k, rank S (nd.arcs.getD i default).head,
              (nd.arcs.getD i default).capacity⟩ : Arc) else default := by
        intro r; rw [hOA]; exact getD_append_single _ _ _ _
      by_cases htS : (nd.arcs.getD i default).tail ∈ S <;>
        simp only [hhS, htS, if_true, if_false, hneg, hnn, not_false_eq_true, true_implies,
          false_implies, and_true, true_and, not_true_eq_false] <;>
        unfold Inv2 <;>
        simp (config := {decide := true}) only [XSt.setv_v, XSt.setv_e, XSt.setv_f,
          XSt.setv_a, XSt.setv_c, XSt.sete_v, XSt.sete_a, XSt.sete_e, XSt.sete_c, XSt.sete_f,
          XSt.setc_v, XSt.setc_e, XSt.setc_a, XSt.setc_c, XSt.setc_f, XSt.setf_v, XSt.setf_e,
          XSt.setf_a, XSt.setf_c, XSt.setf_f, if_true, if_false, i31, i32, i33, i34, hlen, a5,
          true_and] <;>
        refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, fun n hn => ?_,
          fun n hn => ?_, fun r hr => ?_⟩
      · split_ifs <;> first | omega | exact a6 n (by omega)
      · split_ifs <;> first | omega | exact a7 n (by omega)
      · rw [hg r]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr' | hr'
        · rw [if_pos hr']
          obtain ⟨x1, x2, x3⟩ := a8 r hr'
          refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | assumption
        · subst hr'
          rw [if_neg (lt_irrefl _), if_pos rfl]
          refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp [htS]
      · split_ifs <;> first | omega | exact a6 n (by omega)
      · split_ifs <;> first | omega | exact a7 n (by omega)
      · rw [hg r]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr' | hr'
        · rw [if_pos hr']
          obtain ⟨x1, x2, x3⟩ := a8 r hr'
          refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | assumption
        · subst hr'
          rw [if_neg (lt_irrefl _), if_pos rfl]
          refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp [htS]
    · have hOA : OA nd S (i + 1) = OA nd S i := by
        rw [OA_succ _ _ _ hi, if_neg (fun h => hhS h.1), List.append_nil]
      simp only [hhS, if_true, if_false, hneg, hnn, not_false_eq_true, true_implies,
          false_implies, and_true, true_and, not_true_eq_false]
      unfold Inv2
      simp (config := {decide := true}) only [XSt.setv_v, XSt.setv_e, XSt.setv_f,
          XSt.setv_a, XSt.setv_c, if_true, if_false, i31, i32, i33, i34, hOA, a5, true_and]
      exact ⟨by push_cast; ring, a6, a7, a8⟩

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

variable {K : ℕ} {O : ExactQuery → ExactAnswer}

def OJ (nd : Node) (S : Finset ℕ) (lo hi j : ℕ) : List ℕ :=
  (((subL nd.J lo hi).take j).filter (fun t => decide (t ∈ S ∧ t < nd.k))).map (rank S)

theorem subL_length (J : List ℕ) (lo hi : ℕ) (h : hi ≤ J.length) :
    (subL J lo hi).length = hi - lo := by
  simp only [subL, List.length_take, List.length_drop]; omega

theorem subL_getD (J : List ℕ) (lo hi j : ℕ) (_h : hi ≤ J.length) (hj : j < hi - lo) :
    (subL J lo hi).getD j 0 = J.getD (lo + j) 0 := by
  simp only [subL, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  rw [if_pos hj]

theorem OJ_full (nd : Node) (S : Finset ℕ) (lo hi : ℕ) (h : hi ≤ nd.J.length) :
    OJ nd S lo hi (hi - lo) = (nd.child (subL nd.J lo hi) S).J := by
  simp only [OJ]
  rw [← subL_length nd.J lo hi h, List.take_length]; rfl

theorem OJ_zero (nd : Node) (S : Finset ℕ) (lo hi : ℕ) : OJ nd S lo hi 0 = [] := by simp [OJ]

theorem OJ_succ (nd : Node) (S : Finset ℕ) (lo hi j : ℕ) (h : hi ≤ nd.J.length)
    (hj : j < hi - lo) :
    OJ nd S lo hi (j + 1) = OJ nd S lo hi j ++
      (if nd.J.getD (lo + j) 0 ∈ S ∧ nd.J.getD (lo + j) 0 < nd.k then
        [rank S (nd.J.getD (lo + j) 0)] else []) := by
  unfold OJ
  rw [take_succ_filter _ _ j 0 (by rw [subL_length _ _ _ h]; exact hj), List.map_append,
    subL_getD _ _ _ _ h hj]
  congr 1
  by_cases hc : nd.J.getD (lo + j) 0 ∈ S ∧ nd.J.getD (lo + j) 0 < nd.k
  · have h1 := hc.1
    have h2 := hc.2
    simp only [decide_eq_true_eq, h1, h2, and_self, if_true, List.map_cons, List.map_nil]
  · simp only [decide_eq_true_eq, hc, if_false, List.map_nil]

theorem OJ_length_le (nd : Node) (S : Finset ℕ) (lo hi j : ℕ) : (OJ nd S lo hi j).length ≤ j := by
  unfold OJ; rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

def Inv3 (nd : Node) (S : Finset ℕ) (lo hi s0 d0 : ℕ) (B0 : XSt) (j : ℕ) (B : XSt) : Prop :=
  B.v 32 = ((s0 + j : ℕ) : ℤ) ∧ B.v 33 = ((d0 + (OJ nd S lo hi j).length : ℕ) : ℤ) ∧
    B.v 39 = (OJ nd S lo hi j).length ∧ B.a = B0.a ∧ B.f = B0.f ∧
    (∀ n, (n < d0 ∨ d0 + (OJ nd S lo hi j).length ≤ n) → B.e n = B0.e n) ∧
    ∀ r, r < (OJ nd S lo hi j).length → B.e (d0 + r) = ((OJ nd S lo hi j).getD r 0 : ℤ)

set_option maxHeartbeats 8000000 in
theorem loop3_runs {A : XSt} {p : ℕ} {nd : Node} {N M NJ lo hi rb c : ℕ} {S : Finset ℕ}
    (h : ChCtx K A p nd N M NJ lo hi rb c S) (B : XSt) (d0 : ℕ) (hd0 : c ≤ d0)
    (hd0' : d0 ≤ c + 5 + 3 * M)
    (h30 : B.v 30 = ((hi - lo : ℕ) : ℤ)) (h32 : B.v 32 = ((jBase p nd + lo : ℕ) : ℤ))
    (h33 : B.v 33 = (d0 : ℤ)) (h39 : B.v 39 = 0) (h0 : B.v 0 = 1)
    (hmap : ∀ y, y < nd.k → B.a 1 y = if y ∈ S then (rank S y : ℤ) else -1)
    (he : ∀ n, n < c → B.e n = A.e n) :
    XRuns K O (xfor 28 29 30 0 body3) B ((hi - lo) * (37 + 7) + 10) 0
      (Inv3 nd S lo hi (jBase p nd + lo) d0 B (hi - lo)) := by
  obtain ⟨hR, hkN, hmM, hJN, hrbc, hprb⟩ := h.K_ge
  have hlohi := h.lohi
  have hhiJ := h.hiJ
  refine (xfor_runs_le 28 29 30 0 (by decide) (by decide) (by decide) body3 (hi - lo) 37 0
    (Inv3 nd S lo hi (jBase p nd + lo) d0 B) B h30 h0 (by decide) (by decide) (by omega) ?_ ?_ ?_).mono
    le_rfl (by simp) (fun B' h' => h')
  · intro k B w hI
    obtain ⟨a1, a2, a3, a4⟩ := hI
    exact ⟨⟨by simpa using a1, by simpa using a2, by simpa using a3, a4⟩,
      ⟨by simpa using a1, by simpa using a2, by simpa using a3, a4⟩⟩
  · refine ⟨by simp [h32], by simp [OJ_zero, h33], by simp [OJ_zero, h39], rfl, rfl,
      fun _ _ => rfl, fun r hr => absurd hr (by simp [OJ_zero])⟩
  · intro j hj B' hI hjj hc ho
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hI
    refine (wp_ok _ _ B' ?_).mono (by rw [wcost_body3]) le_rfl (fun _ h => h)
    have i32 : B'.v 32 = ((jBase p nd + lo + j : ℕ) : ℤ) := a1
    have i33 : B'.v 33 = ((d0 + (OJ nd S lo hi j).length : ℕ) : ℤ) := a2
    have i39 : B'.v 39 = (OJ nd S lo hi j).length := a3
    have i28 : B'.v 28 = j := hjj
    have i29 : B'.v 29 = (j : ℤ) - ((hi - lo : ℕ) : ℤ) := hc
    have i0 : B'.v 0 = 1 := ho
    have hjJ : lo + j < nd.J.length := by omega
    have hsz : jBase p nd + lo + j < c := by unfold jBase; unfold nodeSize at hprb; omega
    have eJ : B'.e (jBase p nd + lo + j) = (nd.J.getD (lo + j) 0 : ℤ) := by
      rw [a6 _ (by omega), he _ (by omega), add_assoc]; exact h.nat.hJ _ hjJ
    have hmem : nd.J.getD (lo + j) 0 ∈ nd.J := by
      rw [List.getD_eq_getElem _ _ hjJ]; exact List.getElem_mem hjJ
    obtain ⟨htk, -⟩ := h.wf.2.2.2.1 _ hmem
    have mt := hmap _ htk
    have hL := OJ_length_le nd S lo hi j
    have hneg : (-1 : ℤ) < 0 := by norm_num
    have hnn : ∀ n : ℕ, ¬ ((n : ℤ) < 0) := fun n => by omega
    simp (config := {decide := true}) only [body3, seqs, wp, XSt.setv_v, XSt.setv_e, XSt.setv_f,
      XSt.setv_a, XSt.setv_c, XSt.sete_v, XSt.sete_a, XSt.sete_e, XSt.sete_c, XSt.sete_f,
      if_true, if_false, i32, i33, i39, i28, i29, i0, Int.toNat_natCast, toNat_c1, toNat_c2,
      eJ, a4, mt]
    simp (disch := omega) only [bA0, bA1, bA2, bA3, bA3', bAc, bP0, bP1, bP2, bIW, true_and,
      and_true]
    by_cases htS : nd.J.getD (lo + j) 0 ∈ S
    · have hOJ : OJ nd S lo hi (j + 1) = OJ nd S lo hi j ++ [rank S (nd.J.getD (lo + j) 0)] := by
        rw [OJ_succ _ _ _ _ _ hhiJ hj, if_pos ⟨htS, htk⟩]
      have hlen : (OJ nd S lo hi (j + 1)).length = (OJ nd S lo hi j).length + 1 := by
        rw [hOJ]; simp
      have hg : ∀ r, (OJ nd S lo hi (j + 1)).getD r 0 =
          if r < (OJ nd S lo hi j).length then (OJ nd S lo hi j).getD r 0
          else if r = (OJ nd S lo hi j).length then rank S (nd.J.getD (lo + j) 0) else 0 := by
        intro r; rw [hOJ]; exact getD_append_single _ _ _ _
      simp only [htS, if_true, if_false, hneg, hnn, not_false_eq_true, true_implies,
          false_implies, and_true, true_and, not_true_eq_false]
      unfold Inv3
      simp (config := {decide := true}) only [XSt.setv_v, XSt.setv_e, XSt.setv_f,
          XSt.setv_a, XSt.setv_c, XSt.sete_v, XSt.sete_a, XSt.sete_e, XSt.sete_c, XSt.sete_f,
          if_true, if_false, i32, i33, i39, hlen, a4, a5, true_and]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, fun n hn => ?_,
          fun r hr => ?_⟩
      · split_ifs <;> first | omega | exact a6 n (by omega)
      · rw [hg r]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr' | hr'
        · rw [if_pos hr']
          split_ifs <;> first | omega | exact a7 r hr'
        · subst hr'
          rw [if_neg (lt_irrefl _), if_pos rfl, if_pos rfl]
    · have hOJ : OJ nd S lo hi (j + 1) = OJ nd S lo hi j := by
        rw [OJ_succ _ _ _ _ _ hhiJ hj, if_neg (fun h => htS h.1), List.append_nil]
      simp only [htS, if_true, if_false, hneg, hnn, not_false_eq_true, true_implies,
          false_implies, and_true, true_and, not_true_eq_false]
      unfold Inv3
      simp (config := {decide := true}) only [XSt.setv_v, XSt.setv_e, XSt.setv_f,
          XSt.setv_a, XSt.setv_c, if_true, if_false, i32, i33, i39, hOJ, a4, a5, true_and]
      exact ⟨by push_cast; ring, a6, a7⟩

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

variable {K : ℕ} {O : ExactQuery → ExactAnswer}

def OP (nd : Node) (S : Finset ℕ) (x : ℕ) : List ℕ :=
  ((List.range x).filter (· ∈ S)).map nd.ph

theorem OP_length (nd : Node) (S : Finset ℕ) (x : ℕ) : (OP nd S x).length = rank S x := by
  simp [OP, rank]

theorem OP_full (nd : Node) (H : List ℕ) (S : Finset ℕ) :
    (nd.child H S).phi = OP nd S nd.k ++ [nd.ph nd.rt] := rfl

theorem OP_zero (nd : Node) (S : Finset ℕ) : OP nd S 0 = [] := by simp [OP]

theorem OP_succ (nd : Node) (S : Finset ℕ) (x : ℕ) :
    OP nd S (x + 1) = OP nd S x ++ (if x ∈ S then [nd.ph x] else []) := by
  unfold OP
  rw [List.range_succ, List.filter_append, List.map_append]
  by_cases hx : x ∈ S <;> simp [hx]

def Inv4 (nd : Node) (S : Finset ℕ) (rb ph0 d1 : ℕ) (B0 : XSt) (x : ℕ) (B : XSt) : Prop :=
  B.v 32 = ((rb + x : ℕ) : ℤ) ∧ B.v 40 = ((ph0 + x : ℕ) : ℤ) ∧
    B.v 33 = ((d1 + rank S x : ℕ) : ℤ) ∧ B.a = B0.a ∧ B.f = B0.f ∧
    (∀ n, (n < d1 ∨ d1 + rank S x ≤ n) → B.e n = B0.e n) ∧
    ∀ r, r < rank S x → B.e (d1 + r) = ((OP nd S x).getD r 0 : ℤ)

set_option maxHeartbeats 8000000 in
theorem loop4_runs {A : XSt} {p : ℕ} {nd : Node} {N M NJ lo hi rb c : ℕ} {S : Finset ℕ}
    (h : ChCtx K A p nd N M NJ lo hi rb c S) (B : XSt) (d1 : ℕ) (hd1 : c ≤ d1)
    (hd1' : d1 ≤ c + 5 + 3 * M + NJ)
    (h30 : B.v 30 = nd.k) (h32 : B.v 32 = rb) (h40 : B.v 40 = ((phBase p nd : ℕ) : ℤ))
    (h33 : B.v 33 = (d1 : ℤ)) (h0 : B.v 0 = 1)
    (he : ∀ n, n < c → B.e n = A.e n) :
    XRuns K O (xfor 28 29 30 0 body4) B (nd.k * (12 + 7) + 10) 0
      (Inv4 nd S rb (phBase p nd) d1 B nd.k) := by
  obtain ⟨hR, hkN, hmM, hJN, hrbc, hprb⟩ := h.K_ge
  refine (xfor_runs_le 28 29 30 0 (by decide) (by decide) (by decide) body4 nd.k 12 0
    (Inv4 nd S rb (phBase p nd) d1 B) B h30 h0 (by decide) (by decide) (by omega) ?_ ?_ ?_).mono
    le_rfl (by simp) (fun B' h' => h')
  · intro k B w hI
    obtain ⟨a1, a2, a3, a4⟩ := hI
    exact ⟨⟨by simpa using a1, by simpa using a2, by simpa using a3, a4⟩,
      ⟨by simpa using a1, by simpa using a2, by simpa using a3, a4⟩⟩
  · refine ⟨by simp [h32], by simp [h40], by simp [h33, rank], rfl, rfl,
      fun _ _ => rfl, fun r hr => absurd hr (by simp [rank])⟩
  · intro x hx B' hI hxx hc ho
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hI
    refine (wp_ok _ _ B' ?_).mono (by rw [wcost_body4]) le_rfl (fun _ h => h)
    have i32 : B'.v 32 = ((rb + x : ℕ) : ℤ) := a1
    have i40 : B'.v 40 = ((phBase p nd + x : ℕ) : ℤ) := a2
    have i33 : B'.v 33 = ((d1 + rank S x : ℕ) : ℤ) := a3
    have i28 : B'.v 28 = x := hxx
    have i29 : B'.v 29 = (x : ℤ) - nd.k := hc
    have i0 : B'.v 0 = 1 := ho
    have hsz : phBase p nd + x < c := by
      unfold phBase jBase; unfold nodeSize at hprb; omega
    have eP : B'.e (phBase p nd + x) = (nd.ph x : ℤ) := by
      rw [a6 _ (by omega), he _ (by omega)]; exact h.nat.hph _ hx
    have eS : B'.e (rb + x) = if x ∈ S then 1 else 0 := by
      rw [a6 _ (by omega), he _ (by omega)]; exact h.shore _ (by omega)
    have hL := rank_le S x
    have hneg : (0 - 1 : ℤ) < 0 := by norm_num
    have hnn : ¬ ((1 - 1 : ℤ) < 0) := by norm_num
    simp (config := {decide := true}) only [body4, seqs, wp, XSt.setv_v, XSt.setv_e, XSt.setv_f,
      XSt.setv_a, XSt.setv_c, XSt.sete_v, XSt.sete_a, XSt.sete_e, XSt.sete_c, XSt.sete_f,
      if_true, if_false, i32, i33, i40, i28, i29, i0, Int.toNat_natCast, toNat_c1, toNat_c2,
      eP, eS, a4, a5]
    by_cases hxS : x ∈ S
    · have hOP : OP nd S (x + 1) = OP nd S x ++ [nd.ph x] := by rw [OP_succ, if_pos hxS]
      have hlen : rank S (x + 1) = rank S x + 1 := by rw [rank_succ, if_pos hxS]
      have hg : ∀ r, (OP nd S (x + 1)).getD r 0 =
          if r < rank S x then (OP nd S x).getD r 0
          else if r = rank S x then nd.ph x else 0 := by
        intro r; rw [hOP, getD_append_single, OP_length]
      simp only [hxS, if_true, if_false, hneg, hnn, not_false_eq_true, true_implies,
          false_implies, and_true, true_and, not_true_eq_false]
      simp (disch := omega) only [bA0, bA1, bA2, bA3, bA3', bAc, bP0, bP1, bP2, bIW, true_and,
        and_true, abs_zero, Nat.cast_nonneg, sub_self, abs_one]
      unfold Inv4
      simp (config := {decide := true}) only [XSt.setv_v, XSt.setv_e, XSt.setv_f,
          XSt.setv_a, XSt.setv_c, XSt.sete_v, XSt.sete_a, XSt.sete_e, XSt.sete_c, XSt.sete_f,
          if_true, if_false, i32, i33, i40, hlen, a4, a5, true_and]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, fun n hn => ?_,
          fun r hr => ?_⟩
      · split_ifs <;> first | omega | exact a6 n (by omega)
      · rw [hg r]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr' | hr'
        · rw [if_pos hr']
          split_ifs <;> first | omega | exact a7 r hr'
        · subst hr'
          rw [if_neg (lt_irrefl _), if_pos rfl, if_pos rfl]
    · have hOP : OP nd S (x + 1) = OP nd S x := by rw [OP_succ, if_neg hxS, List.append_nil]
      have hlen : rank S (x + 1) = rank S x := by rw [rank_succ, if_neg hxS]; rfl
      simp only [hxS, if_true, if_false, hneg, hnn, not_false_eq_true, true_implies,
          false_implies, and_true, true_and, not_true_eq_false]
      simp (disch := omega) only [bA0, bA1, bA2, bA3, bA3', bAc, bP0, bP1, bP2, bIW, true_and,
        and_true, abs_zero, Nat.cast_nonneg, zero_sub, abs_neg, abs_one]
      unfold Inv4
      simp (config := {decide := true}) only [XSt.setv_v, XSt.setv_e, XSt.setv_f,
          XSt.setv_a, XSt.setv_c, if_true, if_false, i32, i33, i40, hOP, hlen, a4, a5, true_and]
      exact ⟨by omega, by push_cast; ring, by push_cast; ring, a6, a7⟩

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

variable {K : ℕ} {O : ExactQuery → ExactAnswer}

theorem chB_runs (B : XSt) (p c m : ℕ) (h4 : B.v 4 = p) (h2 : B.v 2 = c) (h0 : B.v 0 = 1)
    (hm : B.e (p + 1) = m) (hK : p + c + 10 ≤ K) :
    XRuns K O chB B (wcost chB) 0 (fun B' => B'.v 30 = m ∧ B'.v 32 = ((p + 4 : ℕ) : ℤ) ∧
      B'.v 33 = ((c + 4 : ℕ) : ℤ) ∧ B'.v 34 = 0 ∧ B'.e = B.e ∧ B'.f = B.f ∧ B'.a = B.a) := by
  apply wp_ok
  simp (config := {decide := true}) only [chB, seqs, wp, XSt.setv_v, XSt.setv_e, XSt.setv_f,
    XSt.setv_a, if_true, if_false, h4, h2, h0, Int.toNat_natCast, toNat_c1, hm]
  simp (disch := omega) only [bA0, bA1, bA2, bA3, bA3', bAc, bAc4, bAc0, bP0, bP1, bP2, bIW,
    bA4, true_and, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega
  · push_cast; ring
  · push_cast; ring

theorem chC_runs (B : XSt) (cnt mc c s d lo hi : ℕ) (h31 : B.v 31 = cnt) (h32 : B.v 32 = s)
    (h33 : B.v 33 = d) (h34 : B.v 34 = mc) (h2 : B.v 2 = c) (h10 : B.v 10 = lo)
    (h11 : B.v 11 = hi) (h0 : B.v 0 = 1) (hlohi : lo ≤ hi)
    (hK : s + lo + d + cnt + c + hi + 10 ≤ K) :
    XRuns K O chC B (wcost chC) 0 (fun B' => B'.v 41 = d ∧ B'.v 33 = ((d + 1 : ℕ) : ℤ) ∧
      B'.v 40 = s ∧ B'.v 32 = ((s + 1 + lo : ℕ) : ℤ) ∧ B'.v 30 = ((hi - lo : ℕ) : ℤ) ∧
      B'.v 39 = 0 ∧ B'.a = B.a ∧ B'.f = B.f ∧ B'.e c = ((cnt + 1 : ℕ) : ℤ) ∧
      B'.e (c + 1) = mc ∧ B'.e (c + 2) = cnt ∧
      ∀ n, n ≠ c → n ≠ c + 1 → n ≠ c + 2 → B'.e n = B.e n) := by
  apply wp_ok
  simp (config := {decide := true}) only [chC, seqs, wp, XSt.setv_v, XSt.setv_e, XSt.setv_f,
    XSt.setv_a, XSt.sete_v, XSt.sete_a, XSt.sete_e, XSt.sete_f, if_true, if_false, h31, h32,
    h33, h34, h2, h10, h11, h0, Int.toNat_natCast, toNat_c1, toNat_c2]
  simp (disch := omega) only [bA0, bA1, bA2, bA3, bA3', bAc, bAc4, bAc0, bP0, bP1, bP2, bIW,
    bA4, true_and, and_true]
  have hsub : ((hi : ℤ) - lo) = ((hi - lo : ℕ) : ℤ) := by push_cast [Nat.cast_sub hlohi]; ring
  refine ⟨?_, ?_, by push_cast; ring, by push_cast; ring, hsub, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega
  · rw [if_neg (by omega), if_neg (by omega)]; push_cast; ring
  · rw [if_neg (by omega)]
  · intro n h1 h2 h3; rw [if_neg h3, if_neg h2, if_neg h1]

theorem chD_runs (B : XSt) (d nj s p rb jl rt k : ℕ) (w : ℤ) (h41 : B.v 41 = d)
    (h39 : B.v 39 = nj) (h40 : B.v 40 = s) (h4 : B.v 4 = p) (h13 : B.v 13 = rb)
    (h0 : B.v 0 = 1) (hjl : B.e s = jl) (hrt : B.e (p + 2) = rt)
    (hph : B.e (s + 1 + jl + rt) = w) (hk : B.e p = k)
    (hd : s < d ∧ p + 2 < d ∧ s + 1 + jl + rt < d) (hK : d + 10 ≤ K) :
    XRuns K O chD B (wcost chD) 0 (fun B' => B'.v 40 = ((s + 1 + jl : ℕ) : ℤ) ∧ B'.v 43 = w ∧
      B'.v 30 = k ∧ B'.v 32 = rb ∧ B'.v 39 = nj ∧ B'.a = B.a ∧ B'.f = B.f ∧ B'.e d = nj ∧
      ∀ n, n ≠ d → B'.e n = B.e n) := by
  apply wp_ok
  have t1 : ((s : ℤ) + 1 + (jl : ℤ) + (rt : ℤ)).toNat = s + 1 + jl + rt := by omega
  simp (config := {decide := true}) only [chD, seqs, wp, XSt.setv_v, XSt.setv_e, XSt.setv_f,
    XSt.setv_a, XSt.sete_v, XSt.sete_a, XSt.sete_e, XSt.sete_f, if_true, if_false, h41, h39,
    h40, h4, h13, h0, Int.toNat_natCast, toNat_c1, toNat_c2, t1,
    if_neg (show s ≠ d by omega), if_neg (show p + 2 ≠ d by omega),
    if_neg (show s + 1 + jl + rt ≠ d by omega), if_neg (show p ≠ d by omega), hjl, hrt, hph, hk]
  simp (disch := omega) only [bA0, bA1, bA2, bA3, bA3', bAc, bAc4, bAc0, bP0, bP1, bP2, bIW,
    bA4, true_and, and_true]
  refine ⟨?_, ?_, by positivity, by push_cast; ring, fun n hn => if_neg hn⟩
  · rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega

theorem chE_runs (B : XSt) (q c : ℕ) (w : ℤ) (h33 : B.v 33 = q) (h43 : B.v 43 = w)
    (h2 : B.v 2 = c) (h0 : B.v 0 = 1) (hK : q + 10 ≤ K) :
    XRuns K O chE B (wcost chE) 0 (fun B' => B'.v 15 = c ∧ B'.v 2 = ((q + 1 : ℕ) : ℤ) ∧
      B'.v 14 = B.v 39 ∧ B'.a = B.a ∧ B'.f = B.f ∧ B'.e q = w ∧
      ∀ n, n ≠ q → B'.e n = B.e n) := by
  apply wp_ok
  simp (config := {decide := true}) only [chE, seqs, wp, XSt.setv_v, XSt.setv_e, XSt.setv_f,
    XSt.setv_a, XSt.sete_v, XSt.sete_a, XSt.sete_e, XSt.sete_f, if_true, if_false, h33, h43,
    h2, h0, Int.toNat_natCast]
  simp (disch := omega) only [bA0, bA1, bA2, bA3, bA3', bAc, bAc4, bAc0, bP0, bP1, bP2, bIW,
    bA4, true_and, and_true]
  exact ⟨by push_cast; ring, fun n hn => if_neg hn⟩

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

theorem child_nodeAt (A4 A5 B : XSt) (nd : Node) (lo hi c : ℕ) (S : Finset ℕ) (mc nj cnt : ℕ)
    (hmc : (OA nd S nd.arcs.length).length = mc) (hnj : (OJ nd S lo hi (hi - lo)).length = nj)
    (hcnt : rank S nd.k = cnt) (hhiJ : hi ≤ nd.J.length)
    (ee0 : A5.e c = ((cnt + 1 : ℕ) : ℤ)) (ee1 : A5.e (c + 1) = mc) (ee2 : A5.e (c + 2) = cnt)
    (ee : ∀ n, n ≠ c → n ≠ c + 1 → n ≠ c + 2 → A5.e n = A4.e n)
    (darc : ∀ r, r < mc →
      A4.e (c + 4 + 3 * r) = (((OA nd S nd.arcs.length).getD r default).tail : ℤ) ∧
      A4.e (c + 5 + 3 * r) = (((OA nd S nd.arcs.length).getD r default).head : ℤ) ∧
      A4.f (c + 6 + 3 * r) = ((OA nd S nd.arcs.length).getD r default).capacity)
    (Ea : ∀ n, n < c + 4 + 3 * mc → B.e n = A5.e n)
    (Enj : B.e (c + 4 + 3 * mc) = nj)
    (EJ : ∀ j, j < nj → B.e (c + 4 + 3 * mc + 1 + j) = ((OJ nd S lo hi (hi - lo)).getD j 0 : ℤ))
    (EP : ∀ x, x < cnt → B.e (c + 4 + 3 * mc + 1 + nj + x) = ((OP nd S nd.k).getD x 0 : ℤ))
    (Eq : B.e (c + 4 + 3 * mc + 1 + nj + cnt) = (nd.ph nd.rt : ℤ))
    (F : B.f = A4.f) :
    NodeAt B c (nd.child (subL nd.J lo hi) S) := by
  have Fchild : (nd.child (subL nd.J lo hi) S).k = cnt + 1 := by
    rw [← hcnt]; rfl
  have Frt : (nd.child (subL nd.J lo hi) S).rt = cnt := by rw [← hcnt]; rfl
  have Farcs : (nd.child (subL nd.J lo hi) S).arcs = OA nd S nd.arcs.length :=
    (OA_full nd _ S).symm
  have FJ : (nd.child (subL nd.J lo hi) S).J = OJ nd S lo hi (hi - lo) :=
    (OJ_full nd S lo hi hhiJ).symm
  have Fphi := OP_full nd (subL nd.J lo hi) S
  have hOPl : (OP nd S nd.k).length = cnt := by rw [OP_length, hcnt]
  refine ⟨?_, ?_, ?_, ?_, fun i hi => ?_, fun j hj => ?_, fun x hx => ?_⟩
  · rw [Ea c (by omega), ee0, Fchild]
  · rw [Ea (c + 1) (by omega), ee1, Farcs, hmc]
  · rw [Ea (c + 2) (by omega), ee2, Frt]
  · rw [Farcs, hmc, FJ, hnj]; exact Enj
  · rw [Farcs, hmc] at hi
    rw [Farcs, F]
    obtain ⟨x1, x2, x3⟩ := darc i hi
    refine ⟨?_, ?_, x3⟩
    · rw [Ea _ (by omega), ee _ (by omega) (by omega) (by omega)]; exact x1
    · rw [Ea _ (by omega), ee _ (by omega) (by omega) (by omega)]; exact x2
  · rw [FJ, hnj] at hj
    have hjb : jBase c (nd.child (subL nd.J lo hi) S) + j = c + 4 + 3 * mc + 1 + j := by
      unfold jBase; rw [Farcs, hmc]; omega
    rw [hjb, FJ]
    exact EJ j hj
  · rw [Fchild] at hx
    have hpb : phBase c (nd.child (subL nd.J lo hi) S) + x = c + 4 + 3 * mc + 1 + nj + x := by
      unfold phBase jBase; rw [Farcs, hmc, FJ, hnj]; omega
    rw [hpb]
    unfold Node.ph
    rw [Fphi, getD_append_single, hOPl]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx' | hx'
    · rw [if_pos hx']
      exact EP x hx'
    · subst hx'
      rw [if_neg (lt_irrefl _), if_pos rfl, Eq]

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

def ChildPost (A : XSt) (_p : ℕ) (nd : Node) (lo hi c : ℕ) (S : Finset ℕ) (B : XSt) : Prop :=
  NodeAt B c (nd.child (subL nd.J lo hi) S) ∧ B.v vCP = c ∧
    B.v vCJ = (nd.child (subL nd.J lo hi) S).J.length ∧
    B.v vFP = c + nodeSize (nd.child (subL nd.J lo hi) S) ∧
    (∀ n, n < c → B.e n = A.e n) ∧ (∀ n, n < c → B.f n = A.f n)

set_option maxHeartbeats 8000000 in
theorem child_core {K : ℕ} {O : ExactQuery → ExactAnswer} {A : XSt} {p : ℕ} {nd : Node}
    {N M NJ lo hi rb c : ℕ} {S : Finset ℕ} (h : ChCtx K A p nd N M NJ lo hi rb c S) :
    XRuns K O childProg A
      (wcost chA + ((nd.k * (33 + 7) + 10) + (wcost chB + ((nd.arcs.length * (86 + 7) + 10) +
        (wcost chC + (((hi - lo) * (37 + 7) + 10) + (wcost chD + ((nd.k * (12 + 7) + 10) +
        (wcost chE + 0)))))))))
      (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + 0)))))))))
      (ChildPost A p nd lo hi c S) := by
  obtain ⟨hR, hkN, hmM, hJN, hrbc, hprb⟩ := h.K_ge
  have hat := h.nat
  have hlohi := h.lohi
  have hhiJ := h.hiJ
  have hrtk : nd.rt < nd.k := h.wf.1
  obtain ⟨mc, hmc⟩ : ∃ mc, (OA nd S nd.arcs.length).length = mc := ⟨_, rfl⟩
  obtain ⟨nj, hnj⟩ : ∃ nj, (OJ nd S lo hi (hi - lo)).length = nj := ⟨_, rfl⟩
  obtain ⟨cnt, hcnt⟩ : ∃ cnt, rank S nd.k = cnt := ⟨_, rfl⟩
  have hmcle : mc ≤ nd.arcs.length := by
    rw [← hmc]; unfold OA; rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  have hnjle : nj ≤ hi - lo := by rw [← hnj]; exact OJ_length_le _ _ _ _ _
  have hcntle : cnt ≤ nd.k := by rw [← hcnt]; exact rank_le _ _
  unfold childProg

  refine XRuns.seqs_cons (chA_runs h).frame (fun A1 H1 => ?_)
  obtain ⟨⟨a30, a31, a32, ae, af, a0⟩, fv1, -, -⟩ := H1

  refine XRuns.seqs_cons (loop1_runs h A1 a30 a31 a32 a0 ae).frame (fun A2 H2 => ?_)
  obtain ⟨⟨b31, bmap, be, bf⟩, fv2, -, -⟩ := H2
  have v2_0 : A2.v 0 = 1 := by rw [fv2 0 (by decide)]; exact a0
  have v2_4 : A2.v 4 = p := by rw [fv2 4 (by decide), fv1 4 (by decide)]; exact h.vp
  have v2_2 : A2.v 2 = c := by rw [fv2 2 (by decide), fv1 2 (by decide)]; exact h.vfp
  clear a30 a31 a32 a0

  refine XRuns.seqs_cons (chB_runs A2 p c nd.arcs.length v2_4 v2_2 v2_0
    (by rw [be]; exact hat.hm) (by omega)).frame (fun A3 H3 => ?_)
  obtain ⟨⟨c30, c32, c33, c34, ce, cf, ca⟩, fv3, -, -⟩ := H3
  have v3_0 : A3.v 0 = 1 := by rw [fv3 0 (by decide)]; exact v2_0
  have v3_31 : A3.v 31 = rank S nd.k := by rw [fv3 31 (by decide)]; exact b31

  refine XRuns.seqs_cons (loop2_runs h A3 c30 v3_31 c32 c33 c34 v3_0
    (by rw [ca]; exact bmap) (fun n _ => by rw [ce, be])
    (fun n _ => by rw [cf, bf, af])).frame (fun A4 H4 => ?_)
  obtain ⟨⟨d31, d32, d33, d34, da, de, df, darc⟩, fv4, -, -⟩ := H4
  rw [hmc] at d33 d34 de df darc
  rw [hcnt] at d31
  clear c30 c32 c33 c34 v3_31 b31 v2_0
  have v4_0 : A4.v 0 = 1 := by rw [fv4 0 (by decide)]; exact v3_0
  have v4_2 : A4.v 2 = c := by rw [fv4 2 (by decide), fv3 2 (by decide)]; exact v2_2
  have v4_10 : A4.v 10 = lo := by
    rw [fv4 10 (by decide), fv3 10 (by decide), fv2 10 (by decide), fv1 10 (by decide)]
    exact h.vlo
  have v4_11 : A4.v 11 = hi := by
    rw [fv4 11 (by decide), fv3 11 (by decide), fv2 11 (by decide), fv1 11 (by decide)]
    exact h.vhi
  clear v3_0

  refine XRuns.seqs_cons (chC_runs A4 cnt mc c (p + 4 + 3 * nd.arcs.length) (c + 4 + 3 * mc) lo hi
    d31 d32 d33 d34 v4_2 v4_10 v4_11 v4_0 hlohi (by unfold nodeSize at hprb; omega)).frame
    (fun A5 H5 => ?_)
  obtain ⟨⟨e41, e33, e40, e32, e30, e39, ea, ef, ee0, ee1, ee2, ee⟩, fv5, -, -⟩ := H5
  clear d31 d32 d33 d34 v4_10 v4_11
  have E4 : ∀ n, n < c → A4.e n = A.e n := fun n hn => by
    rw [de n (by omega), ce, be]
  have E5 : ∀ n, n < c → A5.e n = A.e n := fun n hn => by
    rw [ee n (by omega) (by omega) (by omega), E4 n hn]
  have v5_0 : A5.v 0 = 1 := by rw [fv5 0 (by decide)]; exact v4_0
  have e32' : A5.v 32 = ((jBase p nd + lo : ℕ) : ℤ) := by
    rw [e32]; unfold jBase; congr 1; omega

  refine XRuns.seqs_cons (loop3_runs h A5 (c + 4 + 3 * mc + 1) (by omega) (by omega) e30 e32' e33
    e39 v5_0 (by rw [ea, da, ca]; exact bmap) E5).frame (fun A6 H6 => ?_)
  obtain ⟨⟨f32, f33, f39, fa, ff, fe, fJ⟩, fv6, -, -⟩ := H6
  rw [hnj] at f33 f39 fe fJ
  clear e30 e32 e32' e33 e39
  have E6 : ∀ n, n < c → A6.e n = A.e n := fun n hn => by rw [fe n (by omega), E5 n hn]
  have v6_0 : A6.v 0 = 1 := by rw [fv6 0 (by decide)]; exact v5_0
  have v6_41 : A6.v 41 = ((c + 4 + 3 * mc : ℕ) : ℤ) := by rw [fv6 41 (by decide)]; exact e41
  have v6_40 : A6.v 40 = ((p + 4 + 3 * nd.arcs.length : ℕ) : ℤ) := by
    rw [fv6 40 (by decide)]; exact e40
  have v6_4 : A6.v 4 = p := by
    rw [fv6 4 (by decide), fv5 4 (by decide), fv4 4 (by decide), fv3 4 (by decide)]; exact v2_4
  have v6_13 : A6.v 13 = rb := by
    rw [fv6 13 (by decide), fv5 13 (by decide), fv4 13 (by decide), fv3 13 (by decide),
      fv2 13 (by decide), fv1 13 (by decide)]; exact h.vrb
  clear e41 e40 v5_0 v4_0
  have hphrt : p + 4 + 3 * nd.arcs.length + 1 + nd.J.length + nd.rt = phBase p nd + nd.rt := by
    unfold phBase jBase; omega
  have hphc : phBase p nd + nd.k ≤ p + nodeSize nd := by unfold phBase jBase nodeSize; omega

  refine XRuns.seqs_cons (chD_runs A6 (c + 4 + 3 * mc) nj (p + 4 + 3 * nd.arcs.length) p rb
    nd.J.length nd.rt nd.k (nd.ph nd.rt) v6_41 f39 v6_40 v6_4 v6_13 v6_0
    (by rw [E6 _ (by unfold nodeSize at hprb; omega)]; exact hat.hnj)
    (by rw [E6 _ (by unfold nodeSize at hprb; omega)]; exact hat.hrt)
    (by rw [hphrt, E6 _ (by omega)]; exact hat.hph _ hrtk)
    (by rw [E6 _ (by unfold nodeSize at hprb; omega)]; exact hat.hk)
    ⟨by unfold nodeSize at hprb; omega, by unfold nodeSize at hprb; omega, by omega⟩
    (by omega)).frame (fun A7 H7 => ?_)
  obtain ⟨⟨g40, g43, g30, g32, g39, ga, gf, ged, ge⟩, fv7, -, -⟩ := H7
  clear v6_41 f39 v6_40 v6_4 v6_13 f32 hphrt
  have E7 : ∀ n, n < c → A7.e n = A.e n := fun n hn => by rw [ge n (by omega), E6 n hn]
  have v7_0 : A7.v 0 = 1 := by rw [fv7 0 (by decide)]; exact v6_0
  have v7_33 : A7.v 33 = ((c + 4 + 3 * mc + 1 + nj : ℕ) : ℤ) := by
    rw [fv7 33 (by decide)]; exact f33
  have g40' : A7.v 40 = ((phBase p nd : ℕ) : ℤ) := by
    rw [g40]; unfold phBase jBase; congr 1; omega
  clear g40 f33 v6_0

  refine XRuns.seqs_cons (loop4_runs h A7 (c + 4 + 3 * mc + 1 + nj) (by omega) (by omega) g30 g32
    g40' v7_33 v7_0 E7).frame (fun A8 H8 => ?_)
  obtain ⟨⟨h32, h40, h33, ha, hf, he, hP⟩, fv8, -, -⟩ := H8
  rw [hcnt] at h33 he hP
  have E8 : ∀ n, n < c → A8.e n = A.e n := fun n hn => by rw [he n (by omega), E7 n hn]
  have v8_0 : A8.v 0 = 1 := by rw [fv8 0 (by decide)]; exact v7_0
  have v8_43 : A8.v 43 = (nd.ph nd.rt : ℤ) := by rw [fv8 43 (by decide)]; exact g43
  have v8_2 : A8.v 2 = c := by
    rw [fv8 2 (by decide), fv7 2 (by decide), fv6 2 (by decide), fv5 2 (by decide)]; exact v4_2
  have v8_39 : A8.v 39 = nj := by rw [fv8 39 (by decide)]; exact g39
  clear g30 g32 g40' v7_33 v7_0 g43 g39 h32 h40 v2_4

  refine XRuns.seqs_cons (chE_runs A8 (c + 4 + 3 * mc + 1 + nj + cnt) c (nd.ph nd.rt) h33 v8_43
    v8_2 v8_0 (by omega)).frame (fun A9 H9 => ?_)
  obtain ⟨⟨k15, k2, k14, ka, kf, keq, ke⟩, fv9, -, -⟩ := H9
  clear h33 v8_43 v8_0
  refine (XRuns.seqs_nil A9).mono le_rfl le_rfl ?_
  rintro B rfl
  have Ea : ∀ n, n < c + 4 + 3 * mc → B.e n = A5.e n := fun n hn => by
    rw [ke n (by omega), he n (by omega), ge n (by omega), fe n (by omega)]
  have Fsize : nodeSize (nd.child (subL nd.J lo hi) S) = 5 + 3 * mc + nj + (cnt + 1) := by
    unfold nodeSize
    rw [← OA_full nd (subL nd.J lo hi) S, ← OJ_full nd S lo hi hhiJ, hmc, hnj, ← hcnt]; rfl
  refine ⟨child_nodeAt A4 A5 B nd lo hi c S mc nj cnt hmc hnj hcnt hhiJ ee0 ee1 ee2 ee darc Ea
      (by rw [ke _ (by omega), he _ (by omega)]; exact ged)
      (fun j hj => by rw [ke _ (by omega), he _ (by omega), ge _ (by omega)]; exact fJ j hj)
      (fun x hx => by rw [ke _ (by omega)]; exact hP x hx) keq
      (by rw [kf, hf, gf, ff, ef]), k15, ?_, ?_, fun n hn => ?_, fun n hn => ?_⟩
  · change B.v 14 = _
    rw [k14, v8_39, ← OJ_full nd S lo hi hhiJ, hnj]
  · change B.v 2 = _
    rw [k2, Fsize]; push_cast; ring
  · rw [ke n (by omega)]; exact E8 n hn
  · rw [kf, hf, gf, ff, ef, df n (by omega), cf, bf, af]

theorem child_ok : ChildSpec childProg := by
  intro K O A p nd N M NJ lo hi rb c S hat hwf hp hlo hhi hlohi hhiJ hrb hprb hsh hrt hfp hrbc
    hone hroom
  have h : ChCtx K A p nd N M NJ lo hi rb c S :=
    ⟨hat, hwf, hp, hlo, hhi, hlohi, hhiJ, hrb, hprb, hsh, hrt, hfp, hrbc, hone, hroom⟩
  refine (child_core (O := O) h).frame.mono ?_ (by simp) ?_
  · simp only [wcost_chA, wcost_chB, wcost_chC, wcost_chD, wcost_chE]
    nlinarith
  · rintro B ⟨⟨h1, h2, h3, h4, h5, h6⟩, fv, fc, fa⟩
    refine ⟨h1, h2, h3, h4, h5, h6, fun t ht => fa t ?_, fun x hx hxw => fv x ?_,
      fc 0 (by decide), fc 1 (by decide)⟩
    · intro hm
      have : childProg.wa = [1] := by decide
      rw [this, List.mem_singleton] at hm
      exact ht hm
    · intro hm
      simp only [GKeep, List.mem_cons, List.not_mem_nil, or_false, not_or] at hxw
      have hx' : x.val < 16 := hx
      revert hm hxw hx'
      revert x
      decide

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

def leafA : XS := seqs [.setc 44 3, .add 44 4 44,
  .setc 46 1, .add 46 4 46, .eget 45 46,
  .setc 47 3, .mul 47 47 45,
  .setc 48 5, .add 48 4 48, .add 48 48 47,
  .eget 49 48, .eset 44 49]

def leafBody : XS := seqs [.setc 52 3, .mul 52 52 50, .add 52 4 52,
  .setc 53 4, .add 52 52 53,
  .eget 53 52,
  .add 54 52 0, .eget 55 54,
  .add 54 54 0, .fget 11 54,
  .add 53 2 53, .eget 53 53,
  .add 55 2 55, .eget 55 55,
  .sub 53 53 55,
  .ite 53 (.radd 10 10 11) .skip]

def leafUpd : XS := seqs [.mov 5 0, .rsub 14 14 14, .radd 1 10 14, .mov 6 2, .eget 7 4, .mov 8 46]

def leafD : XS := seqs [.add 46 48 0, .add 47 46 49, .eget 47 47,
  .rsub 12 10 0,
  .rite 12 (seqs [.eset 47 0, .fset 47 10, .rsub 13 10 1,
      .rite 13 leafUpd (seqs [.sub 52 5 0, .ite 52 leafUpd .skip])]) .skip,
  .eget 52 4, .add 2 2 52, .add 2 2 45, .add 2 2 0]

def leafProg : XS := seqs [leafA, .flow 4 2, .rsub 10 10 10, xfor 50 51 45 0 leafBody, leafD]

theorem readX_leaf {B : XSt} {p : ℕ} {nd : Node} {t : ℕ} (h : NodeAt B p nd)
    (ht : B.e (p + 3) = t) : readX B p = leafQ nd t := by
  unfold readX leafQ Node.net
  rw [h.hk, h.hm, h.hrt, ht]
  simp only [Int.toNat_natCast]
  congr 2
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hi : i < nd.arcs.length := h2
    obtain ⟨e1, e2, e3⟩ := h.harc i hi
    rw [e1, e2, e3, List.getD_eq_getElem _ _ hi]
    simp only [Int.toNat_natCast]

noncomputable def cutL (l : List Arc) (S : Finset ℕ) : ℝ :=
  (l.map (fun e => if e.head ∈ S ∧ e.tail ∉ S then e.capacity else 0)).sum

theorem cutL_take_succ (l : List Arc) (S : Finset ℕ) (i : ℕ) (hi : i < l.length) :
    cutL (l.take (i + 1)) S = cutL (l.take i) S +
      (if (l.getD i default).head ∈ S ∧ (l.getD i default).tail ∉ S
        then (l.getD i default).capacity else 0) := by
  unfold cutL
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.getD_eq_getElem _ _ hi]
  simp only [Option.toList_some, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]

theorem leafCut_eq_cutL (nd : Node) (S : Finset ℕ) :
    leafCut nd S = cutL (nd.arcs.take nd.arcs.length) S := by
  rw [List.take_length]; rfl

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

structure LeafA1 (A : XSt) (p : ℕ) (nd : Node) (t : ℕ) (B : XSt) : Prop where
  he : ∀ n, n ≠ p + 3 → B.e n = A.e n
  ht : B.e (p + 3) = t
  hf : B.f = A.f
  ha : B.a = A.a
  hc : B.c = A.c
  hv : ∀ z : Fin NV, z.val < 44 → B.v z = A.v z
  v45 : B.v 45 = nd.arcs.length
  v48 : B.v 48 = (p + 5 + 3 * nd.arcs.length : ℕ)
  v49 : B.v 49 = t

set_option maxHeartbeats 4000000 in
theorem leafA_runs {K : ℕ} {O : ExactQuery → ExactAnswer} (A : XSt) (p : ℕ) (nd : Node) (t : ℕ)
    (hnd : NodeAt A p nd) (hJ : nd.J = [t]) (hp : A.v 4 = p)
    (hK : p + 5 + 3 * nd.arcs.length + 100 ≤ K) :
    XRuns K O leafA A (wcost leafA) 0 (LeafA1 A p nd t) := by
  apply wp_ok
  have hm := hnd.hm
  have ht : A.e (jBase p nd + 0) = (t : ℤ) := by
    rw [hnd.hJ 0 (by simp [hJ])]; simp [hJ]
  unfold jBase at ht
  have a1 : ((p : ℤ) + 1).toNat = p + 1 := by omega
  have a2 : ((p : ℤ) + 5 + 3 * (nd.arcs.length : ℤ)).toNat = p + 5 + 3 * nd.arcs.length := by omega
  have a3 : ((p : ℤ) + 3).toNat = p + 3 := by omega
  rw [add_zero] at ht
  simp (config := {decide := true}) only [leafA, seqs, wp, XSt.setv_v, XSt.setv_a, XSt.setv_e,
    XSt.setv_f, XSt.setv_c, XSt.sete_v, XSt.sete_a, XSt.sete_f, XSt.sete_c, if_true, if_false, hp,
    a1, hm, a2, a3, ht]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (rw [abs_le]; constructor <;> omega)
  all_goals try omega
  constructor
  · intro n hn; simp [hn]
  · simp
  · simp
  · simp
  · simp
  · intro z hz
    have : z ≠ 44 ∧ z ≠ 45 ∧ z ≠ 46 ∧ z ≠ 47 ∧ z ≠ 48 ∧ z ≠ 49 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; revert hz; decide)
    simp [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2]
  · simp
  · simp
  · simp

end ChenCapacityTerminals.Exact.XV


end


