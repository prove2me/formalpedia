-- Prove2me | Definitions.hex_fe.hex_80.Def_TCS500_C_Proofs
-- name    : TCS500_C_Proofs
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:42.857252+00:00
-- url     : https://prove2.me/theorems/fe8091a3-2e24-5099-bd89-6214319de43a
-- title:
--   TCS500 · Propositional proof systems, reductions and average-case complexity
-- statement:
--   Defines propositional proof systems and their size bounds, modular Frege formulas, problem reductions and average-case requirements.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-0006, TCS-0012, TCS-1253, TCS-5010, TCS-5114, TCS-5332, TCS-6588, TCS-6601, TCS-6602, TCS-6656, TCS-6660, TCS-6663, TCS-6684, TCS-6734, TCS-7160, TCS-7238, TCS-7281.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/ProofSystems.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/ModFrege.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Reductions.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Average.lean

import Definitions.hex_36.hex_f5.Def_TCS500_C_Circuits

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupC/ProofSystems.lean -/
section
namespace Atlas500.GroupC
open AtlasA
noncomputable section

abbrev Clause (n : ℕ) := Finset (Fin n × Bool)
def satCNF {n} (F : List (Clause n)) := ∃ v : Cube n, ∀ D ∈ F, ∃ l ∈ D, v l.1=l.2
def cnfBits {n} (F : List (Clause n)) := triples (F.map (fun c => ((List.finRange n).flatMap (fun i => [(i,false),(i,true)])).filter (fun l => l ∈ c)))
def refutes {A : Type} (step : List A → A → Prop) (L : List A) (zero : A) :=
  L.getLast? = some zero ∧ ∀ i : Fin L.length, step (L.take i.val) L[i.val]
def resolution {n} (F : List (Clause n)) (history : List (Clause n)) (D : Clause n) :=
  D ∈ F ∨ ∃ (i : Fin n) (A B : Clause n), (∀ l ∈ A ∪ B, l.1 ≠ i) ∧
    insert (i,true) A ∈ history ∧ insert (i,false) B ∈ history ∧ D=A∪B
def TCS5332 : Prop := detPoly (fun x r => ∀ n (F : List (Clause n)) (s : ℕ),
  1 ≤ s → x=cnfBits F ++ unary s → (satCNF F → r.yes=true) ∧
  ((∃ L, L.length ≤ s ∧ refutes (resolution F) L ∅) → r.yes=false))

abbrev ParClause (n : ℕ) := Finset (Subsets n × Bool)
def parTrue {n} (x : Cube n) (D : ParClause n) := ∃ p ∈ D,
  decide ((p.1.filter (fun i => x i)).card % 2 = 1) = p.2
def liftClause {n} (D : Clause n) : ParClause n := D.image (fun l => ({l.1},l.2))
def parResolution {n} (F : List (Clause n)) (past : List (ParClause n)) (D : ParClause n) :=
  (∃ c ∈ F, D=liftClause c) ∨ (∃ A ∈ past, ∀ x, parTrue x A → parTrue x D) ∨
  ∃ (p : Subsets n) (A B : ParClause n), insert (p,false) A ∈ past ∧ insert (p,true) B ∈ past ∧ D=A∪B
def TCS1253 : Prop := ∀ C k : ℕ, 1 ≤ C → 1 ≤ k → ∃ (n : ℕ) (F : List (Clause n)),
  (∀ i : Fin n, ∃ D ∈ F, ∃ b, (i,b) ∈ D) ∧ ¬satCNF F ∧ ∀ L, refutes (parResolution F) L ∅ →
  C*(n + F.length + (F.map Finset.card).sum + 1)^k < L.length

inductive Hilbert where
  | v (extension : Bool) (index : ℕ)
  | neg (p : Hilbert)
  | arr (p q : Hilbert)
  deriving DecidableEq
def Hilbert.vars : Hilbert → Finset (Bool × ℕ)
  | .v b i => {(b,i)}
  | .neg a => a.vars
  | .arr a b => a.vars ∪ b.vars
def Hilbert.val (x : Bool × ℕ → Bool) : Hilbert → Bool
  | .v b i => x (b,i)
  | .neg a => !(a.val x)
  | .arr a b => !(a.val x) || b.val x
def Hilbert.bits : Hilbert → ℕ
  | .v _ i => 2 + (codeNat i).length
  | .neg a => 2+a.bits
  | .arr a b => 2+a.bits+b.bits
def hilAxiom (i : Fin 3) (p : Hilbert) : Prop := match i.val with
  | 0 => ∃ a b, p = .arr a (.arr b a)
  | 1 => ∃ a b c, p = .arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c))
  | _ => ∃ a b, p = .arr (.arr (.neg b) (.neg a)) (.arr a b)
def ordinary (a : Hilbert) := ∀ j, (true,j) ∉ a.vars
/-- History is stored in reverse order. Size includes the prefix, each formula,
justification tags, and both binary references at a modus-ponens step. -/
inductive Derive (ext : Bool) (target : Hilbert) : List Hilbert → Finset ℕ → ℕ → Prop
  | start : Derive ext target [] ∅ 0
  | ax {h S l} (p : Hilbert) (i : Fin 3) : Derive ext target h S l → hilAxiom i p →
    (∀ j, (true,j) ∈ p.vars → j ∈ S) → Derive ext target (p::h) S (l+3+p.bits)
  | mp {h S l} (a b : Hilbert) (i j : ℕ) : Derive ext target h S l →
    h.reverse[i]? = some a → h.reverse[j]? = some (.arr a b) →
    Derive ext target (b::h) S (l+3+b.bits+(codeNat (i+1)).length+(codeNat (j+1)).length)
  | extend {h S l} (i : ℕ) (p : Hilbert) : Derive ext target h S l → ext = true →
    i ∉ S → (true,i) ∉ target.vars → (∀ j, (true,j) ∈ p.vars → j ∈ S) →
    Derive ext target (.arr p (.v true i):: .arr (.v true i) p ::h) (insert i S)
      (l+6+(Hilbert.arr p (.v true i)).bits+(Hilbert.arr (.v true i) p).bits)
def hilProof (ext : Bool) (p : Hilbert) (s : ℕ) :=
  ordinary p ∧ ∃ (h : List Hilbert) (S : Finset ℕ) (l : ℕ),
    Derive ext p (p::h) S l ∧ s = l + (codeNat (h.length+1)).length
def TCS6663 : Prop := ∃ C k : ℕ, 1 ≤ C ∧ 1 ≤ k ∧ ∀ p s, hilProof true p s →
  ∃ t, hilProof false p t ∧ t ≤ C*(s+2)^k
/-- TCS-6601 has one variable alphabet. Its ordinary and extension variables
share indices; freshness is checked against every preceding formula. -/
def Hilbert.publicBits : Hilbert → ℕ
  | .v _ i => 2 + (satNat i).length
  | .neg p => 2 + p.publicBits
  | .arr p q => 2 + p.publicBits + q.publicBits

inductive CardEF (target : Hilbert) : List Hilbert → Finset ℕ → ℕ → Prop
  | start : CardEF target [] ∅ 0
  | ax {h S l} (p : Hilbert) (i : Fin 3) : CardEF target h S l → ordinary p → hilAxiom i p →
    CardEF target (p::h) S (l+2+(satNat (i.val+1)).length+p.publicBits)
  | mp {h S l} (a b : Hilbert) (i j : ℕ) : CardEF target h S l →
    h.reverse[i]? = some a → h.reverse[j]? = some (.arr a b) →
    CardEF target (b::h) S (l+2+(satNat (i+1)).length+(satNat (j+1)).length+b.publicBits)
  | extend {h S l} (i : ℕ) (p : Hilbert) : CardEF target h S l → ordinary p →
    (false,i) ∉ target.vars → (false,i) ∉ p.vars → (∀ q ∈ h, (false,i) ∉ q.vars) →
    (∀ j, (false,j) ∈ p.vars → (false,j) ∈ target.vars ∨ j ∈ S) →
    CardEF target (.arr p (.v false i) :: .arr (.v false i) p :: h) (insert i S)
      (l+4+(satNat i).length+(Hilbert.arr (.v false i) p).publicBits+(Hilbert.arr p (.v false i)).publicBits)

def TCS6601 : Prop := ∀ C k : ℕ, 1 ≤ C → 1 ≤ k → ∃ p, ordinary p ∧ (∀ x, p.val x=true) ∧
  ∀ h S l, CardEF p (p::h) S l → C*(p.publicBits+2)^k < l+(satNat (h.length+1)).length

abbrev Poly (n : ℕ) := (Fin n → ℝ) → ℝ
def affine {n} (v : Fin n → ℝ) (b : ℝ) : Poly n := fun x => (∑ i, v i*x i)-b
def proofLine {n} (ls : Bool) (I h : List (Poly n)) (p : Poly n) :=
  p ∈ I ∨ p=(fun _ => 0) ∨ p=(fun _ => 1) ∨
  (∃ i, p=(fun x => x i) ∨ p=(fun x => 1-x i)) ∨
  (∃ a ∈ h, ∃ b ∈ h, ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ p=(fun x => α*a x + β*b x)) ∨
  (ls=false ∧ ∃ (v : Fin n → ℤ) (b : ℝ), affine (fun i => (v i : ℝ)) b ∈ h ∧
    p=affine (fun i => (v i:ℝ)) (⌈b⌉ : ℤ)) ∨
  (ls=true ∧ ∃ i, (p=(fun x => (x i)^2-x i) ∨ p=(fun x => x i-(x i)^2)) ∨
    ∃ (v : Fin n → ℝ) (b : ℝ), affine v b ∈ h ∧
      (p=(fun x => x i * affine v b x) ∨ p=(fun x => (1-x i) * affine v b x)))
def TCS5114 : Prop := ∃ (C : ℝ) (k : ℕ), 1 ≤ C ∧ 1 ≤ k ∧ ∀ n m : ℕ, 1 ≤ n →
  ∀ (v : Fin m → Fin n → ℝ) (b : Fin m → ℝ), let I := List.ofFn (fun i => affine (v i) (b i))
  ∀ H, refutes (proofLine false I) H (fun _ => -1) → ∃ L,
    refutes (proofLine true I) L (fun _ => -1) ∧ L.length ≤ C*(n+m+H.length+1 : ℕ)^k

end
end Atlas500.GroupC
end


/- Source: Atlas500/GroupC/ModFrege.lean -/
section
namespace Atlas500.GroupC
open AtlasA
namespace MF
mutual
  inductive Form (p : ℕ) where
    | bit (b : Bool) | var (i : ℕ) | neg (a : Form p)
    | bin (conj : Bool) (a b : Form p) | gate (j : Fin p) (args : Args p)
  inductive Args (p : ℕ) where | nil | cons (a : Form p) (l : Args p)
end
def Args.len {p} : Args p → ℕ | .nil => 0 | .cons _ l => 1+l.len
def Args.snoc {p} : Args p → Form p → Args p | .nil,a => .cons a .nil | .cons b l,a => .cons b (l.snoc a)
mutual
  def Form.enc {p} : Form p → Bits
    | .bit b => [false,false,b] | .var i => [false,true,false]++codeNat i
    | .neg a => [false,true,true]++a.enc | .bin b a c => [true,false,!b]++a.enc++c.enc
    | .gate j l => [true,true,false]++codeNat j.val++codeNat l.len++l.enc
  def Args.enc {p} : Args p → Bits | .nil => [] | .cons a l => a.enc++l.enc
end
mutual
  def Form.depth {p} (parent : Option Bool) : Form p → ℕ
    | .bit _ | .var _ => 0 | .neg a => 1+a.depth none
    | .bin b a c => (if parent=some b then 0 else 1)+max (a.depth (some b)) (c.depth (some b))
    | .gate _ l => 1+l.depth
  def Args.depth {p} : Args p → ℕ | .nil => 0 | .cons a l => max (a.depth none) l.depth
end
inductive Term {p} : Form p → Prop
  | empty : Term (.bit true) | pos (i) : Term (.var i) | neg (i) : Term (.neg (.var i))
  | conj {a b} : Term a → Term b → Term (.bin true a b)
inductive Dnf {p} : Form p → Prop
  | empty : Dnf (.bit false) | term {a} : Term a → Dnf a
  | disj {a b} : Dnf a → Dnf b → Dnf (.bin false a b)
def Form.ordinaryEval {p} (v : ℕ → Bool) : Form p → Bool
  | .bit b => b | .var i => v i | .neg a => !(a.ordinaryEval v)
  | .bin f a b => if f then a.ordinaryEval v && b.ordinaryEval v else a.ordinaryEval v || b.ordinaryEval v
  | .gate .. => false
def imp {p} (a b : Form p) := Form.bin false (.neg a) b
def eqv {p} (a b : Form p) := Form.bin true (imp a b) (imp b a)
def scheme {p} (z : ℕ) (f : Form p) := ∃ a b c : Form p, match z with
  | 1 => f=imp a (imp b a) | 2 => f=imp (imp a (imp b c)) (imp (imp a b) (imp a c))
  | 3 => f=imp (imp (.neg b) (.neg a)) (imp a b)
  | 4 => f=imp (.bin true a b) a | 5 => f=imp (.bin true a b) b
  | 6 => f=imp a (imp b (.bin true a b)) | 7 => f=imp a (.bin false a b)
  | 8 => f=imp b (.bin false a b)
  | 9 => f=imp (imp a c) (imp (imp b c) (imp (.bin false a b) c))
  | 10 => f=.bit true | 11 => f=.neg (.bit false)
  | 12 => ∃ j : Fin p, j.val=0 ∧ f=.gate j .nil
  | 13 => ∃ j : Fin p, j.val ≠ 0 ∧ f=.neg (.gate j .nil)
  | 14 => ∃ (j k : Fin p) (l : Args p), k.val=(j.val+p-1)%p ∧ f=eqv (.gate j (l.snoc a))
      (.bin false (.bin true (.gate j l) (.neg a)) (.bin true (.gate k l) a))
  | _ => False
structure Line (p : ℕ) where
  f : Form p
  label : ℕ
  i : ℕ
  j : ℕ
def proof {p} (L : List (Line p)) (d : ℕ) (goal : Form p) :=
  (L.getLast?.map Line.f)=some goal ∧ ∀ a : Fin L.length, let l := L[a.val]
    l.f.depth none ≤ d ∧ (scheme l.label l.f ∨ (l.label=15 ∧
      ∃ i j : Fin L.length, i.val<a.val ∧ j.val<a.val ∧ l.i=i.val+1 ∧ l.j=j.val+1 ∧
        L[j.val].f=imp L[i.val].f l.f))
def size {p} (L : List (Line p)) := (codeNat L.length).length +
  (L.map fun z => (codeNat z.label).length+z.f.enc.length+
    (if z.label=15 then (codeNat z.i).length+(codeNat z.j).length else 0)).sum
end MF
def TCS6602 : Prop := ∀ p : ℕ, p.Prime → ∃ (M : TM) (a b : ℕ) (F : ℕ → MF.Form p), Deterministic M ∧
  (∀ n ≥ 1, MF.Dnf (F n) ∧ (∀ v, (F n).ordinaryEval v=true) ∧ n ≤ (F n).enc.length ∧
    (F n).enc.length ≤ poly a b (n+1) ∧ outcome M (List.replicate n true) (poly a b (n+1)) (fun r => r.output=(F n).enc)) ∧
  ∀ d r N : ℕ, 1 ≤ d → 1 ≤ r → 1 ≤ N → ∃ n ≥ N, ∀ L, MF.proof L d (F n) → n^r < MF.size L
end Atlas500.GroupC
end


/- Source: Atlas500/GroupC/Reductions.lean -/
section
namespace Atlas500.GroupC
open AtlasA
noncomputable section

def threeSatReduction (target : Bits → Prop → Prop) :=
  ∃ f, FP f ∧ ∀ n (F : List (Clause n)), (∀ c ∈ F, c.card ≤ 3) → target (f (cnfBits F)) (satCNF F)
def TCS0006 : Prop := ∀ ε δ : ℚ, 0 < ε → 0 < δ → ε+δ < 1 → ∃ q : ℕ, 2 ≤ q ∧
  threeSatReduction (fun x sat => ∃ (n : ℕ) (arcs : List (Fin n × Fin n × Equiv.Perm (Fin q))),
    2 ≤ n ∧ arcs ≠ [] ∧ (∀ e ∈ arcs, e.1 ≠ e.2.1) ∧ x = unary n ++ listCode
      (fun e : Fin n × Fin n × Equiv.Perm (Fin q) => codeNat e.1.val ++ codeNat e.2.1.val ++ tourBits e.2.2) arcs ∧
    let score (p : Fin n → Fin q) := ((arcs.filter (fun e => e.2.2 (p e.1)=p e.2.1)).length:ℚ)/arcs.length
    (sat → ∃ p, 1-ε ≤ score p) ∧ (¬sat → ∀ p, score p ≤ δ))
def TCS7160 : Prop := by
  classical exact ∀ η : ℚ, 0 < η → η < 1/2 → ∃ δ : ℚ, 0 < δ ∧ δ < 1/2 ∧
    threeSatReduction (fun x sat => ∃ (n d k : ℕ) (G : Graph n), 2 ≤ n ∧ 1 ≤ d ∧
      (k:ℚ)=δ*n ∧ x=graphBits G ∧ (∀ i, (G.neighborFinset i).card=d) ∧
      (sat → ∃ S : Subsets n, S.card=k ∧ (crossing G S:ℚ) ≤ η*(d*k)) ∧
      (¬sat → ∀ S : Subsets n, S.card=k → (1-η)*(d*k) ≤ (crossing G S:ℚ)))
def gw := sInf {r : ℝ | ∃ θ : ℝ, 0 < θ ∧ θ ≤ Real.pi ∧ r=2*θ/(Real.pi*(1-Real.cos θ))}
def TCS7281 : Prop := ∀ ε : ℚ, 0 < ε → (ε:ℝ) < 1-gw → ∃ a b : ℚ, 0 < b ∧ b < a ∧ a ≤ 1 ∧
  ((b/a : ℚ):ℝ) < gw+ε ∧ threeSatReduction (fun x sat => ∃ (n : ℕ) (G : Graph n),
    let m := sizeSet G Finset.univ
    x=graphBits G ∧ 0 < m ∧ (sat → ∃ S, a*m ≤ (crossing G S:ℚ)) ∧
    (¬sat → ∀ S, (crossing G S:ℚ) ≤ b*m))

structure MultiCut where
  n : ℕ
  arcs : List (Fin n × Fin n)
  loopless : ∀ e ∈ arcs, e.1 ≠ e.2
  term : Subsets n
  budget : ℕ
def MultiCut.enc (I : MultiCut) := unary I.n ++ listCode (fun e : Fin I.n × Fin I.n =>
  codeNat (min e.1 e.2).val ++ codeNat (max e.1 e.2).val) I.arcs ++ setBits I.term ++ codeNat I.budget
def MultiCut.yes (I : MultiCut) := ∃ del : Subsets I.arcs.length, del.card ≤ I.budget ∧
  ∀ a ∈ I.term, ∀ b ∈ I.term, a ≠ b → ¬ Relation.ReflTransGen (fun i j =>
    ∃ t : Fin I.arcs.length, t ∉ del ∧ (I.arcs[t.val]=(i,j) ∨ I.arcs[t.val]=(j,i))) a b
def TCS6660 : Prop := ∃ (M : TM) (a b c d : ℕ), ∀ I : MultiCut,
  let t := poly a b I.enc.length
  let ok (r : Result) (J : MultiCut) := J.enc=r.output ∧ J.enc.length ≤ poly c d I.budget ∧ J.budget ≤ poly c d I.budget
  everyRun M I.enc t (fun r => ∃ J, ok r J) ∧ 2/3 ≤ chance M I.enc t (fun r => ∃ J, ok r J ∧ (I.yes ↔ J.yes))

def px (x : Bits) (k : ℕ) := pair x (List.replicate k true)
def advNP (L : Lang) := ∃ (B : Lang) (advice : ℕ → Bits) (a b : ℕ), NP B ∧
  (∀ n, (advice n).length ≤ poly a b n) ∧ ∀ x, ¬L x ↔ B (pair x (advice x.length))
def compress (Q : Bits → ℕ → Prop) (kernel : Bool) :=
  ∃ (f : Bits → Bits) (R : Lang) (a b : ℕ), FP f ∧ ∀ x k,
    let y := f (px x k)
    y.length ≤ poly a b k ∧ if kernel then ∃ z j, y=px z j ∧ (Q x k ↔ Q z j) else (Q x k ↔ R y)
def TCS6734 : Prop := ∃ Q : Bits → ℕ → Prop, CompleteNP (fun b => ∃ x k, b=px x k ∧ Q x k) ∧
  compress Q false ∧ (compress Q true → ∀ L, NP L → advNP L)

def TCS6588 : Prop := ∃ (A : TM) (a c K q : ℕ), 1 ≤ a ∧ 1 ≤ c ∧ ∀ n m (r : Fin n) (T : Subsets n)
    (u v : Fin m → Fin n) (w : Fin m → ℚ), 2 ≤ n → r ∉ T → 1 ≤ T.card → (∀ i, 0 ≤ w i) →
  let feasible (S : Subsets m) := ∀ t ∈ T, Relation.ReflTransGen (fun i j =>
    ∃ e ∈ S, u e=i ∧ v e=j) r t
  (∃ S, feasible S) →
  let x := unary n ++ codeNat r.val ++ setBits T ++ listCode id (List.ofFn fun i =>
    codeNat (u i).val ++ codeNat (v i).val ++ ratBits (w i))
  let t := poly K q x.length
  everyRun A x t (fun z => ∃ S, feasible S ∧ z.output=setBits S) ∧
    2/3 ≤ chance A x t (fun z => ∃ S, feasible S ∧ z.output=setBits S ∧ ∀ F, feasible F →
      (∑ i ∈ S, (w i:ℝ)) ≤ a*(log₂ (T.card+2))^c*(∑ i ∈ F, (w i:ℝ)))

end
end Atlas500.GroupC
end


/- Source: Atlas500/GroupC/Average.lean -/
section
namespace Atlas500.GroupC
open AtlasA
noncomputable section

def finiteAvg {A : Type} [Fintype A] (f : A → ℝ) := (∑ a, f a)/Fintype.card A
def sampler (S : (n : ℕ) → Bits → Bits) (a b : ℕ) := ∃ f, FP f ∧
  ∀ n ≥ 1, ∀ r : Cube (poly a b n), S n (List.ofFn r) = f (pair (unary n) (List.ofFn r))
def TCS0012 : Prop := (¬∀ L, NP L → P L) →
  ∃ (L : Lang) (S : (n : ℕ) → Bits → Bits) (a b : ℕ), NP L ∧ sampler S a b ∧
  ¬∃ (M : TM) (η C : ℝ) (k : ℕ) (T : ℕ → Bits → ℕ), Deterministic M ∧ 0 < η ∧ 0 < C ∧
    (∀ n ≥ 1, ∀ x, outcome M (pair (unary n) x) (T n x) (correct (L x))) ∧
    ∀ n ≥ 1, avg (fun r : Cube (poly a b n) => ((T n (S n (List.ofFn r)) : ℕ):ℝ)^η) ≤ C*(n+1)^k

/-- Any fixed efficient universal machine can simulate an arbitrary *fixed* decoder
with constant extra program bits and a polynomial slowdown in the whole time bound. -/
def efficientUniversal (U : TM) := ∀ M : TM, ∃ (headCode : Bits) (a b : ℕ), ∀ (p : Bits) (x : Bits) t,
  chance M p t (fun r => r.output=x) ≤ chance U (headCode++p) (poly a b (t+p.length)) (fun r => r.output=x)
def TCS5010 : Prop := ∀ U : TM, efficientUniversal U →
  ∀ (S : (n : ℕ) → Bits → Bits) (a b : ℕ), sampler S a b →
  (∀ n ≥ 2, ∀ r : Cube (poly a b n), (S n (List.ofFn r)).length=n) →
  ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ n ≥ 2, ∀ x : Bits,
  let px := avg (fun r : Cube (poly a b n) => if S n (List.ofFn r)=x then 1 else 0)
  0 < px → ∃ p : Bits, p.length ≤ ⌈log₂ (1/px)⌉₊ + c*⌈log₂ (n+2)⌉₊ ∧
    2/3 ≤ chance U p ((n+2)^d) (fun r => r.output=x)

def undirected {n} (E : Finset (Arc n)) (S : Subsets n) : Graph n where
  Adj i j := i ≠ j ∧ ((min i j,max i j) ∈ E ∨ i ∈ S ∧ j ∈ S)
  symm := by constructor; intro u v h; rcases h with ⟨ne,h⟩; exact ⟨ne.symm, by simpa [min_comm,max_comm,and_comm] using h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def pcGraph {n} (A : TM) (a b k : ℕ) (S : Subsets n) (planted : Bool) :=
  finiteAvg (fun E : Finset (Arc n) =>
    let x := codeNat n ++ codeNat k ++ (graphBits (undirected E S)).drop (n+1)
    chance A x (poly a b x.length) (fun r => r.yes = planted))
def TCS6656 : Prop := ∀ ε : ℝ, 0 < ε → ε < 1/2 →
  ¬∃ (A : TM) (a b N : ℕ), (∀ x, everyRun A x (poly a b x.length) (fun _ => True)) ∧
    ∀ n ≥ max N 2, let k := ⌊(n:ℝ)^(1/2-ε)⌋₊
      let choices := Finset.univ.filter (fun S : Subsets n => S.card=k)
      (2/3:ℝ) ≤ (pcGraph (n:=n) A a b k ∅ false +
        (∑ S ∈ choices, pcGraph A a b k S true)/choices.card)/2

def overlap {n q} (u v : Fin n → Fin q) : ℝ :=
  sSup {r : ℝ | ∃ p : Equiv.Perm (Fin q), r=((Finset.univ.filter (fun i => u i=p (v i))).card:ℝ)/n}
def graphProb {n q} (same other : ℚ) (labels : Fin n → Fin q) (E : Finset (Arc n)) : ℝ :=
  (∏ e ∈ (Finset.univ : Finset (Arc n)).filter (fun e => e.1<e.2),
    let z : ℝ := (if labels e.1=labels e.2 then same else other)/n
    if e ∈ E then z else 1-z)
def TCS6684 : Prop := ∃ (q : ℕ) (a b : ℚ) (δ : ℝ) (M : TM) (K d N : ℕ),
  5 ≤ q ∧ 0 < b ∧ b < a ∧ 0 < δ ∧ (a-b)^2 < q*(a+(q-1:ℕ)*b) ∧
  (∀ n (G : Graph n), everyRun M (graphBits G) (poly K d n) (fun r => ∃ z : Fin n → Fin q, r.output=assignBits z)) ∧
  ∀ n ≥ max N (max 1 ⌈a⌉₊), (1/(q:ℝ))+δ ≤ finiteAvg (fun σ : Fin n → Fin q =>
    ∑ E ∈ (Finset.univ.filter (fun e : Arc n => e.1<e.2)).powerset,
      graphProb a b σ E * ∑ z : Fin n → Fin q,
        chance M (graphBits (undirected E ∅)) (poly K d n) (fun r => r.output=assignBits z) * overlap σ z)

def randomClause {n} (D : Clause n) := D.card=3 ∧ (D.image Prod.fst).card=3
def TCS7238 : Prop := by
  classical
  exact ∃ (C a b : ℕ) (M : TM), 6 ≤ C ∧
  (∀ x, everyRun M x (poly a b x.length) (fun r => r.yes=true →
    ∃ (n : ℕ) (F : List (Clause n)), (∀ D ∈ F, D.card ≤ 3) ∧ x=cnfBits F ∧ ¬satCNF F)) ∧
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ max N 3,
    let Ω := Finset.univ.filter (fun F : Fin (C*n) → Clause n => ∀ i, randomClause (F i))
    (1-ε) ≤ (∑ F ∈ Ω, let x := cnfBits (List.ofFn F)
      chance M x (poly a b x.length) (fun r => r.yes=true))/Ω.card

end
end Atlas500.GroupC
end


/-- The TCS-5010 predicate from this collection of definitions. -/
noncomputable def TCS500_C_Proofs := @Atlas500.GroupC.TCS5010


