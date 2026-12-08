-- Prove2me | Definitions.hex_56.hex_7b.Def_TCS500_D_Graphs
-- name    : TCS500_D_Graphs
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:48:54.251681+00:00
-- url     : https://prove2.me/theorems/567b0da4-9d62-56f7-a5b5-b502855d7444
-- title:
--   TCS500 · Graph problems, probes, labels and network codes
-- statement:
--   Defines graph predicates, static and dynamic probing, graph labelings, network coding, and finite-field factorization models.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-0300, TCS-0771, TCS-0949, TCS-1029, TCS-4376, TCS-6540, TCS-6584, TCS-6614, TCS-6630, TCS-6637, TCS-7215, TCS-7223, TCS-7343, TCS-7396, TCS-7398.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Labeling.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/GraphTargets.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/FieldFactors.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/NetworkCode.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Probes.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/DynamicProbes.lean

import Definitions.hex_2f.hex_55.Def_TCS500_A_Network
import Definitions.hex_72.hex_be.Def_TCS500_D_Foundations
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Topology.Instances.ENNReal.Lemmas

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupD/Labeling.lean -/
section
namespace TCS500.Full.D
noncomputable section
open scoped Classical BigOperators
inductive ListOp where | insert (rank : Nat) | remove (id : Nat)
def ListOp.bits : ListOp → Bits | .insert j => false::code j | .remove i => true::code i
/-- An insertion's occurrence number is a stable, fresh item identifier. -/
def live (n : Nat) (l : List ListOp) : Option (List Nat) :=
  l.zipIdx.foldlM (fun xs (op,id) => match op with
    | .insert j => if j≤xs.length ∧ xs.length<n then some (xs.take j ++ [id] ++ xs.drop j) else none
    | .remove i => if i ∈ xs then some (xs.erase i) else none) []
def readLabelWord (bits : Bits) : Nat := bits.foldl (fun a b => 2*a+b.toNat) 0

/-- The output for each update is a chronological sequence of (item, new label) writes.
The identifier is the time of the insertion, never the item's current rank. -/
def writesFor (out : Bits) (idWidth labelWidth : Nat) : Option (List (Nat × Nat)) := do
  let width := idWidth + labelWidth
  guard (0 < width ∧ out.length % width = 0)
  return (List.range (out.length / width)).map fun j =>
    let rest := out.drop (j*width)
    (readLabelWord (rest.take idWidth), readLabelWord ((rest.drop idWidth).take labelWidth))

def labelUpdate (xs : List Nat) (old : List (Nat × Nat)) (writes : List (Nat × Nat)) (n : Nat) :
    Option (List (Nat × Nat) × Nat) := do
  let (table,cost) ← writes.foldlM (fun (state : List (Nat × Nat) × Nat) (i,v) => do
    guard (i ∈ xs)
    let previous := state.1.lookup i
    return ((i,v) :: state.1, state.2 + (if previous = some v then 0 else 1)))
    (old.filter (fun e => decide (e.1 ∈ xs)), 1)
  let finalLabels ← xs.mapM (fun i => table.lookup i)
  guard (finalLabels.Pairwise (· < ·) ∧ ∀ v ∈ finalLabels, 1 ≤ v ∧ v ≤ 2*n)
  return (xs.zip finalLabels, cost)

def labelRun (m : Machine) (n : Nat) (ops : List ListOp) (t : Nat) (r : Fin t → Bool) :
    Option Nat := do
  let (_,cost) ← (List.range ops.length).foldlM (fun (state : List (Nat × Nat) × Nat) j => do
    let os := ops.take (j+1)
    let xs ← live n os
    let (b,out) ← run m t r (initial m (code n ++ seqCode ListOp.bits os))
    guard b
    let writes ← writesFor out (j.log2+1) ((2*n).log2+1)
    let (table,delta) ← labelUpdate xs state.1 writes n
    return (table,state.2+delta)) ([],0)
  return cost
def onlineLabels := ∃ (m : Machine) (K : Nat), ∀ n ≥ 2, ∀ ops : List ListOp, (live n ops).isSome →
  (∀ ε : ℝ, 0<ε → ∃ t : Nat, (1-ε)*2^t ≤ (countTrue (fun r => (labelRun m n ops t r).isSome):ℝ)) ∧
  ∀ t : Nat, (∑ r : Fin t → Bool, (labelRun m n ops t r).getD 0 : Nat) ≤
    (2^t:ℝ)*K*(n+ops.length*lg (n+2))
end
end TCS500.Full.D
end


/- Source: Atlas500/GroupD/GraphTargets.lean -/
section
namespace TCS500.Full.D
open scoped BigOperators Classical
noncomputable section
abbrev UG := AtlasA.Graph
def cutVertices {n} (G : UG n) (S : Finset (Fin n)) := n-S.card≤1 ∨ ¬AtlasA.afterDeletionConnected G S

/-- Both orientations of each undirected edge and every vertex-list order are legal inputs. -/
def vertexConnectivity : Prop := ∃ (p : AtlasA.RAM.Program) (K : ℝ) (d : Nat) (h : Nat → ℝ),
  0 < K ∧ 4 ≤ d ∧ AtlasA.RAM.restricted false false false true true p ∧
  (∀ N ≥ 2, 1 ≤ h N) ∧
  Filter.Tendsto (fun N : Nat => Real.log (h N) / Real.log (N : ℝ)) Filter.atTop (nhds 0) ∧
  ∀ n ≥ 2, ∀ G : UG n, AtlasA.simple G →
  ∀ (vertices : List (Fin n)) (edges : List (Fin n × Fin n)),
    vertices.Perm (List.finRange n) →
    (edges.map (fun (u,v) => (min u v, max u v))).Perm (AtlasA.undirectedList G) →
    let N := n + edges.length
    let input := [n,edges.length] ++ vertices.map (fun v => v.val + 1) ++
      edges.flatMap (fun (a,b) => [a.val+1,b.val+1])
    AtlasA.RAM.detOut p ⌊K * N * h N⌋₊ (AtlasA.RAM.init (d*AtlasA.RAM.clog (n+2)) input []) fun y =>
      ∃ l : List (Fin n), l.Nodup ∧ y=l.length::l.map (fun v => v.val+1) ∧ cutVertices G l.toFinset ∧
        ∀ S, cutVertices G S → l.length ≤ S.card

def decomposition {n k} (G : UG n) (T : UG k) (B : Fin k → Finset (Fin n)) :=
  0<k ∧ AtlasA.simple T ∧ AtlasA.connected T ∧ AtlasA.edges T+1=k ∧
  (∀ v, ∃ i, v ∈ B i) ∧ (∀ u v, G u v=true → ∃ i, u ∈ B i ∧ v ∈ B i) ∧
  ∀ v i j, v ∈ B i → v ∈ B j → ∃ p, AtlasA.walk T i j p ∧ ∀ t ∈ p, v ∈ B t
def width {n k} (B : Fin k → Finset (Fin n)) : Int := (((List.ofFn fun i => (B i).card).foldl max 0 : Nat) : Int)-1
def planarTreewidth := ∃ (m : Machine) (C e : Nat), (∀ x, (detRun m x (C*(x.length+1)^e)).isSome) ∧
  ∀ n (G : UG n), AtlasA.simple G → AtlasA.plane G →
  let x := List.replicate n true ++ [false] ++ (List.finRange n).flatMap (fun i =>
    ((List.finRange n).filter (fun j => i<j)).map (G i))
  ∃ (k : Nat) (T : UG k) (B : Fin k → Finset (Fin n)), decomposition G T B ∧
    (∀ l (U : UG l) (A : Fin l → Finset (Fin n)), decomposition G U A → width B ≤ width A) ∧
    detRun m x (C*(x.length+1)^e) = some (true, decide (width B<0) :: bin (width B).natAbs)

def linearProduct := ∃ C N : Nat, ∀ n ≥ max 1 N, ∃ P : AtlasA.Circuit,
  P.valid (2*n) .dm ∧ P.gates.length ≤ C*n ∧ ∀ a b : Fin (2^n),
    P.eval .dm ((binWidth n a.val).reverse ++ (binWidth n b.val).reverse) = (binWidth (2*n) (a.val*b.val)).reverse

def shannon {n} (G : UG n) : ℝ := sSup {r | ∃ m : Nat, 0<m ∧ ∃ S : Finset (Fin m → Fin n),
  (∀ x ∈ S, ∀ y ∈ S, x≠y → ∃ j, x j≠y j ∧ G (x j) (y j)=false) ∧ r=(S.card:ℝ)^((1:ℝ)/m)}
def shannonComputable := ∃ m : Machine, ∀ n (G : UG n), AtlasA.simple G → ∀ k : Nat, 1≤k →
  ∃ (t : Nat) (q : ℚ), detRun m (AtlasA.graphCode G ++ code k) t=some (true,ratCode q) ∧ |(q:ℝ)-shannon G| ≤ (1/2:ℝ)^k

def differentEdges {n} (G H : UG n) := countTrue (fun e : Fin n × Fin n => e.1<e.2 ∧ G e.1 e.2 ≠ H e.1 e.2)
def inBall {n} (G : UG n) (r : Nat) (i j : Fin n) := ∃ p, AtlasA.walk G i j p ∧ p.length≤r
def nearRoot {n} (G H : UG n) (r : Nat) (i j : Fin n) := ∃ e : Equiv.Perm (Fin n),
  e i=j ∧ (∀ x, inBall G r i x ↔ inBall H r j (e x)) ∧
  ∀ x y, inBall G r i x → inBall G r i y → G x y=H (e x) (e y)
def planarLocal := ∀ ε : ℝ, 0<ε → ∃ r : Nat, 1≤r ∧ ∀ n : Nat, 1≤n → ∀ G H : UG n,
  AtlasA.simple G → AtlasA.simple H → AtlasA.plane G → AtlasA.plane H →
  (∃ e : Equiv.Perm (Fin n), ∀ i, nearRoot G H r i (e i)) →
  ∃ e : Equiv.Perm (Fin n), (differentEdges G (fun i j => H (e i) (e j)):ℝ) ≤ ε*n

def proper {n c} (G : UG n) (f : Fin n → Fin c) := ∀ i j, G i j=true → f i ≠ f j

def colourGraphCode {n} (G : UG n) := List.replicate n true ++ [false] ++ AtlasA.matrix G

def colourThree := ∃ c : Nat, 3 ≤ c ∧ randomPoly
  (fun x => ∃ (n : Nat) (G : UG n), 1 ≤ n ∧ x=colourGraphCode G ∧ AtlasA.simple G ∧
    ∃ f : Fin n → Fin 3, proper G f)
  (fun x y => ∃ (n : Nat) (G : UG n) (f : Fin n → Fin c), 1 ≤ n ∧ x=colourGraphCode G ∧
    proper G f ∧ y=((List.ofFn fun i => binWidth (c.log2+1) ((f i).val+1))).flatten) false

abbrev Forbidden := List ((k : Nat) × UG k)
def inSample {n} (F : Forbidden) (G : UG n) (S : Finset (Fin n)) :=
  ∃ H ∈ F, ∃ f, AtlasA.induced f H.2 G ∧ ∀ i, f i ∈ S
def hereditarySample (F : Forbidden) := ∃ C a : Nat, 1≤C ∧ 1≤a ∧ ∀ ε : ℚ, 0<ε → ε<1 →
  ∀ n : Nat, 1≤n → ∀ G : UG n, AtlasA.simple G →
  (∀ H : UG n, AtlasA.simple H → AtlasA.forbiddenFree H F → ε*n^2 < (differentEdges G H:ℚ)) →
  let s := min n ⌈(C:ℚ)/ε^a⌉₊
  2*(n.choose s) ≤ 3*countTrue (fun S : Finset (Fin n) => S.card=s ∧ inSample F G S)
def hereditaryClassifier := decidableTM fun x => ∃ F : Forbidden,
  x=seqCode (fun H => AtlasA.graphCode H.2) F ∧ (∀ H ∈ F, AtlasA.simple H.2) ∧ hereditarySample F

def copyOn {h n} (H : UG h) (G : UG n) (s : Finset (Fin n)) := ∃ f : Fin h → Fin n,
  Function.Injective f ∧ (∀ v, f v ∈ s) ∧ ∀ i j, H i j=true → G (f i) (f j)=true
def removalFar {h n} (H : UG h) (G : UG n) (ε : ℚ) := ∀ J : UG n,
  AtlasA.simple J → AtlasA.subgraph J G → ¬copyOn H J Finset.univ → ε*n^2 < 2*(differentEdges G J:ℚ)
def removalBounds (B : (h : Nat) → UG h → ℚ → Nat → ℝ) := ∀ h (H : UG h),
  AtlasA.simple H → AtlasA.connected H → 2≤AtlasA.edges H → ∃ c C : ℝ, 0<c ∧ c≤C ∧
  ∀ ε : ℚ, 0<ε → ε<1 → ∀ n ≥ h, (∃ G : UG n, AtlasA.simple G ∧ removalFar H G ε) →
  let counts := {v : Nat | ∃ G : UG n, AtlasA.simple G ∧ removalFar H G ε ∧
    v=countTrue (fun S : Finset (Fin n) => S.card=h ∧ copyOn H G S)}
  0<B h H ε n ∧ c*B h H ε n ≤ (sInf counts:Nat) ∧ (sInf counts:Nat) ≤ C*B h H ε n
end
end TCS500.Full.D
end


/- Source: Atlas500/GroupD/FieldFactors.lean -/
section
namespace TCS500.Full.D
open scoped BigOperators Classical
noncomputable section
def dense {R : Type} [Semiring R] (cs : List R) : Polynomial R :=
  (cs.zipIdx.map (fun p => Polynomial.monomial p.2 p.1)).sum
def fieldFactor := ∃ (M : Machine) (K d : Nat), 1 ≤ K ∧ 1 ≤ d ∧ ∀ (p e : Nat), Nat.Prime p → 0<e →
  ∀ hc : List (Fin p), hc.length=e+1 →
  let h := dense (hc.map (fun a => (a.val : ZMod p)))
  h.Monic → h.natDegree=e → Irreducible h →
  let val := fun (a : Fin e → Fin p) => AdjoinRoot.mk h (dense (List.ofFn (fun i => ((a i).val:ZMod p))))
  let enc := fun (a : Fin e → Fin p) => (List.ofFn (fun i => binWidth (AtlasA.RAM.clog p) (a i).val)).flatten
  ∀ (n : Nat) (cs : List (Fin e → Fin p)), 0<n → cs.length=n+1 →
  let f := dense (cs.map val)
  f.natDegree=n →
  let x := code p++code e++code n++hc.flatMap (fun a => binWidth (AtlasA.RAM.clog p) a.val)++cs.flatMap enc
  ∃ (u : Fin e → Fin p) (fs : List (List (Fin e → Fin p) × Nat)),
    val u ≠ 0 ∧ (fs.map (fun g => dense (g.1.map val))).Nodup ∧
    (∀ g ∈ fs, let G := dense (g.1.map val)
               0<g.2 ∧ g.1.length=G.natDegree+1 ∧ 0<G.natDegree ∧ G.Monic ∧ Irreducible G) ∧
    f=Polynomial.C (val u)*(fs.map (fun g => (dense (g.1.map val))^g.2)).prod ∧
    detRun M x (K*(n+AtlasA.RAM.clog (p^e)+1)^d)=some (true,enc u++seqCode (fun g => seqCode enc g.1 ++ code g.2) fs)
end
end TCS500.Full.D
end


/- Source: Atlas500/GroupD/NetworkCode.lean -/
section
namespace TCS500.Full.D
noncomputable section
open scoped BigOperators Classical
def transcriptEntropy {Ω α : Type} [Fintype Ω] [DecidableEq α] (f : Ω → α) : ℝ :=
  ∑ z ∈ Finset.univ.image f, let p := (countTrue (fun s => f s=z):ℝ)/Fintype.card Ω; -(p*lg p)
def supported {n k} (G : UG n) (cap : Fin n → Fin n → ℚ) (src dst : Fin k → Fin n) (r : Fin k → ℝ) :=
  ∃ (A : Fin k → Nat) (l : Nat) (fromV toV : Fin l → Fin n)
    (symbols : Fin l → Nat) (msg : (i : Fin l) → ((j : Fin k) → Fin (A j)) → Fin (symbols i)),
    (∀ j, 0<A j) ∧ (∀ i, G (fromV i) (toV i)=true ∧ 0<symbols i) ∧
    (∀ i x y, (∀ j, src j=fromV i → x j=y j) →
      (∀ h < i, toV h=fromV i → msg h x=msg h y) → msg i x=msg i y) ∧
    (∀ j x y, (∀ h, src h=dst j → x h=y h) → (∀ i, toV i=dst j → msg i x=msg i y) → x j=y j) ∧
    ∃ b : ℝ, 0<b ∧ (∀ i, b*r i≤lg (A i)) ∧ ∀ u v, G u v=true →
      let history := fun u' v' x => (List.finRange l).filterMap (fun i =>
        if fromV i=u' ∧ toV i=v' then some ((msg i x).val) else none)
      transcriptEntropy (history u v)+transcriptEntropy (history v u) ≤ b*cap u v
def routed {n k} (G : UG n) (cap : Fin n → Fin n → ℚ) (src dst : Fin k → Fin n) (r : Fin k → ℝ) :=
  ∃ flow : Fin k → Fin n → Fin n → ℝ, (∀ i u v, flow i u v = -(flow i v u)) ∧
    (∀ i u, ∑ v, flow i u v = if u=src i then r i else if u=dst i then -r i else 0) ∧
    ∀ u v, (∑ i, |flow i u v|) ≤ if G u v then (cap u v:ℝ) else 0
def liLi := ∀ n ≥ 2, ∀ k ≥ 1, ∀ (G : UG n) (cap : Fin n → Fin n → ℚ) (src dst : Fin k → Fin n),
  AtlasA.simple G → AtlasA.connected G → (∀ u v, G u v=true → 0<cap u v ∧ cap u v=cap v u) →
  (∀ i, src i≠dst i) → ∀ r : Fin k → ℝ, (∀ i, 0≤r i) →
  ((∀ ε : ℝ, 0<ε → ∃ s : Fin k → ℝ, (∀ i, 0≤s i ∧ |s i-r i|<ε) ∧ supported G cap src dst s) ↔ routed G cap src dst r)
end
end TCS500.Full.D
end


/- Source: Atlas500/GroupD/Probes.lean -/
section
namespace TCS500.Full.D
noncomputable section
open scoped BigOperators Classical
/-- The budget bounds the number of probes. An early answer ignores the remaining budget. -/
inductive Probe (I V O : Type) : Nat → Type where
  | done {b} (x : O) : Probe I V O b
  | ask {b} (i : I) (next : V → Probe I V O b) : Probe I V O (b+1)
def Probe.answer {I V O b} (data : I → V) : Probe I V O b → O
  | .done o => o | .ask i next => (next (data i)).answer data
def staticWidth (n : Nat) := ⌈4*lg n⌉₊
def queryLen (n k : Nat) := k*AtlasA.RAM.clog n
def staticHard := ∃ (k : Nat) (F : (n : Nat) → (Fin n → Fin (2^staticWidth n)) → Word (queryLen n k) → Bool)
  (m : Machine) (K d : Nat), 2≤k ∧
  (∀ n ≥ 2, ∀ db q, let x := List.replicate n true ++ [false] ++
                       (List.ofFn (fun i => binWidth (staticWidth n) ((db i : Fin (2^staticWidth n)).val))).flatten ++ List.ofFn q
                     ∃ y, detRun m x (K*(n+1)^d)=some (F n db q,y)) ∧
  ∀ B : ℝ, 0<B → ∃ N : Nat, ∀ n ≥ max 2 N,
    let w := staticWidth n
    let s := n*(AtlasA.RAM.clog n)^2
    ∀ (T : Nat) (E : (Fin n → Fin (2^w)) → Fin s → Fin (2^w)) (Q : Word (queryLen n k) → Probe (Fin s) (Fin (2^w)) Bool T),
    (∀ db q, (Q q).answer (E db)=F n db q) → B*lg n < T
def matrixProbes := ∀ S T : Nat → Nat,
  let w := fun n : Nat => AtlasA.RAM.clog (n^2+1)
  (∀ n ≥ 2, 1≤S n ∧ S n≤2^w n ∧ n^2≤S n*w n) →
  (∀ ε : ℝ, 0<ε → ∃ N : Nat, ∀ n ≥ max N 2, ((S n*w n-n^2:Nat):ℝ)≤ε*n^2) →
  (∀ n ≥ 2, ∃ (E : (Fin n → Word n) → Fin (S n) → Fin (2^w n))
    (Q : Word n → Probe (Fin (S n)) (Fin (2^w n)) (Word n) (T n)),
    ∀ M v i, (Q v).answer (E M) i = decide (∃ j, M i j=true ∧ v j=true)) →
  ∀ C : ℝ, 0<C → ∃ N : Nat, ∀ n ≥ max 2 N, C*n < T n

def colIndep {n} (M : Fin n → Word n) (S : Finset (Fin n)) := ∀ V : Finset (Fin n),
  V⊆S → V.Nonempty → ∃ i, (∑ j ∈ V, (M i j).toNat)%2=1
def binaryRank {n} (M : Fin n → Word n) : Nat := sSup {k | ∃ S : Finset (Fin n), S.card=k ∧ colIndep M S}
def degBounded {n} (M : Fin n → Word n) (d : Nat) := ∀ i,
  countTrue (fun j => M i j=true) ≤ d ∧ countTrue (fun j => M j i=true) ≤ d
def rankQueries := ∃ (d : Nat) (ε : ℚ) (c : ℝ) (N : Nat), 2≤d ∧ 0<ε ∧ ε<1/2 ∧ 0<c ∧
  ∀ n ≥ max N 1, ∀ (T k : Nat) (p : Fin k → ℝ)
    (D : Fin k → Probe (Bool × Fin n) (Finset (Fin n)) ℝ T), law p →
    (∀ M : Fin n → Word n, degBounded M d →
      let oracle := fun (x : Bool × Fin n) => Finset.univ.filter (fun j => if x.1 then M x.2 j=true else M j x.2=true)
      2/3 ≤ ∑ i, if |(D i).answer oracle - binaryRank M| ≤ ε*n then p i else 0) → c*n ≤ T
end
end TCS500.Full.D
end


/- Source: Atlas500/GroupD/DynamicProbes.lean -/
section
namespace TCS500.Full.D
open scoped Classical BigOperators ENNReal
noncomputable section
inductive Access (s w : Nat) where
  | done (bit : Bool)
  | read (i : Fin s) (next : Fin (2^w) → Access s w)
  | write (i : Fin s) (v : Fin (2^w)) (next : Access s w)
abbrev Cells (s w : Nat) := Fin s → Fin (2^w)
def Access.exec {s w} : Access s w → Cells s w → Cells s w × Bool × Nat
  | .done b,M => (M,b,0)
  | .read i next,M => let (N,b,k) := (next (M i)).exec M; (N,b,k+1)
  | .write i v next,M => let (N,b,k) := next.exec (Function.update M i v); (N,b,k+1)
structure Weights where
  mass : Nat → ℝ≥0∞
  total : ∑' i, mass i=1
structure ProbeDS (s w : Nat) where
  initLaw : Weights
  initialMemory : Nat → Cells s w
  law : Bits → Weights
  action : Bits → Nat → Access s w
def ProbeDS.play {s w} (D : ProbeDS s w) : (ops : List Bits) → (Nat → Nat) → Cells s w → List Bool × Nat
  | [],_,_ => ([],0)
  | o::os,r,M => let (N,b,t) := (D.action o (r 0)).exec M
                  let (bs,u) := D.play os (fun i => r (i+1)) N
                  (b::bs,t+u)
def probeAverage {s w} (D : ProbeDS s w) (ops : List Bits) (f : List Bool × Nat → ℝ≥0∞) :=
  ∑' k : Fin (ops.length+1) → Nat,
    D.initLaw.mass (k 0)*(∏ i : Fin ops.length, (D.law ops[i]).mass (k i.succ))*
    f (D.play ops (fun j => if h : j<ops.length then k (Fin.succ ⟨j,h⟩) else 0) (D.initialMemory (k 0)))

abbrev Next := Nat → Bits → Bits → Option (Bits × Option Bool)
def runProblem (f : Next) (n : Nat) : Bits → List Bits → Option (List (Option Bool))
  | _,[] => some []
  | x,o::ops => do
    let (z,b) ← f n x o
    return b :: (← runProblem f n z ops)
def tagged : Option (Bits × Option Bool) → Bits
  | none => [false] | some (z,b) => true :: (seqCode (fun v => [v]) z ++ match b with | none => [] | some bit => [bit])
def explicitDynamic (f : Next) (a : Nat) := ∃ (m : Machine) (K d : Nat), ∀ n ≥ 2,
  ∀ st arg : Bits, st.length≤n^a → arg.length≤a*AtlasA.RAM.clog (n+2) →
  detRun m (List.replicate n true++[false]++seqCode (fun b => [b]) st++arg) (K*(n+1)^d)=some (true,tagged (f n st arg)) ∧
  ∀ z b, f n st arg=some (z,b) → z.length≤n^a ∧ (b.isSome → z=st)
def permittedOps (a n : Nat) (ops : List Bits) := ∀ o ∈ ops, o.length≤a*AtlasA.RAM.clog (n+2)
def dynamicProbeLower := ∃ (a : Nat) (f : Next), 1≤a ∧ explicitDynamic f a ∧
  ∀ s c : Nat, 1≤s → 1≤c → (∀ n ≥ 2, n^s ≤ 2^⌈c*lg (n+2)⌉₊) →
  ∃ η : ℝ, 0<η ∧ ∀ D : (n : Nat) → ProbeDS (n^s) ⌈c*lg (n+2)⌉₊,
  (∀ n ≥ 2, ∀ ops ans, permittedOps a n ops → runProblem f n (List.replicate (n^a) false) ops=some ans →
    ∀ j : Fin ans.length, ∀ b, ans[j]=some b →
    (2/3:ℝ≥0∞) ≤ probeAverage (D n) ops (fun (bs,_) => if bs[j.val]?=some b then 1 else 0)) →
  ∃ (k : Nat) (C : ℝ), 0<C ∧ ∀ N : Nat, ∃ n ≥ max 2 N, ∃ ops ans, ops.length≤n^k ∧ permittedOps a n ops ∧
    runProblem f n (List.replicate (n^a) false) ops=some ans ∧ (∃ b, some b ∈ ans) ∧
    ENNReal.ofReal (C*ops.length*(n:ℝ)^η) ≤ probeAverage (D n) ops (fun out => out.2)
end
end TCS500.Full.D
end


/-- The TCS-7343 predicate from this collection of definitions. -/
noncomputable def TCS500_D_Graphs := @TCS500.Full.D.vertexConnectivity


