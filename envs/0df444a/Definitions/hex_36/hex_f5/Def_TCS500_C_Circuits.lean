-- Prove2me | Definitions.hex_36.hex_f5.Def_TCS500_C_Circuits
-- name    : TCS500_C_Circuits
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:16.698246+00:00
-- url     : https://prove2.me/theorems/36f55766-4e37-5bf9-b4a6-5f4225ccc4b1
-- title:
--   TCS500 · Derandomization, Markov chains and online games
-- statement:
--   Defines generators and pseudorandomness, transitions of finite chains, and the play and cost of online algorithms and games.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-1015, TCS-5341, TCS-6575, TCS-6576, TCS-6600, TCS-6621, TCS-6622, TCS-6638, TCS-6640, TCS-6676, TCS-6710, TCS-6843, TCS-6851, TCS-6857, TCS-6879, TCS-7271, TCS-7316, TCS-7317, TCS-7319, TCS-7381, TCS-7388, TCS-7473, TCS-7480, TCS-7523.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Derandomization.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Chains.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Online.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Games.lean

import Definitions.hex_30.hex_ef.Def_TCS500_C_Machines
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupC/Derandomization.lean -/
section
namespace Atlas500.GroupC
open AtlasA
open GeneratorMachine
noncomputable section

def writes (M : TM) (x : Bits) (t : ℕ) (y : Bits) := outcome M x t (fun r => r.output = y)
def law {A : Type} [Fintype A] (μ : A → ℝ) := (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1
def TCS7271 : Prop := ∃ (C : ℕ) (E : (n : ℕ) → Cube n → Cube n → Bool) (M : Machine 1) (a b : ℕ),
  ∀ n, 1 ≤ n → (∀ x y, single M (fields [ones n, bits (List.ofFn x), bits (List.ofFn y)])
     (poly a b n) (bits [E n x y])) ∧
  ∀ X Y : Cube n → ℝ, law X → law Y → (∀ x, X x ≤ 1 / ((n:ℝ)*2^C)) →
    (∀ y, Y y ≤ 1 / ((n:ℝ)*2^C)) →
    |(∑ x, ∑ y, if E n x y then X x * Y y else 0)-1/2| ≤ 1/100

def TCS1015 : Prop := ∃ (C Δ a b : ℕ) (P E : Machine 1),
  ∀ n k : ℕ, 2 ≤ n → k ≤ n → ∃ (d m : ℕ) (ext : Cube n → Cube d → Cube m),
    d ≤ C*⌈log₂ n⌉₊ ∧ m ≤ k+d ∧ k+d ≤ m+Δ ∧
    single P (fields [ones n,bits (bin k)]) (poly a b n) (fields [bits (bin d),bits (bin m)]) ∧
    (∀ x y, single E (fields [ones n,bits (bin k),bits (List.ofFn x),bits (List.ofFn y)]) (poly a b n) (bits (List.ofFn (ext x y)))) ∧
    ∀ X : Cube n → ℝ, law X → (∀ x, X x ≤ 1/(2:ℝ)^k) →
    (∑ z : Cube m, |(∑ x, X x * avg (fun y => if ext x y = z then 1 else 0))-1/(2:ℝ)^m|)/2 ≤ 1/100

structure ROBP (n w : ℕ) where
  init : Fin w
  next : Fin n → Bool → Fin w → Fin w
  accepts : Fin w → Bool
def ROBP.eval {n w} (B : ROBP n w) (x : Cube n) :=
  B.accepts ((List.finRange n).foldl (fun state i => B.next i (x i) state) B.init)
def TCS6600 : Prop := ∃ (M : Machine 6) (C D : ℕ), 1 ≤ C ∧ 1 ≤ D ∧ M.letters = 2 ∧
  ∀ n w p : ℕ, 2 ≤ n → 2 ≤ w → 1 ≤ p →
    let q := ⌈log₂ n⌉₊ + ⌈log₂ w⌉₊ + p
    let clock := (n*w*2^p)^D
    let arg (mode : Bool) (u i : Bits) : Fin 6 → Text := ![bits [mode],bits (bin n),bits (bin w),bits (bin p),bits u,bits i]
    ∃ (s : ℕ) (G : Cube s → Cube n), s ≤ C*q ∧
    computes M true (arg false [] []) clock (bits (bin s)) (some (D*q)) ∧
    (∀ u i, computes M true (arg true (List.ofFn u) (bin (i.val+1))) clock (bits [G u i]) (some (D*q))) ∧
    ∀ B : ROBP n w, |avg (fun u => if B.eval (G u) then 1 else 0) -
      avg (fun x => if B.eval x then 1 else 0)| ≤ 1/(2:ℝ)^p

/-- De Morgan circuits internally put the n inputs before the two constants.
The submitted bit string uses the public numbering: constants, inputs, gates. -/
def circBits (n : ℕ) (C : Circuit) : Bits :=
  let index := fun i => if i < n then i+2 else if i < n+2 then i-n else i
  let tag : Kind → Bits := fun | .and => [false,false] | .or => [false,true] | .neg => [true,false] | _ => [true,true]
  satNat n ++ satNat C.gates.length ++ List.replicate n true ++
    C.gates.flatMap (fun g => tag g.kind ++ g.wires.flatMap (fun i => satNat (index i))) ++
    C.outs.flatMap (fun o => satNat (index o))
def TCS7523 : Prop := ∃ (M : TM) (a b : ℕ) (g : ℕ → ℝ), Deterministic M ∧
  (∀ n, 0 ≤ g n) ∧ (∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, g n ≤ ε*n) ∧
  ∀ n, 1 ≤ n → ∀ C : Circuit, C.valid n .dm → C.outs.length = 1 →
  let x := circBits n C
  outcome M x ⌊(a+1 : ℝ)*2^(g n)*(x.length+1)^(b+1)⌋₊
    (correct (∃ u : Cube n, C.eval .dm (List.ofFn u) = [true]))

def secureGenerator (hitting : Bool) := ∃ (s : ℕ → ℕ) (G : (n : ℕ) → Cube (s n) → Cube n)
    (A B : Machine 1) (a b : ℕ) (ε : ℕ → ℝ),
  (∀ n ≥ 2, 1 ≤ s n ∧ s n < n ∧ 0 < ε n ∧ ε n ≤ 1 ∧
    single A (ones n) (poly a b n) (bits (bin (s n))) ∧
    ∀ u, single B (fields [ones n,bits (List.ofFn u)]) (poly a b n) (bits (List.ofFn (G n u)))) ∧
  (∀ k : ℕ, ∃ N, ∀ n ≥ N, ε n ≤ 1/(n:ℝ)^k) ∧
  ∀ c : ℕ, 1 ≤ c → ∃ N, ∀ n ≥ max 2 N, ∀ C : Circuit, C.valid n .paidDM → C.outs.length=1 → C.gates.length ≤ n^c →
    let test (x : Cube n) := C.eval .paidDM (List.ofFn x) == [true]
    let u := avg (fun x => if test x then 1 else 0)
    if hitting then (ε n ≤ u → ∃ z, test (G n z) = true)
    else |avg (fun z => if test (G n z) then 1 else 0)-u| ≤ ε n
def TCS5341 : Prop := secureGenerator true → secureGenerator false

def printsEdges {n} (G : Graph n) (output : Bits) : Prop :=
  ∃ edges : List (Fin n × Fin n),
    let ordered := edges.map (fun e => (min e.1 e.2,max e.1 e.2))
    ordered.Nodup ∧ (∀ u v, (u,v) ∈ ordered ↔ u < v ∧ G.Adj u v) ∧
    output = codeNat n ++ edges.flatMap (fun e => codeNat (e.1.val+1) ++ codeNat (e.2.val+1))

def TCS6879 : Prop := by
  classical
  exact ∀ δ : ℚ, 0 < δ → ∃ d₀ : ℕ, 3 ≤ d₀ ∧ ∀ d ≥ d₀,
    ∃ (η : ℚ) (a b : ℕ) (M : TM) (n : ℕ → ℕ) (G : (j : ℕ) → Graph (n j)),
    0 < η ∧ η < 1/2 ∧ Deterministic M ∧ ∀ j ≥ 1, n j < n (j+1) ∧
    outcome M (List.replicate j true) (poly a b j) (fun r => printsEdges (G j) r.output) ∧
    (∀ i, ((G j).neighborFinset i).card = d) ∧
    ∀ S : Subsets (n j), 1 ≤ S.card → (S.card : ℚ) ≤ η*n j →
    ((d:ℚ)-2-δ)*S.card ≤ ((Finset.univ.filter (fun u => u ∉ S ∧ ∃ v ∈ S, (G j).Adj u v)).card : ℚ)

end
end Atlas500.GroupC
end


/- Source: Atlas500/GroupC/Chains.lean -/
section
namespace Atlas500.GroupC
open AtlasA
noncomputable section

def markovPower {A : Type} [Fintype A] [DecidableEq A] (P : A → A → ℝ) : ℕ → A → A → ℝ
  | 0,x,y => if x = y then 1 else 0
  | t+1,x,y => ∑ z, markovPower P t x z * P z y
def mixed {A : Type} [Fintype A] [DecidableEq A] (P : A → A → ℝ) (valid : A → Prop)
    (t : ℕ) (ε : ℝ) : Prop := by
  classical exact ∀ x, valid x → (∑ y ∈ Finset.univ.filter valid,
    |markovPower P t x y - 1/((Finset.univ.filter valid).card:ℝ)|)/2 ≤ ε
def properColors {n q} (G : Graph n) (x : Fin n → Fin q) := ∀ u v, G.Adj u v → x u ≠ x v
def colorStep {n q} (G : Graph n) (x y : Fin n → Fin q) : ℝ := by
  classical exact (∑ i : Fin n,
    let A := Finset.univ.filter (fun c : Fin q => ∀ j, G.Adj i j → c ≠ x j)
    (∑ c ∈ A, if Function.update x i c = y then (1:ℝ)/A.card else 0)) / n
def TCS6621 : Prop := by
  classical exact ∃ C a : ℕ, ∀ n, 1 ≤ n → ∀ (G : Graph n) (q : ℕ),
    (∀ i, (G.neighborFinset i).card + 2 ≤ q) →
    ∃ t ≤ (C+1)*n^(a+1), mixed (colorStep (q:=q) G) (properColors G) t (1/4)

abbrev BinMatrix (r s : ℕ) := Fin r → Fin s → Bool
def margins {r s} (a : Fin r → ℕ) (b : Fin s → ℕ) (X : BinMatrix r s) :=
  (∀ i, (∑ j, (X i j).toNat) = a i) ∧ (∀ j, (∑ i, (X i j).toNat) = b j)
def switch {r s} (x : BinMatrix r s) (i j : Fin r) (k l : Fin s) : BinMatrix r s :=
  if x i k = x j l ∧ x j k = x i l ∧ x i k ≠ x i l then
    fun a b => if (a=i ∨ a=j) ∧ (b=k ∨ b=l) then !(x a b) else x a b
  else x
def switchStep {r s} (x y : BinMatrix r s) : ℝ := by
  classical exact if r < 2 ∨ s < 2 then (if x=y then 1 else 0) else
    let R := (Finset.univ : Finset (Fin r × Fin r)).filter (fun (i,j) => i<j)
    let S := (Finset.univ : Finset (Fin s × Fin s)).filter (fun (k,l) => k<l)
    (if x=y then 1/2 else 0) + (∑ h ∈ R, ∑ g ∈ S,
      if switch x h.1 h.2 g.1 g.2 = y then 1 else 0)/(2*R.card*S.card)
def TCS6622 : Prop := ∃ K c : ℕ, ∀ r s, 1 ≤ r → 1 ≤ s → ∀ a : Fin r → ℕ, ∀ b : Fin s → ℕ,
  (∃ X, margins a b X) → ∃ t ≤ (K+1)*(r+s)^(c+1), mixed switchStep (margins a b) t (1/4)

def notCovered {n} (P : Fin n → Fin n → ℝ) : ℕ → Subsets n → Fin n → ℝ
  | 0,S,_ => if S = Finset.univ then 0 else 1
  | t+1,S,x => ∑ y, P x y * notCovered P t (insert y S) y
def coverMean {n} (P : Fin n → Fin n → ℝ) (x : Fin n) :=
  ∑' t : ℕ, notCovered P t {x} x
def TCS7480 : Prop := ∀ n : ℕ, 2 ≤ n → ∀ (P : Fin n → Fin n → ℝ) (π : Fin n → ℝ),
  (∀ x, law (P x)) → law π → (∀ y, (∑ x, π x * P x y) = π y) →
  (∀ x y, π x * P x y = π y * P y x) →
  (∀ x y, ∃ t, 0 < markovPower P t x y) →
  (n-1:ℕ) * (∑ j ∈ Finset.range (n-1), 1/((j+1:ℕ):ℝ)) ≤ ∑ x, π x * coverMean P x
def walkStep {n} (G : Graph n) (x y : Fin n) : ℝ := by
  classical exact if G.Adj x y then 1/((G.neighborFinset x).card:ℝ) else 0
def TCS6851 : Prop := ∃ M : TM, Deterministic M ∧ ∀ q : ℕ, 2 ≤ q → ∃ a b : ℕ,
  ∀ n (G : Graph n) (v : Fin n), G.Connected →
  let c := if n=1 then 0 else coverMean (walkStep G) v
  outcome M (graphBits G ++ codeNat v.val ++ codeNat q) (poly a b n)
    (fun r => ∃ z : ℚ, 0 ≤ z ∧ r.output = ratBits z ∧ |(z:ℝ)-c| ≤ c/q)

def transitiveGraph {n} (G : Graph n) := ∀ x y : Fin n, ∃ e : G ≃g G, e x = y
def lazyWalk {n} (G : Graph n) (x y : Fin n) : ℝ := (if x=y then 1/2 else 0) + walkStep G x y / 2
def expander {n} (G : Graph n) (δ : ℝ) := ∀ f : Fin n → ℝ,
  (∑ x, f x)=0 → (∑ x, ∑ y, f x * lazyWalk G x y * f y) ≤ (1-δ)*(∑ x, (f x)^2)
def mixTime {n} (G : Graph n) (ε : ℝ) := sInf {t : ℕ | mixed (lazyWalk G) (fun _ => True) t ε}
def TCS6843 : Prop := by
  classical exact ∀ (n : ℕ → ℕ) (G : (i : ℕ) → Graph (n i)) (D : ℕ) (δ : ℝ),
    0 < δ → (∀ m, ∃ N, ∀ i ≥ N, m ≤ n i) →
    (∀ i, (G i).Connected ∧ transitiveGraph (G i) ∧ expander (G i) δ ∧
      ∃ d : ℕ, 3 ≤ d ∧ d ≤ D ∧ ∀ x, ((G i).neighborFinset x).card = d) →
    ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∀ ζ : ℝ, 0 < ζ → ∃ N, ∀ i ≥ N,
      |(mixTime (G i) ε : ℝ) / mixTime (G i) (1-ε) - 1| < ζ

end
end Atlas500.GroupC
end


/- Source: Atlas500/GroupC/Online.lean -/
section
namespace Atlas500.GroupC
open AtlasA
noncomputable section

def serverCost {X : Type} [MetricSpace X] {k : ℕ}
    (pick : List X → Fin k) : List X → (Fin k → X) → List X → ℝ
  | _,_,[] => 0
  | h,c,q::s => by
    classical
    exact if ∃ i, c i=q then serverCost pick (q::h) c s
    else let i := pick (q::h); dist (c i) q + serverCost pick (q::h) (Function.update c i q) s
def TCS6575 : Prop := ∀ k : ℕ, 1 ≤ k → ∀ (X : Type) [MetricSpace X],
  Nonempty (Fin (k+1) ↪ X) → ∀ c : Fin k → X, ∃ (pick : List X → Fin k) (β : ℝ),
  0 ≤ β ∧ ∀ (s : List X) (offline : List X → Fin k),
    serverCost pick [] c s ≤ k*serverCost offline [] c s + β

def randomServer {n k : ℕ} (d : Fin n → Fin n → ℝ)
    (policy : List (Fin n × Option (Fin k)) → Fin n → Fin k → ℝ) :
    List (Fin n × Option (Fin k)) → (Fin k → Fin n) → List (Fin n) → ℝ
  | _,_,[] => 0
  | h,c,q::s => if ∃ i, c i=q then randomServer d policy ((q,none)::h) c s
    else ∑ i, policy h q i * (d (c i) q + randomServer d policy ((q,some i)::h) (Function.update c i q) s)
def TCS7317 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ k n : ℕ, 2 ≤ k → k+1 ≤ n →
  ∀ d : Fin n → Fin n → ℝ, metricCost d → (∀ i j, d i j=d j i) → (∀ i j, d i j=0 → i=j) →
  ∀ c : Fin k → Fin n, ∃ (A : List (Fin n × Option (Fin k)) → Fin n → Fin k → ℝ) (β : ℝ),
    (∀ h q, law (A h q)) ∧ 0 ≤ β ∧ ∀ (s : List (Fin n)) (B : List (Fin n × Option (Fin k)) → Fin n → Fin k),
    randomServer d A [] c s ≤ C*(log₂ (k+1))^2 *
      randomServer d (fun h q i => if B h q = i then 1 else 0) [] c s + β

def packable {n : ℕ} (x : Fin n → ℝ) (p : Fin n → ℕ) :=
  ∀ b, (∑ i ∈ Finset.univ.filter (fun i => p i=b), x i) ≤ 1
def bins {n : ℕ} (p : Fin n → ℕ) := (Finset.univ.image p).card
def binOpt {n : ℕ} (x : Fin n → ℝ) := sInf {k : ℕ | ∃ p, packable x p ∧ bins p=k}
def allowedSizes {n} (x : Fin n → ℝ) := ∀ i, 0 < x i ∧ x i ≤ 1
def TCS7473 (a : ℝ) : Prop :=
  |a-sInf {r : ℝ | 1 ≤ r ∧ ∃ (A : List ℝ → ℕ) (β : ℝ), 0 ≤ β ∧
    ∀ n (x : Fin n → ℝ), allowedSizes x →
    let p (i : Fin n) := A ((List.ofFn x).take (i.val+1))
    packable x p ∧ bins p ≤ r*binOpt x + β}| ≤ 1/100

def bestFit (loads : List ℝ) (v : ℝ) : List ℝ := by
  classical
  let eligible := (List.finRange loads.length).filter (fun i => loads[i.val] + v ≤ 1)
  match eligible with
  | [] => exact loads ++ [v]
  | i::rest =>
    let best := rest.foldl (fun j k => if loads[j.val] < loads[k.val] then k else j) i
    exact loads.set best.val (loads[best.val]+v)
def permAvg {n} (f : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  (∑ p, f p)/Fintype.card (Equiv.Perm (Fin n))
def TCS7381 (a : ℝ) : Prop :=
  |a - sInf {v : ℝ | ∃ M : ℕ, 1 ≤ M ∧ ∀ n (x : Fin n → ℝ), allowedSizes x →
      M ≤ binOpt x → permAvg (fun p => (((List.ofFn fun i => x (p i)).foldl bestFit []).length:ℝ)) /
        binOpt x ≤ v}| ≤ 1/100

def TCS6640 : Prop := ∃ (C a b : ℕ) (A : TM), ∀ n (x : Fin n → ℚ), allowedSizes (fun i => x i) →
  let input := listCode ratBits (List.ofFn x); let t := poly a b input.length
  let fit (r : Result) (p : Fin n → ℕ) := packable (fun i => x i) p ∧ r.output = listCode codeNat (List.ofFn p)
  everyRun A input t (fun r => ∃ p, fit r p) ∧
    2/3 ≤ chance A input t (fun r => ∃ p, fit r p ∧ bins p ≤ binOpt (fun i => x i) + C)

def assignBits {n m} (p : Fin n → Fin m) := listCode codeNat (List.ofFn fun i => (p i).val)
def possible {m n} (t : Fin m → Fin n → Option ℚ) (p : Fin n → Fin m) := ∀ j, (t (p j) j).isSome
def loadAt {m n} (t : Fin m → Fin n → Option ℚ) (p : Fin n → Fin m) (i : Fin m) :=
  ∑ j ∈ Finset.univ.filter (fun j => p j = i), (t i j).getD 0
def makespan {m n} (t : Fin m → Fin n → Option ℚ) (p : Fin n → Fin m) :=
  (List.ofFn (loadAt t p)).foldl max 0
def TCS6638 : Prop := ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ detPoly (fun x r =>
  ∀ m n (t : Fin m → Fin n → Option ℚ), 0 < m → (∀ i j z, t i j=some z → 0 ≤ z) →
    (∃ p, possible t p) → x=codeNat m++codeNat n++table (fun z => match z with
      | none => [true] | some p => false::ratBits p) t →
    ∃ p, possible t p ∧ r.output=assignBits p ∧ ∀ q, possible t q →
      (makespan t p : ℝ) ≤ (2-ε)*((makespan t q:ℚ):ℝ))

def sched {m n} (p : Fin n → ℕ) (D : Fin n → Fin n → Bool)
    (a : Fin n → Fin m) (s : Fin n → ℕ) :=
  (∀ i j, D i j = true → s i+p i ≤ s j) ∧
  ∀ i j, i ≠ j → a i=a j → s i+p i ≤ s j ∨ s j+p j ≤ s i
def finish {n} (p s : Fin n → ℕ) : ℕ := (List.ofFn fun i => s i+p i).foldl max 0
def TCS6676 : Prop := ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ detPoly (fun x r =>
  ∀ n m (p : Fin n → ℕ) (D : Fin n → Fin n → Bool), 0 < n → 0 < m →
  (∀ i, 0 < p i) → (∀ l, 1 ≤ l → ¬cyclic (fun i j => D i j=true) l) →
  x=codeNat n++codeNat m++(List.ofFn fun i => codeNat (p i)).flatten++table (fun b => [b]) D →
  ∃ (a : Fin n → Fin m) (s : Fin n → ℕ), sched p D a s ∧
    r.output=assignBits a++listCode codeNat (List.ofFn s) ∧
    ∀ (b : Fin n → Fin m) (t : Fin n → ℕ), sched p D b t → (finish p s:ℝ) ≤ (2-ε)*finish p t)

end
end Atlas500.GroupC
end


/- Source: Atlas500/GroupC/Games.lean -/
section
namespace Atlas500.GroupC
noncomputable section
inductive Blackboard (k n : ℕ) where
  | stop (answer : Bool)
  | send (i : Fin k) (f : ({j : Fin k // j ≠ i} → Cube n) → Bool)
      (no yes : Blackboard k n)
def Blackboard.run {k n} (x : Fin k → Cube n) : Blackboard k n → Bool
  | .stop b => b
  | .send _ f a b => if f (fun j => x j.val) then b.run x else a.run x
def Blackboard.depth {k n} : Blackboard k n → ℕ
  | .stop _ => 0
  | .send _ _ a b => 1+max a.depth b.depth
def nof (k n : ℕ) := sInf {d : ℕ | ∃ (m : ℕ) (P : Fin m → Blackboard k n) (μ : Fin m → ℝ),
  law μ ∧ (∀ i, (P i).depth ≤ d) ∧ ∀ x : Fin k → Cube n,
    (2/3:ℝ) ≤ ∑ i, if ((P i).run x = true ↔ ∀ j, ∃ l, x l j=false) then μ i else 0}
def TCS6710 (answer : ℕ → ℝ) : Prop := ∀ k, 2 ≤ k →
  |answer k - sInf {e : ℝ | 0 ≤ e ∧ ∃ (K : ℝ) (N : ℕ), 0 < K ∧
    ∀ n ≥ max N 1, nof k n ≤ K*(n:ℝ)^e}| ≤ 1/100

def matroid {n} (I : Subsets n → Prop) := I ∅ ∧ (∀ A B, A ⊆ B → I B → I A) ∧
  ∀ A B, I A → I B → A.card < B.card → ∃ i ∈ B, i ∉ A ∧ I (insert i A)
def secretary {n} (I : Subsets n → Prop)
    (p : List (Fin n × ℝ × Bool) → Fin n → ℝ → ℝ) (w : Fin n → ℝ) :
    List (Fin n × ℝ × Bool) → Subsets n → List (Fin n) → ℝ
  | _,_,[] => 0
  | h,S,e::xs => by
    classical
    let x := w e; let v := if I (insert e S) then p h e x else 0
    exact v*(x + secretary I p w ((e,x,true)::h) (insert e S) xs) +
      (1-v)*secretary I p w ((e,x,false)::h) S xs
def TCS7316 : Prop := ∃ C : ℝ, 1 ≤ C ∧ ∀ n (I : Subsets n → Prop), matroid I →
  ∃ p : List (Fin n × ℝ × Bool) → Fin n → ℝ → ℝ, (∀ h i x, 0 ≤ p h i x ∧ p h i x ≤ 1) ∧
    (∀ k (ids : Fin k → Fin n) (choices : Fin k → Bool) i,
      Measurable (fun z : (Fin k → ℝ) × ℝ =>
        p (List.ofFn (fun j => (ids j,z.1 j,choices j))) i z.2)) ∧
    ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → ∀ S, I S →
      (∑ i ∈ S, w i) ≤ C*permAvg (fun π => secretary I p w [] ∅ (List.ofFn π))

def body {d} (S : Set (Fin d → ℝ)) := S.Nonempty ∧ IsCompact S ∧
  ∀ x ∈ S, ∀ y ∈ S, ∀ a : ℝ, 0 ≤ a → a ≤ 1 → (fun i => a*x i + (1-a)*y i) ∈ S
def motion {d} (x y : Fin d → ℝ) := Real.sqrt (∑ i, (x i-y i)^2)
def route {d} (x : Fin d → ℝ) : List (Fin d → ℝ) → ℝ
  | [] => 0
  | y::ys => motion x y + route y ys
def TCS6576 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
  ∃ A : List (Set (Fin d → ℝ)) → (Fin d → ℝ), ∀ T (K : Fin T → Set (Fin d → ℝ)),
    (∀ i, body (K i)) → let x (i : Fin T) := A ((List.ofFn K).take (i.val+1))
    (∀ i, x i ∈ K i) ∧ ∀ y : Fin T → (Fin d → ℝ), (∀ i, y i ∈ K i) →
    route (fun _ => 0) (List.ofFn x) ≤ C*Real.sqrt d*route (fun _ => 0) (List.ofFn y)

def cal {m} (p : Fin m → ℝ) (A : List (Fin m × Bool) → Fin m → ℝ)
    (B : List (Fin m × Bool) → ℝ) : ℕ → List (Fin m × Bool) → ℝ
  | 0,h => ∑ i, |((h.filter (fun e => e.1=i)).map (fun e => (e.2.toNat:ℝ)-p i)).sum|
  | t+1,h => ∑ i, A h i *(B h * cal p A B t ((i,true)::h) + (1-B h)*cal p A B t ((i,false)::h))
def calCost (T : ℕ) := sInf {r : ℝ | ∃ (m : ℕ) (p : Fin m ↪ ℝ) (A : List (Fin m × Bool) → Fin m → ℝ),
  0 < m ∧ (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ (∀ h, law (A h)) ∧
  r=sSup {s : ℝ | ∃ B, (∀ h, 0 ≤ B h ∧ B h ≤ 1) ∧ s=cal p A B T []}}
def TCS7319 (a : ℝ) : Prop := a = sInf {r : ℝ | ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
  ∀ T ≥ max 2 N, Real.log (1+calCost T)/Real.log T ≤ r+ε}

def insertGap (h : ℕ) : ℕ → List ℕ → ℕ → List ℕ × ℕ
  | 0,L,_ => (L,0)
  | t+1,L,j =>
    if j < h then (L,0) else
      let a := L.getD (j-h) 0; let b := L.getD j 0
      if b < a then let z := insertGap h t ((L.set (j-h) b).set j a) (j-h); (z.1,1+z.2)
      else (L,1)
def shellPass (h : ℕ) (init : List ℕ × ℕ) := (List.range init.1.length).foldl
  (fun (z : List ℕ × ℕ) j => let p := insertGap h (j+1) z.1 j; (p.1,z.2+p.2)) init
def TCS7388 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∃ gaps : List ℕ, gaps.getLast?=some 1 ∧
  (∀ h ∈ gaps, 1 ≤ h ∧ h < n) ∧ permAvg (fun π : Equiv.Perm (Fin n) =>
    ((gaps.foldl (fun z h => shellPass h z) ((List.ofFn fun i => (π i).val),0)).2:ℝ)) ≤ C*n*Real.log n

abbrev Directions (n : ℕ) := Fin n → Fin 4
def disp (a : Fin 4) : ℤ × ℤ := match a.val with
  | 0 => (1,0) | 1 => (0,1) | 2 => (-1,0) | _ => (0,-1)
def walkPos {n} (x : Directions n) (k : ℕ) : ℤ × ℤ :=
  ((List.ofFn fun i => disp (x i)).take k).foldl (·+·) 0
def selfAvoid {n} (x : Directions n) := Function.Injective (fun k : Fin (n+1) => walkPos x k.val)
def sym (h : Fin 5) (p : ℤ × ℤ) : ℤ × ℤ := match h.val with
  | 0 => (p.2,-p.1) | 1 => (-p.1,-p.2) | 2 => (-p.2,p.1) | 3 => (p.1,-p.2) | _ => (-p.1,p.2)
def pivotStep {n} (x y : Directions n) : ℝ := by
  classical
  let prop (k : Fin (n+1)) (h : Fin 5) (z : Directions n) := selfAvoid z ∧
    ∀ i, disp (z i) = if i.val < k.val then disp (x i) else sym h (disp (x i))
  exact (∑ k : Fin (n+1), ∑ h : Fin 5,
    if (∃ z, prop k h z) then (if prop k h y then 1 else 0) else (if x=y then 1 else 0))/(5*(n+1):ℕ)
def TCS6857 : Prop := ∃ C a : ℕ, 1 ≤ a ∧ ∀ n : ℕ, 1 ≤ n → ∃ t ≤ (C+1)*n^a,
  mixed (pivotStep (n:=n)) selfAvoid t (1/4)
end
end Atlas500.GroupC
end


/-- The TCS-7523 predicate from this collection of definitions. -/
noncomputable def TCS500_C_Circuits := @Atlas500.GroupC.TCS7523


