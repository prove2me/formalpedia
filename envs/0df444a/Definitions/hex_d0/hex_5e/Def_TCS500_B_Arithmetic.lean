-- Prove2me | Definitions.hex_d0.hex_5e.Def_TCS500_B_Arithmetic
-- name    : TCS500_B_Arithmetic
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:40.066467+00:00
-- url     : https://prove2.me/theorems/d05e838b-e52a-53be-96cf-3939657bea84
-- title:
--   TCS500 · Arithmetic, embeddings and continuous models
-- statement:
--   Defines quantitative predicates for arithmetic algorithms, embeddings, Gaussian models, minimax dynamics and continuous computation.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-0417, TCS-0673, TCS-0687, TCS-0970, TCS-5088, TCS-5119, TCS-7007.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Continuous.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/ExtendedArithmetic.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/ExtendedEmbedding.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/GaussianAdaptive.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/MinimaxDynamics.lean

import Definitions.hex_b0.hex_77.Def_TCS500_B_Numerical
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Connected.Basic

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupB/Continuous.lean -/
section
namespace Atlas500.B
open scoped BigOperators ENNReal ContDiff
open MeasureTheory
noncomputable section
open Classical
abbrev BallPts (d : ℕ) := {x : Vec d // lengthE x≤1}
def solvedConvex {d} (f : BallPts d → ℝ) (ε : ℝ) : {t : ℕ} → Tree (BallPts d) (ℝ × Vec d) (BallPts d) t → Prop
  | _, .ret x => ∀ y, f x≤f y+ε
  | _, .ask x next => ∀ g : Vec d, (∀ y, f x+dot g (y.val-x.val)≤f y) → solvedConvex f ε (next (f x,g))
def tcs0722 : Prop := ∃ (C a : ℝ), C>0 ∧ a>0 ∧ ∀ d≥1, ∀ ε : ℝ, 0<ε → ε≤1/2 →
  ∃ tree : Tree (BallPts d) (ℝ × Vec d) (BallPts d) ⌊C*(d+1:ℝ)^a*⌈Real.log (2/ε)⌉₊⌋₊,
  ∀ (f : Vec d → ℝ), ConvexOn ℝ {x | lengthE x≤1} f →
    (∀ x y : BallPts d, |f x.val-f y.val|≤distanceE x.val y.val) → solvedConvex (fun x => f x.val) ε tree

def projLine (p v x : Vec 3) := p+(dot (x-p) v/dot v v) • v
def nearestLine {n} (p v : Fin n → Vec 3) (x : Vec 3) := Finset.univ.filter (fun i =>
  ∀ j, distanceE x (projLine (p i) (v i) x)≤distanceE x (projLine (p j) (v j) x))
/-- Local ambient smooth coordinates flatten the stratum onto a coordinate plane. -/
def smoothStratum (s : Set (Vec 3)) (d : Nat) := ∀ x ∈ s,
  ∃ (u v : Set (Vec 3)) (f g : Vec 3 → Vec 3), IsOpen u ∧ IsOpen v ∧ x ∈ u ∧
    Set.MapsTo f u v ∧ Set.MapsTo g v u ∧ Set.LeftInvOn g f u ∧ Set.LeftInvOn f g v ∧
    ContDiffOn ℝ ∞ f u ∧ ContDiffOn ℝ ∞ g v ∧
    ∀ z ∈ u, z ∈ s ↔ ∀ j : Fin 3, d≤j.val → f z j=0
def tcs0417 : Prop := ∀ ε : ℝ, 0<ε → ∃ C : ℝ, C>0 ∧ ∀ n≥2, ∀ p v : Fin n → Vec 3,
  (∀ i, v i≠0) → (Function.Injective (fun i => Set.range (fun t : ℝ => p i+t • v i))) →
  (∀ x, (nearestLine p v x).card≤4) →
  (∀ I : Finset (Fin n), I.Nonempty → I.card≤4 → smoothStratum {x | nearestLine p v x=I} (4-I.card)) →
  ∀ counts : Finset (Fin n) → ℕ,
    (∀ I, ∃ reps : Fin (counts I) → Vec 3, (∀ i, nearestLine p v (reps i)=I) ∧
      ∀ i j, i≠j → reps j ∉ connectedComponentIn {x | nearestLine p v x=I} (reps i)) →
    ((∑ I, counts I):ℝ) ≤ C*(n:ℝ)^(2+ε)

def derivAt2 (f : Vec 2 → ℝ) (g : Vec 2) (x : Vec 2) := ∀ ε : ℝ, ε>0 → ∃ δ : ℝ, δ>0 ∧
  ∀ y, distanceE x y≤δ → |f y-f x-dot g (y-x)| ≤ ε*distanceE x y
def xy (x y : ℝ) (i : Fin 2) := if i.val=0 then x else y
def localMM (f : Vec 2 → ℝ) (z : Vec 2) := ∃ (δ₀ : ℝ) (h : ℝ → ℝ), 0<δ₀ ∧
  (∀ ε : ℝ, 0<ε → ∃ s : ℝ, 0<s ∧ ∀ δ, 0<δ → δ≤s → 0≤h δ ∧ h δ≤ε) ∧
  ∀ δ, 0<δ → δ≤δ₀ → 0≤h δ ∧ ∀ x y, |x-z 0|≤δ → |y-z 1|≤δ →
    f (xy (z 0) y) ≤ f z ∧ ∃ v, |v-z 1|≤h δ ∧ f z ≤ f (xy x v)
def limVec {d} (l : ℕ → Vec d) (z : Vec d) := ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n≥N, distanceE (l n) z≤ε
def tcs0673 : Prop := ∃ P : List ROp, ratProg P ∧ noSqrt P ∧
  ∀ (f : Vec 2 → ℝ) (g : Vec 2 → Vec 2) (H : Vec 2 → Entries 2 2 ℝ) (L : ℝ), 0<L →
    (∀ z, derivAt2 f (g z) z ∧ ∀ i, derivAt2 (fun y => g y i) (H z i) z) →
    (∀ i j, Continuous (fun z => H z i j)) → (∀ x y, distanceE (g x) (g y)≤L*distanceE x y) →
    ∃ l : Vec 2 → ℕ → Vec 2, (∀ z, l z 0=z ∧ ∀ n, ∃ t, let points := (List.range (n+1)).map (l z)
      realDet P ([L,(n:ℝ)]++points.flatMap (fun u => List.ofFn u++[f u]++List.ofFn (g u))) t=some (List.ofFn (l z (n+1)))) ∧
    (∀ᵐ z ∂(leb (Fin 2)), ∀ v, limVec (l z) v → localMM f v) ∧
    ∀ v, g v=0 → H v 1 1<0 → 0<H v 0 0-(H v 0 1)^2/H v 1 1 →
      ∃ r : ℝ, r>0 ∧ ∀ z, distanceE z v<r → limVec (l z) v

abbrev ArmAlg (n : ℕ) := ℝ → List (Fin n × ℝ) → Sum (Fin n) (Fin n)
def stopped {n} (A : ArmAlg n) (μ : Vec n) (seed : ℝ) (noise : ℕ → ℝ) :
    ℕ → ℕ → List (Fin n × ℝ) → Option (Fin n)
  | 0, _, h => (A seed h).elim (fun _ => none) some
  | t+1, i, h => (A seed h).elim (fun j => stopped A μ seed noise t (i+1) (h++[(j,μ j+noise i)])) some
def armProb {n} (A : ArmAlg n) (μ : Vec n) (t : ℕ) (event : Option (Fin n) → Prop) :=
  ∫ z, if 0≤z (none : Option (Fin t)) ∧ z none≤1 then
    (∏ j, Real.exp (-(z (some j))^2/2)/Real.sqrt (2*Real.pi))*
    indicator (event (stopped A μ (z none) (fun i => if h : i<t then z (some ⟨i,h⟩) else 0) t 0 [])) else 0 ∂(leb (Option (Fin t)))
def best {n} (μ : Vec n) (i : Fin n) := (∀ j, 0≤μ j ∧ μ j≤1) ∧ ∀ j, j≠i → μ j<μ i
def armAllowed {n} (A : ArmAlg n) (δ : ℝ) := (∀ t : ℕ, Measurable (fun z : ℝ × (Fin t → Fin n × ℝ) => A z.1 (List.ofFn z.2))) ∧
  ∀ μ i, best μ i → ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ t≥N, armProb A μ t (·=none)≤ε ∧ armProb A μ t (·=some i)≥1-δ-ε
def tcs0687 : Prop := ∃ c C : ℝ, 0<c ∧ c≤C ∧ ∀ n≥2, ∀ (μ : Vec n) (i : Fin n), best μ i →
  ∀ δ : ℝ, 0<δ → δ<1/10 →
  let h := fun j => if j=i then (0:ℝ) else (μ i-μ j)^(-2:ℤ); let H := ∑ j, h j
  let p := fun r : ℕ => (∑ j, if (2:ℝ)^(-(r:ℤ)-1)<μ i-μ j ∧ μ i-μ j≤(2:ℝ)^(-(r:ℤ)) then h j else 0)/H
  let cost := H*(Real.log (1/δ) - ∑' r : ℕ, p r*Real.log (p r))
  let L : ℝ≥0∞ := ⨅ A : {A : ArmAlg n // armAllowed A δ}, (∑ π : Equiv.Perm (Fin n),
    ∑' t : ℕ, ENNReal.ofReal (armProb A.val (μ ∘ π) t (·=none)))/n.factorial
  ENNReal.ofReal (c*cost)≤L ∧ L≤ENNReal.ofReal (C*cost)
end
end Atlas500.B
end


/- Source: Atlas500/GroupB/ExtendedArithmetic.lean -/
section
namespace Atlas500.B.Extended
open Atlas500.B MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section
open Classical

inductive Cell | real (v : ℝ) | idx (v : ℕ)
inductive Op where
 | base (i : ROp)
 | normal (dst : ℕ)
 | iRead (dst addr : ℕ)
 | iLoad (dst addr : ℕ)
 | iStore (addr src : ℕ)
 | iEmit (src : ℕ)
 | iDiv (dst left right : ℕ) | iMod (dst left right : ℕ)
 | iBit (op : ArithmeticMachine.BitOp) (dst left right : ℕ)
structure Regs extends RState where
  iw : ℕ → ℕ := fun _ => 0
  out : List Cell := []

def readReal : Cell → ℝ | .real v => v | .idx k => k
def runEngine (wordBits : ℕ → Option ℕ) (P : List Op) (input : List Cell) (cap : ℕ → ℕ → Bool) (bits : ℕ → Bool) (z : ℕ → ℝ) :
    ℕ → ℕ → Regs → Option (List Cell)
 | 0, _, _ => none
 | t+1, time, s =>
   let next := {s with pc:=s.pc+1}
   let go := runEngine wordBits P input cap bits z t (time+1)
   let wr := fun i v => go {next with regs:=Function.update s.regs i v}
   let wi := fun i v => if cap time v then go {next with ints:=Function.update s.ints i v} else none
   match P[s.pc]? with
   | none => none
   | some (.normal d) => wr d (z time)
   | some (.iRead d a) => match input[s.ints a]? with | some (.idx v) => wi d v | _ => none
   | some (.iLoad d a) => wi d (s.iw (s.ints a))
   | some (.iStore a d) => go {next with iw:=Function.update s.iw (s.ints a) (s.ints d)}
   | some (.iDiv d a b) => if s.ints b > 0 then wi d (s.ints a / s.ints b) else none
   | some (.iMod d a b) => if s.ints b > 0 then wi d (s.ints a % s.ints b) else none
   | some (.iBit op d a b) => match wordBits time with
     | none => none
     | some bits => wi d (ArithmeticMachine.bit op bits (s.ints a) (s.ints b)).toNat
   | some (.iEmit d) => go {next with out:=Cell.idx (s.ints d)::s.out}
   | some (.base op) => match op with
    | .halt => some s.out.reverse
    | .literal d x => wr d x | .intLit d v => wi d v
    | .bin d a b m => match m with
      | .plus => wr d (s.regs a+s.regs b) | .minus => wr d (s.regs a-s.regs b)
      | .times => wr d (s.regs a*s.regs b) | .divide => if s.regs b=0 then none else wr d (s.regs a/s.regs b)
    | .sqrt d a => if s.regs a<0 then none else wr d (Real.sqrt (s.regs a))
    | .iadd d a b => wi d (s.ints a+s.ints b) | .isub d a b => wi d (s.ints a-s.ints b)
    | .imul d a b => wi d (s.ints a*s.ints b) | .intoReal d a => wr d (s.ints a)
    | .load d a => wr d (s.mem (s.ints a)) | .store a d => go {next with mem:=Function.update s.mem (s.ints a) (s.regs d)}
    | .readInput d a => match input[s.ints a]? with | some v => wr d (readReal v) | none => none
    | .branch a b j k => go {s with pc:=if s.regs a < s.regs b then j else k}
    | .ibranch a b j k => go {s with pc:=if s.ints a < s.ints b then j else k}
    | .emit d => go {next with out:=Cell.real (s.regs d)::s.out}
    | .coin d => wi d (if bits time then 1 else 0) | .jump pc => go {s with pc:=pc}

abbrev eRun := runEngine (fun _ => none)

/-- A public input mentioning coordinates up to d needs words wide enough for d
and the input cells. Each further step can allocate one more word. Reserving one
dummy cell per step realizes the same bound in an allocated-storage convention. -/
def wordRun (scale d : ℕ) (P : List Op) (input : List Cell) :=
  let bits := fun elapsed : ℕ => scale * ((d+input.length+elapsed+2).log2+1)
  runEngine (fun t => some (bits t)) P input (fun t v => decide (v<2^(bits t)))

def rational (P : List Op) := ∀ i x, Op.base (.literal i x)∈P → ∃ q : ℚ, x=(q:ℝ)
def onlyBits (P : List Op) := ∀ d, Op.normal d∉P
def finiteTape {t α} (b : Fin t → α) (fallback : α) (j : ℕ) := if h : j<t then b ⟨j,h⟩ else fallback
def matrixAnswer {n k} (Z : Entries n k ℝ) := (rlist Z).map Cell.real

def spectralApproximation : Prop := ∃ (P : List Op) (C b : ℝ), rational P ∧ 0<C ∧ 0<b ∧
  ∀ n k : ℕ, 1≤k → k<n → ∀ ε : ℚ, 0<ε → ε≤1/2 → ∀ A : Entries n n ℝ, ∀ l : List (Fin n × Fin n),
  l.Nodup → (∀ i j, (i,j)∈l ↔ A i j≠0) →
  let w := [Cell.idx n,.idx k,.real ε,.idx l.length]++l.flatMap (fun (i,j)=>[.idx i.val,.idx j.val,.real (A i j)])
  let t := ⌊C*l.length+C*n*((k:ℝ)/ε)^b⌋₊
  let run := fun (r : Cube t) (z : Vec t) => eRun P w (fun _ _ => true) (finiteTape r false) (finiteTape z 0) t 0 {}
  (∀ r z, ∃ Z : Entries n k ℝ, run r z = some (matrixAnswer Z)) ∧
  dollars t (fun r => (Measure.pi (fun _ : Fin t => gaussianReal 0 1)).real {z | ∃ Z : Entries n k ℝ,
    run r z=some (matrixAnswer Z) ∧ (∀ i j, (∑ h, Z h i*Z h j)=if i=j then 1 else 0) ∧
    ∀ U : Entries n k ℝ, ∀ V : Entries k n ℝ,
      spectral (A-prodR Z (prodR (fun i j => Z j i) A)) ≤ (1+(ε:ℝ))*spectral (A-prodR U V)}) ≥ 2/3

def gaussianIntersections : Prop := ∃ (P : List ArithmeticMachine.Instruction) (B a width : ℕ), 0 < width ∧ 1 ≤ B ∧ 1 ≤ a ∧
  ∀ n k t : ℕ, 1≤n → 1≤k → 3≤t → ∀ s≤k, ∀ (W : Fin s → Vec n) (θ : Fin s → ℝ),
  let target := fun x : Vec n => decide (∀ i, θ i≤dot (W i) x)
  let T := polyBound B a (n+k+t)
  let run := fun (z : Entries T n ℝ) => fun r => sampleRun P (.sized width true false) false n [n,k,t] (fun i =>
    List.ofFn (z i)++[if target (z i) then (1:ℝ) else -1]) r
  (∀ z r, ∃ g o, testOK n g o ∧ run z r=some (testCode g o)) ∧
  batch T standard (fun z => frac (fun r => ∃ g o, testOK n g o ∧ run z r=some (testCode g o) ∧
    riskG target (evalTest g o)≤1/(t:ℝ))) ≥ 2/3
def halfspaceIntersections (gaussianAnswer cubeAnswer : Bool) : Prop :=
  (gaussianAnswer=true ↔ gaussianIntersections) ∧ (cubeAnswer=true ↔ Learn halfInter id true true false 3)
end
end Atlas500.B.Extended
end


/- Source: Atlas500/GroupB/ExtendedEmbedding.lean -/
section
namespace Atlas500.B.Extended
open Atlas500.B MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Classical
def intervalProb (P : List Op) (input : List Cell) (scale d : ℕ) (E : List Cell → Prop) (t : ℕ) :=
  frac (fun s : Cube t => ∃ v, wordRun scale d P input (finiteTape s false) (fun _=>0) t 0 {}=some v ∧ E v)
def sparseInput {d} (k : ℕ) (v : List Cell) (x : Vec d) (l : List (Fin d)) :=
  [Cell.idx d,.idx k,.idx l.length,.idx v.length]++l.flatMap (fun i => [.idx (i.val+1),.real (x i)])++v
def jlFull : Prop := ∃ (S P : List Op) (a b w q : ℕ) (C D : ℝ), rational S ∧ rational P ∧ onlyBits S ∧ onlyBits P ∧
  0<C ∧ 0<D ∧ 0<w ∧ ∀ d≥1, ∀ ε δ : ℝ, 0<ε → ε<1/2 → 0<δ → δ<1/2 → ∃ k : ℕ,
  1≤k ∧ k≤d ∧ k≤⌈C*ε^(-2:ℤ)*logtwo (1/δ)⌉₊ ∧
  let pub := [Cell.idx d,.real ε,.real δ]
  let size := d+⌈1/ε⌉₊+⌈logtwo (1/δ)⌉₊
  let complete := fun t => intervalProb S pub w d (fun _=>True) t
  let app := fun (v : List Cell) (x : Vec d) (l : List (Fin d)) =>
    let input := sparseInput k v x l
    let T := ⌊D*(l.length+k)*(logtwo (d+2))^q⌋₊
    wordRun w d P input (fun _=>false) (fun _=>0) T 0 {}
  let linear := fun v (A : Entries k d ℝ) => ∀ x l, l.Nodup → (∀ i, i∈l ↔ x i≠0) →
    app v x l=some ((List.ofFn (rmat A x)).map Cell.real)
  sSup (Set.range complete) = 1 ∧
  (∑' t : ℕ, ENNReal.ofReal (1-complete t)) ≤ (polyBound a b size : ℝ≥0∞) ∧
  (∀ t, ∀ r : Cube t, ∀ v, wordRun w d S pub (finiteTape r false) (fun _=>0) t 0 {}=some v → v.head?=some (Cell.idx k) ∧ ∃ A, linear v A) ∧
  ∀ x : Vec d, 1-δ ≤ sSup {p : ℝ | ∃ t : ℕ, p=intervalProb S pub w d (fun v => ∃ A, linear v A ∧
    (1-ε)*lengthE x ≤ lengthE (rmat A x) ∧ lengthE (rmat A x) ≤ (1+ε)*lengthE x) t}
end
end Atlas500.B.Extended
end


/- Source: Atlas500/GroupB/GaussianAdaptive.lean -/
section
namespace Atlas500.B.Extended
open Atlas500.B
noncomputable section
open Classical

def graphAnswer {p : ℕ} (G : Fin p → Fin p → Bool) : List ℝ :=
  (List.ofFn fun i => List.ofFn fun j => if G i j then (1:ℝ) else 0).flatten

def optimalGaussianGraph : Prop :=
  ∃ (P : List ArithmeticMachine.Instruction) (C B a width : ℕ), 0 < width ∧ 1≤C ∧ 1≤B ∧ 1≤a ∧
  ∀ p d r : Nat, 2≤p → 1≤d → d<p → 2≤r → ∀ κ : ℚ, 0<κ → κ<1 →
    let header := tuple [unary p,unary d,encRat κ,unary r]
    let params := header.map fun b => if b then (1:ℝ) else 0
    let T := polyBound B a (p+d+⌈κ⁻¹⌉₊+r+(encRat κ).length)
    let run := fun (z : Entries T p ℝ) (coins : Cube T) (cap : ℕ) =>
      sampleRun P (.sized width true false) false p params (fun i => List.ofFn (z i)) coins cap
    (∀ z coins, ∃ G : Fin p → Fin p → Bool, run z coins T = some (graphAnswer G) ∧
      (∀ i, G i i=false) ∧ (∀ i j, G i j=G j i) ∧
      (∀ m, minimSamples p d r κ m → run z coins (C*m) = some (graphAnswer G))) ∧
    ∀ (u : Vec p) (S : SqR p), admissibleCov d κ S → batch T (gaussian u S) (fun z => frac (fun coins =>
      run z coins T = some (graphAnswer (graphCov S)))) ≥ 1-(1/2:ℝ)^r

end
end Atlas500.B.Extended
end


/- Source: Atlas500/GroupB/MinimaxDynamics.lean -/
section
namespace Atlas500.B.MinimaxDynamics
open Atlas500.B.Extended MeasureTheory
noncomputable section
open Classical

def derivativeAt {d} (f : Vec d → ℝ) (g x : Vec d) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ δ : ℝ, 0<δ ∧ ∀ y, distanceE x y < δ →
    |f y-f x-dot g (y-x)| ≤ ε*distanceE x y

def combine {p q : Nat} (x : Vec p) (y : Vec q) : Vec (p+q) := Fin.addCases x y

def localPoint {p q : Nat} (f : Vec (p+q) → ℝ) (z : Vec (p+q)) : Prop :=
  let x := fun i => z (Fin.castAdd q i)
  let y := fun j => z (Fin.natAdd p j)
  ∃ (δ₀ : ℝ) (h : ℝ → ℝ), 0<δ₀ ∧
    (∀ ε : ℝ, 0<ε → ∃ η : ℝ, 0<η ∧ ∀ δ, 0<δ → δ≤min η δ₀ → 0≤h δ ∧ h δ<ε) ∧
    ∀ δ, 0<δ → δ≤δ₀ → 0≤h δ ∧ ∀ a b, distanceE a x≤δ → distanceE b y≤δ →
      f (combine x b) ≤ f z ∧ ∃ v, distanceE v y≤h δ ∧ f z ≤ f (combine a v)

def strictPoint {p q : Nat} (grad : Vec (p+q)) (H : SqR (p+q)) : Prop :=
  let A : SqR p := fun i j => H (Fin.castAdd q i) (Fin.castAdd q j)
  let B : SqR q := fun i j => H (Fin.natAdd p i) (Fin.natAdd p j)
  let C : Matrix (Fin p) (Fin q) ℝ := fun i j => H (Fin.castAdd q i) (Fin.natAdd p j)
  grad=0 ∧ (∀ v : Vec q, v≠0 → dot v (rmat B v)<0) ∧
    ∀ v : Vec p, v≠0 → 0<dot v (rmat (A-C*B⁻¹*C.transpose) v)

/-- Given the iteration index, replay the finite oracle transcript from the start.
This permits any finite number of adaptive off-iterate queries and finite local work.
There is no time bound in this card; the same program produces all iterates. -/
def generates {p q : Nat} (P : List Op) (L : ℝ) (f : Vec (p+q) → ℝ)
    (g : Vec (p+q) → Vec (p+q)) (u : Vec (p+q)) (k : Nat) (out : Vec (p+q)) : Prop :=
  let encode := fun (z : Vec (p+q)) => (List.ofFn z).map Cell.real
  let response := fun (queries : List (Vec (p+q))) (tag : Nat) (v : Vec (p+q)) =>
    let w := [.idx p,.idx q,.idx k,.real L,.idx queries.length] ++ encode u ++
      queries.flatMap (fun z => encode z ++ [.real (f z)] ++ encode (g z))
    ∃ fuel, eRun P w (fun _ _ => true) (fun _ => false) (fun _ => 0) fuel 0 {} =
      some (.idx tag :: encode v)
  ∃ path : List (Vec (p+q)), (∀ i : Fin path.length, response (path.take i.val) 0 path[i]) ∧
    response path 1 out

def selectsMinimax : Prop := ∃ P : List Op, rational P ∧ onlyBits P ∧
  (∀ d, Op.base (.coin d)∉P) ∧ (∀ i j, Op.base (.sqrt i j)∉P) ∧
  ∀ p q : Nat, 1≤p → 1≤q → ∀ (L : ℝ) (f : Vec (p+q) → ℝ) (g : Vec (p+q) → Vec (p+q))
    (H : Vec (p+q) → SqR (p+q)), 0<L →
    (∀ z, derivativeAt f (g z) z ∧ ∀ i, derivativeAt (fun x => g x i) (H z i) z) →
    (∀ i j, Continuous (fun z => H z i j)) → (∀ x y, distanceE (g x) (g y) ≤ L*distanceE x y) →
    ∃ seq : Vec (p+q) → Nat → Vec (p+q),
      (∀ u, seq u 0=u ∧ ∀ k, generates (p:=p) (q:=q) P L f g u (k+1) (seq u (k+1))) ∧
      (∀ᵐ u ∂(leb (Fin (p+q))), ∀ z, Filter.Tendsto (seq u) Filter.atTop (nhds z) → localPoint (p:=p) (q:=q) f z) ∧
      ∀ z, strictPoint (p:=p) (q:=q) (g z) (H z) → ∃ r : ℝ, 0<r ∧ ∀ u, distanceE u z<r →
        Filter.Tendsto (seq u) Filter.atTop (nhds z)
end
end Atlas500.B.MinimaxDynamics
end


/-- The TCS-7007 predicate from this collection of definitions. -/
noncomputable def TCS500_B_Arithmetic := @Atlas500.B.Extended.spectralApproximation


