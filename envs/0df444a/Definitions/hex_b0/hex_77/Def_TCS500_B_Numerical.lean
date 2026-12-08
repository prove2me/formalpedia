-- Prove2me | Definitions.hex_b0.hex_77.Def_TCS500_B_Numerical
-- name    : TCS500_B_Numerical
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:01.274586+00:00
-- url     : https://prove2.me/theorems/b077c92e-5cb9-594a-9d49-fd6896056db3
-- title:
--   TCS500 · Oracles, numerical computation and Gaussian experiments
-- statement:
--   Defines oracle access, numerical algorithms, Gaussian inputs and the quantitative conditions imposed on their outputs.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-0724, TCS-3391, TCS-4592, TCS-5011, TCS-5443, TCS-6523, TCS-6572, TCS-7283, TCS-7286, TCS-7389.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Oracles.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Numerical.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Gaussian.lean

import Definitions.hex_11.hex_60.Def_TCS500_B_Geometry
import Definitions.hex_45.hex_56.Def_TCS500_B_Learning
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupB/Oracles.lean -/
section
namespace Atlas500.B
open scoped BigOperators ENNReal
open MeasureTheory
noncomputable section
open Classical

def tcs6523 : Prop := ∃ C : ℝ, C>0 ∧ ∀ n : ℕ, n≥1 → ∀ μ : Measure (Vec n), μ Set.univ = 1 →
  (∀ i, Integrable (fun x : Vec n => x i) μ ∧ ∫ x, x i ∂μ = 0) →
  (∀ i j, Integrable (fun x : Vec n => x i*x j) μ ∧ ∫ x, x i*x j ∂μ = if i=j then 1 else 0) →
  (∀ A B : Set (Vec n), IsCompact A → IsCompact B → ∀ t : ℝ, 0<t → t<1 →
    (μ A)^(1-t)*(μ B)^t ≤ μ {z | ∃ x ∈ A, ∃ y ∈ B, z=(1-t) • x + t • y}) →
  ∀ (f : Vec n → ℝ) (g : Vec n → Vec n),
  (∀ x, ∃ r L : ℝ, 0<r ∧ 0≤L ∧ ∀ y z, distanceE x y<r → distanceE x z<r → |f y-f z| ≤ L*distanceE y z) →
  (∀ᵐ x ∂μ, ∀ ε : ℝ, 0<ε → ∃ δ : ℝ, 0<δ ∧ ∀ y, distanceE x y < δ →
    |f y-f x-dot (g x) (y-x)| ≤ ε*distanceE x y) →
  Integrable (fun x => (f x)^2) μ → Integrable (fun x => dot (g x) (g x)) μ →
    (∫ x, (f x-(∫ y, f y ∂μ))^2 ∂μ) ≤ C*∫ x, dot (g x) (g x) ∂μ

def memBound {d M : ℕ} (t : ℕ) (ε : ℝ) : Prop := ∀ slack : ℝ, 0 < slack →
  ∃ (query : Fin t → Cube M → Vec d) (update : Fin t → Cube M → ℝ → Vec d → Cube M) (out : Cube M → Vec d),
  ∀ f : Vec d → ℝ, ConvexOn ℝ Set.univ f → (∀ x y, |f x-f y| ≤ distanceE x y) →
  ∀ minim : Vec d, lengthE minim ≤ 1 → (∀ x, f minim ≤ f x) → ∀ (st : Fin (t+1) → Cube M),
  st 0 = (fun _=>false) → (∀ i : Fin t, let x := query i (st i.castSucc)
    ∃ g, (∀ y, f x + dot g (y-x) ≤ f y) ∧ st i.succ=update i (st i.castSucc) (f x) g) →
    f (out (st (Fin.last t))) ≤ f minim+ε+slack

def tcs0724 (guess : ℕ → ℕ → ℝ → ℝ≥0∞) : Prop := ∃ c C : ℝ, 0<c ∧ c≤C ∧ ∀ d M : ℕ, 1 ≤ d → ∀ ε : ℝ, 0<ε → ε≤1/4 →
  let T : ℝ≥0∞ := ⨅ t : {t : ℕ // @memBound d M t ε}, (t.val : ℝ≥0∞)
  ENNReal.ofReal c * guess d M ε ≤ T ∧ T ≤ ENNReal.ofReal C * guess d M ε ∧
  (guess d M ε = ⊤ ↔ ∀ t, ¬ @memBound d M t ε)

def psdReal {r} (Y : Entries r r ℝ) := (∀ i j, Y i j = Y j i) ∧ ∀ x : Vec r, 0 ≤ ∑ i, ∑ j, x i*Y i j*x j

def liftMatch (n r : ℕ) := ∃ (m : ℕ) (A : Fin m → Entries r r ℝ) (b : Vec m)
    (H : (Fin n × Fin n) → Entries r r ℝ) (h : (Fin n × Fin n) → ℝ),
  ∀ z : (Fin n × Fin n) → ℝ,
  z ∈ convexHull ℝ {p | ∃ E : GraphEdges n, matchEdges E ∧ ∀ e, p e = if e∈E then 1 else 0} ↔
    ∃ Y, psdReal Y ∧ (∀ i, (∑ u, ∑ v, A i u v*Y u v) = b i) ∧ ∀ e, z e=h e+∑ u, ∑ v, H e u v*Y u v

def tcs7283 : Prop := ∀ B b : ℕ, 1≤B → 1≤b → ∃ n : ℕ, 2≤n ∧ 2∣n ∧ ∀ r : ℕ, 1≤r → r≤B*n^b → ¬liftMatch n r

def matroidInd {n} (I : Finset (Fin n) → Prop) := I ∅ ∧ (∀ A B, A ⊆ B → I B → I A) ∧
  ∀ A B, I A → I B → A.card<B.card → ∃ e ∈ B\A, I (insert e A)
/-- Variational optimum when only oracle calls are charged. The two oracles return
exact values and independence bits, and finite random mixtures are allowed. -/
def tcs5407 (guess : ℝ) : Prop := |guess - sSup {a : ℝ | 0 ≤ a ∧ a ≤ 1 ∧ ∃ B k : ℕ, ∀ n : ℕ,
  ∃ R : ℕ, 0<R ∧ ∃ trees : Fin R → Tree (Bool × Finset (Fin n)) (ℝ × Bool) (Finset (Fin n)) (polyBound B k n),
    ∀ (f : Finset (Fin n) → ℝ) I, submodular f → (∀ A, 0 ≤ f A) → matroidInd I →
      let ans := fun r => answer (fun (b,S) => if b then (f S,false) else (0,decide (I S))) (trees r)
      (∀ r, I (ans r)) ∧ ∀ S, I S → a*f S ≤ (∑ r, f (ans r))/R}| ≤ 1/100

def letter {n} (w : Cube n) (i : Fin n) := w i
def binaryValue (w : Word) := w.foldl (fun a b => 2*a+(if b then 1 else 0)) 0

def eitherOK (S P T V : BC) := S.valid ∧ P.valid ∧ T.valid ∧ V.valid ∧ S.inputs≥1 ∧ T.inputs≥1 ∧
  S.inputs=P.inputs ∧ S.outputs.length=S.inputs ∧ P.outputs.length=S.inputs ∧
  T.outputs.length=T.inputs ∧ V.inputs=T.inputs ∧ 1≤V.outputs.length ∧
  let z := List.replicate S.inputs false
  P.run z=z ∧ S.run z≠z

def tcs7286 : Prop := ∃ F, FP F ∧ ∀ w, (F w=[] ↔ ¬∃ S P T V, eitherOK S P T V ∧ w=tuple [S.code,P.code,T.code,V.code]) ∧
  ∀ S P T V, eitherOK S P T V → w=tuple [S.code,P.code,T.code,V.code] →
  (∃ v : Word, v.length=S.inputs ∧ F w=false::v ∧ (P.run (S.run v)≠v ∨ (v≠List.replicate S.inputs false ∧ S.run (P.run v)≠v))) ∨
  (∃ v : Word, v.length=T.inputs ∧ F w=true::v ∧ binaryValue (V.run v) ≤ binaryValue (V.run (T.run v)))

end
end Atlas500.B
end


/- Source: Atlas500/GroupB/Numerical.lean -/
section
namespace Atlas500.B
open scoped BigOperators ENNReal
open MeasureTheory
noncomputable section
open Classical

/-- The finite product of the standard one-dimensional Lebesgue measures. -/
def leb (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => (volume : Measure ℝ)

abbrev ColBasis (m n : ℕ) := Fin m → Fin n
def bWord {m n : ℕ} (B : ColBasis m n) := vector (fun j : Fin n => encNat (j.val+1)) B
def coord {m n : ℕ} (A : Entries m n ℚ) (B : ColBasis m n) (u v : Fin m → ℚ) := ∀ i, (∑ j, A i (B j)*u j) = v i
def legalB {m n} (A : Entries m n ℚ) (B : ColBasis m n) := Function.Injective B ∧
  ∀ v, ∃! u, coord A B u v
def rc {m n} (A : Entries m n ℚ) (c : Fin n → ℚ) (B : ColBasis m n) (j : Fin n) (a : Fin m → ℚ) :=
  coord A B a (fun i => A i j) ∧ (∑ i, c (B i)*a i)<c j
def pivot {m n} (A : Entries m n ℚ) (b : Fin m → ℚ) (c : Fin n → ℚ) (B D : ColBasis m n) :=
  ∃ j : Fin n, j ∉ Set.range B ∧ ∃ i : Fin m, ∃ u a : Fin m → ℚ, coord A B u b ∧ rc A c B j a ∧
    0<a i ∧ (∀ l, 0<a l → u i/a i ≤ u l/a l) ∧ Set.range D=insert j (Set.range B \ {B i})

def tcs6572 : Prop := ∃ M : TM, ∃ C k : ℕ, 1 ≤ C ∧ 1 ≤ k ∧ ∀ m n, 1≤m → m≤n →
  ∀ (rawA : Entries m n Fraction) (rawB : Fin m → Fraction) (rawC : Fin n → Fraction) (B : ColBasis m n),
  let A := fun i j => (rawA i j).val
  let b := fun i => (rawB i).val
  let c := fun j => (rawC j).val
  legalB A B → (∃ u, coord A B u b ∧ ∀ i, 0≤u i) →
  (∃ V : ℚ, ∀ x : Fin n → ℚ, (∀ j, 0≤x j) → (∀ i, (∑ j, A i j*x j)=b i) → (∑ j, c j*x j)≤V) →
  let w := matWord Fraction.encode rawA ++ vector Fraction.encode rawB ++ vector Fraction.encode rawC ++ bWord B
  ∃ t : ℕ, ∃ S : Fin (t+1) → ColBasis m n, S 0=B ∧
    det M w (polyBound C k w.length) = some (encNat (t+1)++vector bWord S) ∧
    (∀ i, legalB A (S i) ∧ ∃ u, coord A (S i) u b ∧ ∀ h, 0≤u h) ∧
    (∀ i : Fin t, pivot A b c (S i.castSucc) (S i.succ)) ∧
    ∀ j, j ∉ Set.range (S (Fin.last t)) → ∀ a, ¬rc A c (S (Fin.last t)) j a

def volumeHistory {n} (ask : Word → Vec n) (K : Set (Vec n)) : Nat → Word
  | 0 => [] | t+1 => let h := volumeHistory ask K t; h++[decide (ask h ∈ K)]
def tcs7389 : Prop := ∀ a : ℝ, 1≤a → ∃ C b : ℝ, 0<C ∧ 0≤b ∧ ∀ n : ℕ, 2≤n →
  ∃ (Ω : Type) (ms : MeasurableSpace Ω) (μ : @Measure Ω ms), μ Set.univ=1 ∧
  ∃ (ask : Ω → Word → Vec n) (stop : Ω → Word → Bool) (value : Ω → Word → ℝ),
    (∀ h, Measurable (fun r => ask r h)) ∧ (∀ h, Measurable (fun r => stop r h)) ∧ (∀ h, Measurable (fun r => value r h)) ∧
    ∀ K : Set (Vec n), IsCompact K → Convex ℝ K → (∀ x, lengthE x ≤ 1 → x∈K) →
    (∀ x∈K, lengthE x ≤ (n:ℝ)^a) →
      let result := fun r i => let h := volumeHistory (ask r) K i; if stop r h then some (value r h) else none
      let waiting := fun t => {r | ∀ j ≤ t, result r j=none}
      let vol := (leb (Fin n) K).toReal
      (∑' t, μ (waiting t)) ≤ ENNReal.ofReal (C*n^2*(Real.log (2+n))^b) ∧
      μ.real {r | ∃ (t : Nat) (v : ℝ), (∀ j<t, result r j=none) ∧ result r t=some v ∧ |v-vol|≤vol/10} ≥ 2/3

def rmat {m n} (A : Entries m n ℝ) (x : Vec n) (i : Fin m) := ∑ j, A i j*x j
def spectral {m n} (A : Entries m n ℝ) := sSup {r : ℝ | ∃ x : Vec n, lengthE x=1 ∧ r=lengthE (rmat A x)}
def prodR {a b c} (A : Entries a b ℝ) (B : Entries b c ℝ) (i : Fin a) (j : Fin c) := ∑ k, A i k*B k j
def runR (P : List ROp) (w : List ℝ) (t : ℕ) (r : Cube t) := rrun P w t
  (fun j => if h : j<t then r ⟨j,h⟩ else false) {limit:=(w.length+t+2)^3}

def tcs7007 : Prop := ∃ (P : List ROp) (C b : ℝ), ratProg P ∧ 0<C ∧ 0<b ∧
  ∀ n k : ℕ, 1≤k → k<n → ∀ ε : ℚ, 0<ε → ε≤1/2 → ∀ A : Entries n n ℝ, ∀ l : List (Fin n × Fin n),
  l.Nodup → (∀ i j, (i,j)∈l ↔ A i j ≠ 0) →
  let w := [(n:ℝ),k,ε,l.length]++l.flatMap (fun (i,j)=>[(i.val:ℝ),j.val,A i j])
  let t := ⌊C*l.length+C*n*((k:ℝ)/ε)^b⌋₊
  (∀ r, (runR P w t r).isSome) ∧ frac (fun r => ∃ Z : Entries n k ℝ, runR P w t r=some (rlist Z) ∧
    (∀ i j, (∑ h, Z h i*Z h j)=if i=j then 1 else 0) ∧ ∀ U : Entries n k ℝ, ∀ V : Entries k n ℝ,
      spectral (A-prodR Z (prodR (fun i j => Z j i) A)) ≤ (1+(ε:ℝ))*spectral (A-prodR U V)) ≥ 2/3

def tcs0970 : Prop := ∃ (P S : List ROp) (C D : ℝ) (a b q : ℕ), ratProg P ∧ ratProg S ∧ 0<C ∧ 0<D ∧
  ∀ d : ℕ, 1≤d → ∀ ε δ : ℝ, 0<ε → ε<1/2 → 0<δ → δ<1/2 →
    ∃ k : ℕ, 1≤k ∧ k≤d ∧ k≤⌈C*ε^(-2:ℤ)*logtwo (1/δ)⌉₊ ∧
    let T := polyBound a b (d+⌈1/ε⌉₊+⌈logtwo (1/δ)⌉₊)
    ∃ (A : Cube T → Entries k d ℝ) (rep : Cube T → List ℝ), (∀ r, runR S [d,ε,δ] T r=some (rep r)) ∧
    (∀ x : Vec d, frac (fun r => (1-ε)*lengthE x ≤ lengthE (rmat (A r) x) ∧ lengthE (rmat (A r) x) ≤ (1+ε)*lengthE x) ≥ 1-δ) ∧
    ∀ r (x : Vec d) (l : List (Fin d)), l.Nodup → (∀ i, i∈l ↔ x i≠0) →
      let w := [(d:ℝ),k,l.length,(rep r).length]++l.flatMap (fun i => [(i.val:ℝ),x i])++rep r
      realDet P w ⌊D*(l.length+k)*(logtwo (d+2))^q⌋₊ = some (List.ofFn (rmat (A r) x))

def knotSet {n} (v : Fin (n+1) → Vec 3) := {x | ∃ i : Fin (n+1), ∃ t : ℝ, 0≤t ∧ t<1 ∧ x=(1-t) • v i+t • v ⟨(i.val+1)%(n+1),Nat.mod_lt _ (by omega)⟩}
def knotSimple {n} (v : Fin (n+1) → Vec 3) :=
  Function.Injective (fun (p : Fin (n+1) × {t : ℝ // 0≤t ∧ t<1}) =>
    (1-p.2.val) • v p.1+p.2.val • v ⟨(p.1.val+1)%(n+1),Nat.mod_lt _ (by omega)⟩)
def ambientEq (K L : Set (Vec 3)) := ∃ F G : Set.Icc (0:ℝ) 1 → Vec 3 → Vec 3,
  Continuous (Function.uncurry F) ∧ Continuous (Function.uncurry G) ∧
  (∀ t x, F t (G t x)=x ∧ G t (F t x)=x) ∧ (∀ x, F ⟨0,by norm_num⟩ x=x) ∧ F ⟨1,by norm_num⟩ '' K = L

def tcs6528 : Prop := ∃ M : TM, ∃ C k : ℕ, ∀ n ≥ 2, ∀ p : Fin (n+1) → Fin 3 → ℚ,
  let v := fun i j => (p i j : ℝ)
  knotSimple v → let w := matWord encRat p
    ∃ b : Bool, det M w (polyBound C k w.length)=some [b] ∧ (b=true ↔
      ambientEq (knotSet v) {x | x 2=0 ∧ x 0^2+x 1^2=1})

end
end Atlas500.B
end


/- Source: Atlas500/GroupB/Gaussian.lean -/
section
namespace Atlas500.B
open scoped BigOperators
open MeasureTheory
noncomputable section
open Classical
abbrev SqR (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def gaussian {n} (u : Vec n) (S : SqR n) (x : Vec n) : ℝ :=
  Real.exp (-dot (x-u) (rmat S⁻¹ (x-u))/2)/(Real.sqrt (2*Real.pi)^n*Real.sqrt S.det)
def standard {n} (x : Vec n) := Real.exp (-dot x x/2)/(Real.sqrt (2*Real.pi)^n)
def covOK {n} (S : SqR n) := (∀ i j, S i j=S j i) ∧ ∀ v : Vec n, v≠0 → 0<dot v (rmat S v)
def batch {n : ℕ} (m : ℕ) (density : Vec n → ℝ) (f : Entries m n ℝ → ℝ) :=
  ∫ z, ((∏ i, density (fun j => z (i,j)))*f (fun i j => z (i,j))) ∂(leb (Fin m × Fin n))

def sphereMix {k n : ℕ} (w : Fin k → ℝ) (u : Fin k → Vec n) (s : Fin k → ℝ) (x : Vec n) :=
  ∑ i, w i*standard (fun j => (x j-u i j)/s i)/(s i)^n
def mixWord {k n : ℕ} (w : Fin k → ℝ) (u : Fin k → Vec n) (s : Fin k → ℝ) :=
  List.ofFn w++rlist u++List.ofFn s
/-- A request loads one independent row and charges one operation per entry. The next
request uses the next row of the product distribution, even on adaptive stopping paths. -/
def sampleRun {t : ℕ} (P : List ArithmeticMachine.Instruction) (model : ArithmeticMachine.Addresses)
    (sqrt : Bool) (n : ℕ) (args : List ℝ) (z : Fin t → List ℝ) (r : Cube t) (cap : ℕ := t) :=
  ArithmeticMachine.compute ⟨.rational, model, sqrt, true⟩ P n args t
    (fun j => if h : j < t then r ⟨j,h⟩ else false)
    (some (fun j => if h : j < t ∧ j < cap then some (z ⟨j,h.1⟩) else none))

def tcs3391 : Prop := ∃ (P : List ArithmeticMachine.Instruction) (c : ℝ) (B a width : ℕ), 0 < width ∧ 1 ≤ B ∧ 1 ≤ a ∧ c≥1 ∧
  ∀ k n s R t : ℕ, k≥3 → n≥1 → s≥k → R≥1 → t≥3 →
  ∀ (w : Fin k → ℝ) (u : Fin k → Vec n) (σ : Fin k → ℝ), distribution w →
  (∀ i, 1/(s:ℝ)≤w i ∧ 0<σ i) → (∀ i j, σ i≤R*σ j) →
  (∀ i j, i≠j → c*max (σ i) (σ j)*Real.sqrt (Real.log (s*R)) ≤ distanceE (u i) (u j)) →
  let T := polyBound B a (n+k+s+R+t)
  let run := fun (z : Entries T n ℝ) => fun r => sampleRun P (.sized width true false) true n [n,k,s,R,t] (fun i => List.ofFn (z i)) r
  (∀ z r, (run z r).isSome) ∧ batch T (sphereMix w u σ) (fun z => frac (fun r =>
    ∃ (v : Fin k → ℝ) (p : Fin k → Vec n) (h : Fin k → ℝ), run z r=some (mixWord v p h) ∧
    ∃ π : Equiv.Perm (Fin k), ∀ i, |v (π i)-w i| ≤ w i/t ∧ distanceE (p (π i)) (u i) ≤ σ i/t ∧
      |h (π i)-σ i| ≤ σ i/(t*Real.sqrt n))) ≥ 2/3

def mixOK {k n} (w : Vec k) (S : Fin k → SqR n) := distribution w ∧ ∀ i, covOK (S i)
def mixDensity {k n} (w : Vec k) (u : Fin k → Vec n) (S : Fin k → SqR n) (x : Vec n) := ∑ i, w i*gaussian (u i) (S i) x
def fullMixWord {k n} (w : Vec k) (u : Fin k → Vec n) (S : Fin k → SqR n) := List.ofFn w++rlist u++(List.ofFn (fun i => rlist (S i))).flatten
def tcs5443 : Prop := ∃ P : List ArithmeticMachine.Instruction, ∀ t : ℕ, t≥3 → ∃ B a : ℕ, ∀ k n : ℕ, k≥1 → n≥1 →
  let T := polyBound B a (k+n)
  let run := fun (z : Entries T n ℝ) => fun r => sampleRun P .tape true n (((encNat n ++ encNat k ++ encNat t).map fun b => if b then 1 else 0)) (fun i => List.ofFn (z i)) r
  (∀ z r, ∃ v p h, mixOK v h ∧ run z r=some (@fullMixWord k n v p h)) ∧
  ∀ (w : Vec k) u S, mixOK w S → batch T (mixDensity w u S) (fun z => frac (fun r => ∃ v p h, mixOK v h ∧
    run z r=some (@fullMixWord k n v p h) ∧ (∫ x, |mixDensity w u S x - mixDensity v p h x| ∂(leb (Fin n)))/2 ≤ 1/(t:ℝ))) ≥ 2/3

def riskG {n} (f h : Vec n → Bool) := ∫ x, standard x*indicator (f x≠h x) ∂(leb (Fin n))
def tcs4592 : Prop := ∃ (P : List ArithmeticMachine.Instruction) (K C : ℝ) (width : ℕ), 0 < width ∧ K>0 ∧ C>0 ∧
  ∀ (n : ℕ) (t : ℚ), 2≤n → 3≤t → ∀ f : Vec n → Bool, Measurable f →
    let T := ⌊K*(n:ℝ)^(C*logtwo t)⌋₊
    let run := fun (z : Entries T n ℝ) => fun r => sampleRun P (.sized width true false) false n [n,t]
      (fun i => List.ofFn (z i) ++ [if f (z i) then (1:ℝ) else -1]) r
    (∀ z r, ∃ g o, Extended.testOK n g o ∧ run z r=some (Extended.testCode g o)) ∧
    batch T standard (fun z => frac (fun r => ∃ g o, Extended.testOK n g o ∧
      run z r=some (Extended.testCode g o) ∧ ∀ w b,
      riskG f (Extended.evalTest g o) ≤ riskG f (fun x => decide (0≤dot w x+b))+1/(t:ℝ))) ≥ 2/3

def perceptron (κ : ℚ) := sSup (insert (0:ℝ) {a | ∃ α : ℚ, 0<α ∧ a=(α:ℝ) ∧
  ∃ (P : List ArithmeticMachine.Instruction) (B k : ℕ), 1 ≤ B ∧ 1 ≤ k ∧
    let outcome := fun (n : ℕ) (z : Entries ⌊a*n⌋₊ n ℝ) (r : Cube (polyBound B k n)) =>
      ArithmeticMachine.compute ⟨.rational, .addOnly, false, true⟩ P n
        ([(n:ℝ),⌊a*n⌋₊]++rlist z) (polyBound B k n)
        (fun j => if h : j < polyBound B k n then r ⟨j,h⟩ else false)
    let signs := fun {n : ℕ} (s : Cube n) (i : Fin n) => if s i then (1:ℝ) else -1
    (∀ n ≥ 1, ∀ z r, outcome n z r = some [] ∨ ∃ s : Cube n, outcome n z r = some (List.ofFn (signs s))) ∧
    ∀ ε : ℝ, ε>0 → ∃ N : ℕ, ∀ n ≥ N,
      batch ⌊a*n⌋₊ standard (fun z => frac (fun r => ∃ s : Cube n,
        outcome n z r = some (List.ofFn (signs s)) ∧ ∀ i, |dot (z i) (signs s)| ≤ κ*Real.sqrt n)) ≥ 1-ε})
def tcs5011 : Prop := ∃ (C : ℝ) (a : ℕ) (k₀ : ℝ), 1≤C ∧ 0<k₀ ∧ k₀≤1/2 ∧
  ∀ κ : ℚ, 0<κ → (κ:ℝ)≤k₀ →
    (κ:ℝ)^2/(C*(Real.log (1/(κ:ℝ)))^a) ≤ perceptron κ ∧ perceptron κ ≤ C*(κ:ℝ)^2*(Real.log (1/(κ:ℝ)))^a

def graphCov {p} (S : SqR p) (i j : Fin p) := decide (i≠j ∧ S⁻¹ i j≠0)
def admissibleCov {p} (d : ℕ) (κ : ℚ) (S : SqR p) := covOK S ∧ ∀ i,
  (Finset.univ.filter (fun j => graphCov S i j)).card ≤ d ∧
  ∀ j, graphCov S i j=true → κ*Real.sqrt (S⁻¹ i i*S⁻¹ j j) ≤ |S⁻¹ i j|
def minimSamples (p d r : ℕ) (κ : ℚ) (m : ℕ) := ∃ K : Entries m p ℝ → (Fin p → Fin p → Bool) → ℝ,
  (∀ z, distribution (K z)) ∧ (∀ g, Measurable (fun z => K z g)) ∧ ∀ u S, admissibleCov d κ S →
    batch m (gaussian u S) (fun z => K z (graphCov S)) ≥ 1-(1/2:ℝ)^r
def tcs5119 : Prop := ∃ (P : List ROp) (M : Word → Word) (C B a : ℕ), ratProg P ∧ FP M ∧ 1≤C ∧
  ∀ p d r : ℕ, 2≤p → 1≤d → d<p → 2≤r → ∀ κ : ℚ, 0<κ → κ<1 → ∃ m : ℕ,
    M (tuple [unary p,unary d,unary r,encRat κ])=unary m ∧
    (∀ m', minimSamples p d r κ m' → m≤C*m') ∧
    let T := polyBound B a (p+d+⌈κ⁻¹⌉₊+r+(encRat κ).length)
    let run := fun (z : Entries m p ℝ) => runR P ([(p:ℝ),d,κ,r,m]++rlist z) T
    (∀ z s, (run z s).isSome) ∧ ∀ u S, admissibleCov d κ S → batch m (gaussian u S) (fun z =>
      frac (fun s => run z s=some (rlist (fun i j => if graphCov S i j then (1:ℝ) else 0)))) ≥ 1-(1/2:ℝ)^r
end
end Atlas500.B
end


/-- The TCS-6572 predicate from this collection of definitions. -/
noncomputable def TCS500_B_Numerical := @Atlas500.B.tcs6572


