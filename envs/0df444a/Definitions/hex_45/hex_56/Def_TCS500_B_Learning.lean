-- Prove2me | Definitions.hex_45.hex_56.Def_TCS500_B_Learning
-- name    : TCS500_B_Learning
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:29.443892+00:00
-- url     : https://prove2.me/theorems/4556c357-2cc1-5654-aad6-05ef0909e5d4
-- title:
--   TCS500 · Learning algorithms and statistical experiments
-- statement:
--   Defines learners and their resource bounds, samples, statistical experiments, and criteria for successful inference.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-0694, TCS-2336, TCS-2339, TCS-4792, TCS-5090, TCS-5358, TCS-5902, TCS-6541, TCS-6542, TCS-6543, TCS-7293, TCS-7294.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Learning.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Statistical.lean

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupB/Learning.lean -/
section
namespace Atlas500.B
open scoped BigOperators
noncomputable section
open Classical

def shattered {X : Type} (H : Set (X → Bool)) (S : Finset X) :=
  ∀ lab : X → Bool, ∃ h ∈ H, ∀ x ∈ S, h x = lab x
def vc {X : Type} (H : Set (X → Bool)) (d : ℕ) :=
  (∀ S, shattered H S → S.card ≤ d) ∧ ∃ S, shattered H S ∧ S.card = d

def tcs6541 : Prop := ∃ C ≥ 1, ∀ (X : Type) (H : Set (X → Bool)) (d : ℕ), H.Nonempty → 1 ≤ d → vc H d →
  ∃ k b, k+b ≤ C*d ∧ ∃ (compress : Finset (X × Bool) → Finset (X × Bool) × Cube b)
    (decode : Finset (X × Bool) × Cube b → X → Bool), ∀ S,
    (∃ h ∈ H, ∀ z ∈ S, h z.1 = z.2) → (compress S).1 ⊆ S ∧ (compress S).1.card ≤ k ∧
      ∀ z ∈ S, decode (compress S) z.1 = z.2

def scheme {X Y : Type} (H : Set (X → Y)) (s : ℕ) : Prop :=
  ∃ (compress : List (X × Y) → List (X × Y) × Word) (dec : List (X × Y) × Word → X → Y),
  ∀ l, let c := compress l
    c.1.length+c.2.length ≤ s ∧ (∀ z ∈ c.1, z ∈ l) ∧
    ((∃ h ∈ H, ∀ z ∈ l, h z.1 = z.2) → ∀ z ∈ l, dec c z.1 = z.2)
def graphShatter {X Y : Type} (H : Set (X → Y)) (S : Finset X) :=
  ∃ ref : X → Y, ∀ bits : X → Bool, ∃ h ∈ H, ∀ x ∈ S, h x = ref x ↔ bits x = true

def tcs4792 : Prop := ∀ f : ℕ → ℕ,
  (∀ (X : Type) [Nonempty X] (H : Set (X → Bool)) (v : ℕ), H.Nonempty → vc H v → scheme H (f v)) →
  ∃ A ≥ 1, ∀ (X Y : Type) [Nonempty X] [Nonempty Y] (H : Set (X → Y)) (d : ℕ),
    H.Nonempty → (∀ S, graphShatter H S → S.card ≤ d) → (∃ S, graphShatter H S ∧ S.card = d) → scheme H (A*f d)

def tcs2339 : Prop := ∃ K : ℝ, K > 0 ∧ ∀ n (H : Finset (Cube n)) (d : ℕ), H.Nonempty →
  vc (H : Set (Cube n)) d → ∀ D ⊆ H, D.Nonempty → ∃ h ∈ D, ∃ S : Finset (Fin n),
    (S.card : ℝ) ≤ K*d ∧ ∀ g ∈ D, (∀ i ∈ S, g i = h i) → g = h

def distribution {α : Type} [Fintype α] (p : α → ℝ) := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1
def sparseHS {n} (r : ℕ) (h : Cube n → Bool) := ∃ (w : Fin n → ℝ) (θ : ℝ),
  (Finset.univ.filter (fun i => w i ≠ 0)).card ≤ r ∧ ∀ x, h x = true ↔ θ ≤ ∑ i, (if x i then w i else 0)
def tcs0694 : Prop := ∃ C a b : ℝ, 2 ≤ C ∧ 0 < a ∧ 0 < b ∧ ∀ (n r k : ℕ), 2 ≤ n → 1 ≤ r → r ≤ n →
  ∀ (D : Cube n → ℝ) (h : Fin k → Cube n → Bool), distribution D → Function.Injective h →
    (∀ i, sparseHS r (h i)) → (∀ i j, i ≠ j → |∑ x, D x*(if h i x = h j x then 1 else -1)| ≤ 1/(C*(r*logtwo n)^a)) → (k:ℝ) ≤ C*n^b

abbrev Concept := (n : ℕ) → ℕ → (Cube n → Bool) → Prop

def coinDist (n : ℕ) (_ : Cube n) : ℝ := (1/2 : ℝ)^n
def prediction (c : BC) {n} (x : Cube n) : Bool := (c.run (List.ofFn x)).head?.getD false

def trainingInput {n m} (params : Word) (f : Cube n → Bool) (xs : Fin m → Cube n) : Word :=
  tuple [params, (List.ofFn (fun i => (List.ofFn (xs i))++[f (xs i)])).flatten]

def outputsCircuit (learner : Sampler Word Word) (n : ℕ) (input : Word) : Prop :=
  ∀ coins : Cube (randLen learner id input), ∃ h : BC, h.valid ∧ h.inputs=n ∧
    h.outputs.length=1 ∧ h.code=learner.sample input (List.ofFn coins)

def fit (learner : Sampler Word Word) (params : Word) {n} (f : Cube n → Bool) (D : Cube n → ℝ)
    (samples : ℕ) (err : ℝ) : ℝ :=
  ∑ xs : Fin samples → Cube n, (∏ i, D (xs i)) * mean learner id
    (trainingInput params f xs) (fun output =>
      indicator (∃ h : BC, h.valid ∧ h.inputs=n ∧ h.outputs.length=1 ∧ h.code=output ∧
        ∑ x, D x * indicator (prediction h x ≠ f x) ≤ err))

/-- Budget counts both samples and computation polynomially. Supplying all independent
samples up front simulates an example oracle by ignoring the unused suffix. -/
def Learn (target : Concept) (complexity : ℕ → ℕ) (uniform fixedConfidence highConfidence : Bool)
    (minAccuracy : ℕ := 2) (minConfidence : ℕ := 2) : Prop :=
  ∃ (learner : Sampler Word Word) (B k : ℕ), fastSampler id id learner ∧
    ∀ (n s t b : ℕ), n ≥ 1 → t ≥ minAccuracy → b ≥ minConfidence → ∀ f D, target n s f → distribution D →
    (uniform = true → D = coinDist n) →
    let size := n+complexity s+t+(if fixedConfidence then 0 else b)
    let params := tuple [unary n, unary s, unary t, if fixedConfidence then [] else unary b]
    let m := polyBound B k size
    (∀ xs : Fin m → Cube n, outputsCircuit learner n (trainingInput params f xs)) ∧
    fit learner params f D m (1/(t:ℝ)) ≥
      (if fixedConfidence then 2/3 else if highConfidence then 1-(1/2:ℝ)^b else 1-1/(b:ℝ))

def DNF : Concept := fun n s f => s ≥ 1 ∧ ∃ terms : List (List (Fin n × Bool)), terms.length ≤ s ∧
  ∀ x, f x = terms.any (fun t => t.all (fun l => x l.1 == l.2))
def junta : Concept := fun n s f => ∃ u : Finset (Fin n), u.card ≤ s ∧ ∀ x y, (∀ i ∈ u, x i=y i) → f x=f y
inductive BT (n : ℕ) where
  | leaf (b : Bool) | node (i : Fin n) (l r : BT n)
def BT.nodes {n} : BT n → ℕ | .leaf _ => 1 | .node _ l r => 1+l.nodes+r.nodes
def BT.predict {n} (x : Cube n) : BT n → Bool | .leaf b => b | .node i l r => if x i then r.predict x else l.predict x

def circuitClass : Concept := fun n s f => s ≥ n+1 ∧ ∃ h : BC, h.inputs=n ∧ h.inputs+h.gates.length ≤ s ∧
  h.valid ∧ h.outputs.length=1 ∧ ∀ x, f x = prediction h x

def tcs5358 := Learn DNF id false false true
def tcs6543 := Learn (fun n s f => s ≤ n ∧ junta n s f) (fun s => 2^s) true true false 3
def tcs7294 := Learn (fun n s f => ∃ T : BT n, T.nodes ≤ s ∧ ∀ x, T.predict x = f x) id true true false 3
def tcs5090 := (¬ Learn circuitClass id false false false 3 3) → ∃ f, oneWay true false f

def twoHalfspaces : Concept := fun n s f => ∃ (w v : Fin n → ℤ) (a b : ℤ),
  (vector encInt w ++ vector encInt v ++ encInt a ++ encInt b).length ≤ s ∧ ∀ x,
    f x = true ↔ a ≤ ∑ i, (if x i then w i else 0) ∧ b ≤ ∑ i, (if x i then v i else 0)
def tcs7293 : Prop := ∃ (learner : Sampler Word Word) (C a : ℕ), fastSampler id id learner ∧
  ∀ (n B : ℕ) (ε : ℚ), 1 ≤ n → 0 < ε → ε < 1/2 →
  ∀ f D, twoHalfspaces n B f → distribution D →
    let params := tuple [unary n, unary B, encRat ε]
    let m := polyBound C a (n+B+⌈ε⁻¹⌉₊+(encRat ε).length)
    (∀ xs : Fin m → Cube n, outputsCircuit learner n (trainingInput params f xs)) ∧
    fit learner params f D m (ε:ℝ) ≥ 2/3

def lpnValue {n} (x s : Cube n) := (Finset.univ.filter (fun i => x i = true ∧ s i = true)).card % 2 = 1
def tcs6542 : Prop := ∀ η : ℚ, 0 < η → η < 1/2 → ∃ (learner : Sampler Word Word) (B k : ℕ),
  fastSampler id id learner ∧ ∀ n ≥ 1, ∀ secret : Cube n, let m := polyBound B k n
  (∑ samples : Fin m → Cube n × Bool, (∏ i, let z := samples i
      coinDist n z.1 * (if z.2 = decide (lpnValue z.1 secret) then 1-(η:ℝ) else (η:ℝ))) *
    mean learner id (tuple [unary n, (List.ofFn (fun i => (List.ofFn (samples i).1)++[(samples i).2])).flatten])
      (fun out => indicator (out = List.ofFn secret))) ≥ 2/3
end
end Atlas500.B
end


/- Source: Atlas500/GroupB/Statistical.lean -/
section
namespace Atlas500.B
open scoped BigOperators
noncomputable section
open Classical

def ltree {X Y : Type} (H : Set (X → Y)) (d : ℕ) := ∃ (x : Word → X) (y : Word → Bool → Y),
  (∀ p, p.length < d → y p true ≠ y p false) ∧ ∀ b : Cube d, ∃ h ∈ H, ∀ i : Fin d,
    let p := (List.ofFn b).take i.val
    h (x p) = y p (b i)

def tcs2336 : Prop := ∃ C : ℝ, 0<C ∧ ∀ (X Y : Type) [Nonempty X] [Nonempty Y] (H : Set (X → Y))
  (d T : ℕ), H.Nonempty → d≥1 → d≤T → ¬ltree H (d+1) → ∀ ε : ℝ, 0<ε →
  ∃ A : List (X × Y) → X → Y → ℝ,
    (∀ l x, (∀ y, 0≤A l x y) ∧ sSup {v : ℝ | ∃ F : Finset Y, v=∑ y ∈ F, A l x y}=1) ∧
    ∀ z : Fin T → X × Y, ∀ h ∈ H,
      (∑ i, ((1-A ((List.ofFn z).take i.val) (z i).1 (z i).2)-indicator (h (z i).1 ≠ (z i).2))) ≤ C*Real.sqrt (d*T)+ε

def loss {X : Type} {m : ℕ} (s : Fin m → X × Bool) (h : X → Bool) := (∑ i, indicator (h (s i).1 ≠ (s i).2))/m
def tcs5847 : Prop := ∃ c : ℝ, 0<c ∧ ∀ x d n : ℕ, 1≤x → 1≤d → d≤n →
  ∀ H : Finset (Fin x → Bool), H.Nonempty → vc (H : Set (Fin x → Bool)) d →
  ∃ A : (Fin n → Fin x × Bool) → H → ℝ, (∀ s, distribution (A s)) ∧
    (∀ (s : Fin n → Fin x × Bool) (h : H), (∑ w : H, A s w*loss s w.val) ≤ loss s h.val+c*Real.sqrt (d/(n:ℝ))) ∧
    ∀ P : Fin x × Bool → ℝ, distribution P →
      (∑ z : Fin n → Bool → Fin x × Bool, (∏ i, P (z i false)*P (z i true))*
        dollars n (fun b => ∑ h : H, let p := A (fun i => z i (b i)) h
          let q := dollars n (fun b' => A (fun i => z i (b' i)) h)
          p*logtwo (p/q))) ≤ c*d

def tcs3691 : Prop := ∀ a : ℝ, 0≤a → a<1 → ∃ C : ℝ, 0≤C ∧ ∀ x m d : ℕ, 0<x → 0<m →
  ∀ (H : Finset (Fin x → Bool)) (P : (Fin m → Fin x × Bool) → ℝ) (D : Fin x × Bool → ℝ),
  H.Nonempty → vc (H : Set (Fin x → Bool)) d → distribution P → distribution D →
  (∀ i z, ∑ s, (if s i = z then P s else 0) = D z) →
  (∃ (K : Fin m → (Fin m → Fin x × Bool) → Fin x × Bool → ℝ) (c : Fin m → Fin m → ℝ),
    (∀ i s, distribution (K i s)) ∧ (∀ i s t, (∀ j, j≠i → s j=t j) → K i s=K i t) ∧
    (∀ i s z, P (Function.update s i z)= K i s z*(∑ w, P (Function.update s i w))) ∧
    (∀ i, c i i=0 ∧ ∑ j, c i j ≤ a) ∧ (∀ i j s t, i≠j → (∀ u, u≠j → s u=t u) →
      (∑ z, |K i s z-K i t z|)/2 ≤ c i j)) →
  ∀ δ : ℝ, 0<δ → δ<1 → (∑ s, P s*indicator (∃ h ∈ H,
      |loss s h - ∑ z, D z*indicator (h z.1 ≠ z.2)| > C*Real.sqrt ((d+Real.log (2/δ))/m))) ≤ δ

def halfInter : Concept := fun n k f => 1 ≤ k ∧ ∃ (t : ℕ) (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ), t≤k ∧
  ∀ x, f x=true ↔ ∀ i, b i ≤ ∑ j, w i j*(if x j then 1 else -1)
def tcs5088 := Learn halfInter id true true false 3

def codedLetter {q : ℕ} (z : Fin q) := List.ofFn fun i : Fin ((q-1).log2+1) => z.val.testBit i.val
def codedWord {q n : ℕ} (w : Fin n → Fin q) := (List.ofFn w).flatMap codedLetter

def tcs5902 : Prop := ∃ (L : Sampler Word Word) (B k : ℕ), fastSampler id id L ∧
  ∀ q n s a b : ℕ, q≥2 → n≥1 → s≥1 → a≥3 → b≥3 → ∀ (init : Fin s) (step : Fin s → Fin q → Fin s)
    (accept : Fin s → Bool), let target := fun (w : Fin n → Fin q) => accept ((List.ofFn w).foldl step init)
    let m := polyBound B k (q+n+s+a+b)
    let input := fun xs : Fin m → Fin n → Fin q => tuple [unary q,unary n,unary s,unary a,unary b,
      (List.ofFn (fun i => codedWord (xs i)++[target (xs i)])).flatten]
    (∀ xs, outputsCircuit L (n*((q-1).log2+1)) (input xs)) ∧
    (∑ xs : Fin m → Fin n → Fin q, mean L id (input xs) (fun out =>
        indicator (∃ h : BC, h.code=out ∧ h.valid ∧ h.inputs=n*((q-1).log2+1) ∧ h.outputs.length=1 ∧
          frac (fun w : Fin n → Fin q => h.run (codedWord w) ≠ [target w]) ≤ 1/(a:ℝ)))) /
        ((q:ℝ)^(n*m)) ≥ 1-1/(b:ℝ)
end
end Atlas500.B
end


/-- The TCS-6541 predicate from this collection of definitions. -/
noncomputable def TCS500_B_Learning := @Atlas500.B.tcs6541


