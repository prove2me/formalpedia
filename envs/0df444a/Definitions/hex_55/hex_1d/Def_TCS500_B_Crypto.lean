-- Prove2me | Definitions.hex_55.hex_1d.Def_TCS500_B_Crypto
-- name    : TCS500_B_Crypto
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:39.89854+00:00
-- url     : https://prove2.me/theorems/551d58a8-c2fe-56c8-9264-b87e250af15a
-- title:
--   TCS500 · Cryptography, Hamiltonians and communication protocols
-- statement:
--   Defines cryptographic experiments, Hamiltonian problems and communication protocols using explicit resources and success probabilities.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-1138, TCS-6446, TCS-6454, TCS-6515, TCS-6516, TCS-6549, TCS-6551, TCS-7229, TCS-7236, TCS-7277, TCS-7308, TCS-7454.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Hamiltonians.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Crypto.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Protocols.lean

import Definitions.hex_b0.hex_77.Def_TCS500_B_Numerical
import Definitions.hex_d0.hex_d0.Def_TCS500_B_Quantum

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupB/Hamiltonians.lean -/
section
namespace Atlas500.B
open scoped BigOperators
noncomputable section
open Classical
def identM {α : Type} [DecidableEq α] : QM α := fun i j => if i=j then 1 else 0
def localMatrix {n q} (S : Finset (Fin n)) (A : QM (S → Fin q)) : QM (Fin n → Fin q) :=
  fun x y => if ∀ i, i∉S → x i=y i then A (fun i => x i.val) (fun i => y i.val) else 0
def squareDiff (a b : ℕ) := (a-b)+(b-a)
def normSqV {X : Type} [Fintype X] (v : X → ℂ) := ∑ i, Complex.normSq (v i)
def matVecQ {X : Type} [Fintype X] (H : QM X) (v : X → ℂ) (i : X) := ∑ j, H i j*v j

def tcs6516 : Prop := ∀ q r g : ℕ, 2≤q → 1≤r → 1≤g → ∀ J Δ : ℝ, 0<J → 0<Δ → ∃ C : ℝ, 0≤C ∧
  ∀ L≥1, let n := L*L
    ∀ m : ℕ, ∀ (S : Fin m → Finset (Fin n)) (h : (i : Fin m) → QM (S i → Fin q)),
    (∀ i, (S i).Nonempty ∧ herm (h i) ∧ (∀ v, normSqV (matVecQ (h i) v) ≤ J^2*normSqV v) ∧
      ∀ u∈S i, ∀ v∈S i, max (squareDiff (u.val/L) (v.val/L)) (squareDiff (u.val%L) (v.val%L))≤r) →
    (∀ x, (Finset.univ.filter (fun i => x∈S i)).card ≤ g) →
    let H : QM (Fin n → Fin q) := ∑ i, localMatrix (S i) (h i)
    ∀ (v : (Fin n → Fin q) → ℂ) (E : ℝ), normSqV v=1 → (∀ x, matVecQ H v x=(E:ℂ)*v x) →
    (∀ y, (∑ x, star (v x)*y x)=0 → (E+Δ)*normSqV y ≤ form H y) →
    ∀ A : Finset (Fin n), let boundary := Finset.univ.filter (fun (e : Fin n × Fin n) =>
      e.1∈A ∧ e.2∉A ∧ squareDiff (e.1.val/L) (e.2.val/L)+squareDiff (e.1.val%L) (e.2.val%L)=1)
    entropy (@marginal n (fun _=>q) (fun x y => v x*star (v y)) A) ≤ C*boundary.card

abbrev BinaryPauli (n : ℕ) := Fin n → Bool × Bool
def pw {n} (x : BinaryPauli n) := (Finset.univ.filter (fun i => x i≠(false,false))).card
def anticomm {n} (x y : BinaryPauli n) := ((Finset.univ.filter (fun i => xor ((x i).1 && (y i).2) ((x i).2 && (y i).1))).card % 2 = 1)
def pauliSpan {n m} (c : Fin m → BinaryPauli n) (x : BinaryPauli n) := ∃ I : Finset (Fin m), ∀ i,
  x i=(decide ((I.filter (fun j => (c j i).1)).card%2=1),decide ((I.filter (fun j => (c j i).2)).card%2=1))
def pauliWeight {n} (p : Fin n → Fin 4) := (Finset.univ.filter (fun j => p j ≠ 0)).card

def errorSpace {n} (Q : Submodule ℂ (Cube n → ℂ)) (t : ℕ) : Submodule ℂ (Cube n → ℂ) :=
  Submodule.span ℂ {v | ∃ (p : Fin n → Fin 4) (ψ : Cube n → ℂ),
    pauliWeight p ≤ t ∧ ψ ∈ Q ∧ v = (pauliM p 0).mulVec ψ}

def orthogonalProjection {n} (A : QM (Cube n)) (V : Submodule ℂ (Cube n → ℂ)) :=
  herm A ∧ A*A = A ∧ LinearMap.range A.mulVecLin = V

def tcs6515 : Prop := ∃ (r δ s : ℝ) (w b : ℕ), 0<r ∧ 0<δ ∧ 0<s ∧ 1≤w ∧ 1≤b ∧ ∀ N≥1,
  ∃ (n m k : ℕ) (c : Fin m → CheckP n), N≤n ∧ 1≤m ∧ 1≤k ∧ r*n≤k ∧
  (∀ i, 0 < pauliWeight (c i).2 ∧ pauliWeight (c i).2 ≤ w ∧
    ∀ j, checkOp (c i) * checkOp (c j) = checkOp (c j) * checkOp (c i)) ∧
  (∀ z, (Finset.univ.filter (fun i => (c i).2 z ≠ 0)).card ≤ b) ∧
  let Q := stabilizerSpace c
  Nonempty (Q ≃ₗ[ℂ] (Fin (2^k) → ℂ)) ∧
  (∀ p : Fin n → Fin 4, let E := pauliM p 0
    Q.map E.mulVecLin = Q →
    (¬ ∃ coefficient : ℂ, ∀ ψ ∈ Q, E.mulVec ψ = coefficient • ψ) → δ*n ≤ pauliWeight p) ∧
  ∃ proj : Fin n → QM (Cube n), (∀ t, orthogonalProjection (proj t) (errorSpace Q t.val)) ∧
    let H : QM (Cube n) := ((2*(m:ℂ))⁻¹) • ∑ i, (1 - checkOp (c i))
    let distOp : QM (Cube n) := ∑ t, (1 - proj t)
    psd (H - ((s/n:ℝ):ℂ) • distOp)

def sepState {a b} (ρ : QM (Fin a × Fin b)) := ∃ k : ℕ, ∃ (p : Vec k) (A : Fin k → QM (Fin a)) (B : Fin k → QM (Fin b)),
  distribution p ∧ (∀ i, state (A i) ∧ state (B i)) ∧ ∀ x y, ρ x y = ∑ i, (p i:ℂ)*A i x.1 y.1*B i x.2 y.2
def traceLess {X : Type} [Fintype X] {d : ℕ} (J : Channel X (Fin d)) :=
  psd J ∧ psd (fun i j => (if i=j then 1 else 0)-∑ z, J (i,z) (j,z))
def hiddenLocal {x y a b : ℕ} (P : Fin x → Fin y → Fin a → Fin b → ℝ) :=
  ∃ p : (Fin x → Fin a) × (Fin y → Fin b) → ℝ, distribution p ∧ ∀ i j l m,
    P i j l m = ∑ s, if s.1 i=l ∧ s.2 j=m then p s else 0
def tcs7308 : Prop := ∀ a b : ℕ, 2≤a → 2≤b → ∀ ρ : QM (Fin a × Fin b), state ρ → ¬sepState ρ →
  ∃ k ra rb x y u v : ℕ, 1≤k ∧ 1≤ra ∧ 1≤rb ∧ 1≤x ∧ 1≤y ∧ 1≤u ∧ 1≤v ∧
  ∃ (A : Channel (Fin k → Fin a) (Fin ra)) (B : Channel (Fin k → Fin b) (Fin rb)), traceLess A ∧ traceLess B ∧
  let σ : QM (Fin ra × Fin rb) := fun (i,j) (l,m) => ∑ p, ∑ q, ∑ z, ∑ w,
    A (p,i) (q,l)*B (z,j) (w,m)*∏ h : Fin k, ρ (p h,z h) (q h,w h)
  let prob := (∑ i, σ i i).re
  prob>0 ∧ ∃ (M : Fin x → Obs (Fin u) ra) (N : Fin y → Obs (Fin v) rb), (∀ i, povm (M i)) ∧ (∀ j, povm (N j)) ∧
    ¬hiddenLocal (fun i j h l => (∑ p, ∑ q, σ p q*M i h q.1 p.1*N j l q.2 p.2).re/prob)

structure LHTerm (n : ℕ) where
  support : List (Fin n)
  matrix : Cube support.length → Cube support.length → ℚ × ℚ
def LHTerm.entry {n} (h : LHTerm n) (i j : Cube h.support.length) : ℂ := (h.matrix i j).1+(h.matrix i j).2*Complex.I
def LHTerm.code {n} (h : LHTerm n) := tuple [h.support.flatMap (fun i => encNat i.val),
  (List.finRange (2^h.support.length)).flatMap fun i => (List.finRange (2^h.support.length)).flatMap fun j =>
    let v := h.matrix (fun p => i.val.testBit p.val) (fun p => j.val.testBit p.val)
    encRat v.1++encRat v.2]
def LHTerm.full {n} (h : LHTerm n) : QM (Cube n) := fun x y =>
  if ∀ i, i∉h.support → x i=y i then h.entry (fun j => x h.support[j]) (fun j => y h.support[j]) else 0

def tcs6446 : Prop := ∃ (k d : ℕ) (ε : ℚ), 1≤k ∧ 1≤d ∧ 0<ε ∧ ε<1 ∧ ∀ Y N, (∀ w, ¬(Y w ∧ N w)) →
  qma false false Y N → ∃ R : Word → Word, FP R ∧ ∀ w, Y w ∨ N w →
  ∃ (n : ℕ) (terms : List (LHTerm n)) (a b : ℚ), 1≤n ∧ 1≤terms.length ∧ terms.length≤(n+1)^d ∧
    0≤a ∧ a<b ∧ b≤1 ∧ ε≤b-a ∧ (∀ h∈terms, h.support.Nodup ∧ h.support.length≤k ∧ psd h.entry ∧ psd (fun x y => (if x=y then 1 else 0)-h.entry x y)) ∧
    R w = tuple ([unary n,encRat a,encRat b]++terms.map LHTerm.code) ∧
    let H : QM (Cube n) := (terms.map LHTerm.full).sum
    (Y w → ∃ v, unitState v ∧ form H v≤(a:ℝ)*terms.length) ∧ (N w → ∀ v, unitState v → (b:ℝ)*terms.length≤form H v)
end
end Atlas500.B
end


/- Source: Atlas500/GroupB/Crypto.lean -/
section
namespace Atlas500.B
open scoped BigOperators
noncomputable section
open Classical
def polynomialN (f : ℕ → ℕ) := ∃ C k : ℕ, ∀ n, f n ≤ polyBound C k n
def meanFin {α : Type} [Fintype α] (g : α → ℝ) := (∑ x, g x)/Fintype.card α
abbrev Experiment := ℕ → (Word → ℝ) → ℝ
def indist (nu : Bool) (X Y : Experiment) := ∀ D : Sampler Word Bool, fastSampler id (fun b => [b]) D →
  ∀ ad, adviceOK ad → (nu=false → ∀ n, ad n=[]) → negligible (fun n =>
    let f := fun w => mean D id (tuple [unary n,ad n,w]) (fun b => indicator (b=true))
    |X n f - Y n f|)

def leastPrime (n : ℕ) := sInf {p : ℕ | n≤p ∧ Nat.Prime p}
def noise (v : ℝ) (j : ℤ) := Real.exp (-Real.pi*j^2/v)
def modNoise (q : ℕ) (v : ℝ) (i : ℤ) := (∑' j : ℤ, if j%q=i%q then noise v j else 0)/(∑' j : ℤ, noise v j)
def lweExp (c : ℕ) (wide : Bool) (m : ℕ → ℕ) (structured : Bool) : Experiment := fun n f =>
  let q := leastPrime (n^c); let v : ℝ := if wide then n^2 else 4*n
  let enc := fun (A : Fin (m n) → Fin n → Fin q) (y : Fin (m n) → Fin q) =>
    tuple [encNat n,encNat (m n),encNat q,matWord (fun j : Fin q => encNat j.val) A,vector (fun j : Fin q => encNat j.val) y]
  meanFin (fun A => if structured then meanFin (fun s : Fin n → Fin q => ∑ y : Fin (m n) → Fin q,
    (∏ i, modNoise q v ((y i).val-(∑ j, ((A i j).val:ℤ)*(s j).val)))*f (enc A y)) else meanFin (fun y => f (enc A y)))
def lwe (c : ℕ) (wide : Bool) := ∀ m : ℕ → ℕ, polynomialN m → (∀ n, m n≥1) → indist true (lweExp c wide m true) (lweExp c wide m false)

def eqCircuit (c d : BC) := c.inputs=d.inputs ∧ c.outputs.length=d.outputs.length ∧ ∀ x : Cube c.inputs, c.run (List.ofFn x)=d.run (List.ofFn x)
def explicitBC (c : BC) := unary c.inputs++[false]++c.code
def obfuscation : Prop := ∃ O : Sampler (ℕ × BC) BC,
  let enc := fun (p : ℕ × BC) => tuple [unary p.1,explicitBC p.2]
  fastSampler enc explicitBC O ∧ (∀ n c, c.valid → ∀ r : Cube (randLen O enc (n,c)), let d := O.sample (n,c) (List.ofFn r)
    d.valid ∧ d.inputs=c.inputs ∧ d.outputs.length=c.outputs.length) ∧
  (∀ F : ℕ → BC, polynomialN (fun n => (explicitBC (F n)).length) → (∀ n, (F n).valid) →
    negligible (fun n => mean O enc (n,F n) (fun d => indicator (¬eqCircuit (F n) d)))) ∧
  ∀ F G : ℕ → BC, polynomialN (fun n => (explicitBC (F n)).length) →
    (∀ n, (F n).valid ∧ (G n).valid ∧ (explicitBC (F n)).length=(explicitBC (G n)).length ∧ eqCircuit (F n) (G n)) →
    indist true (fun n f => mean O enc (n,F n) (fun d => f (explicitBC d))) (fun n f => mean O enc (n,G n) (fun d => f (explicitBC d)))
def tcs6550 := lwe 4 true → obfuscation

def encryptMany (p : PKE) (n : ℕ) (key : Word) (f : List Word → ℝ) : Word → ℝ
  | [] => f []
  | b::bs => mean p.enc enc3 (n,key,b) (fun c => encryptMany p n key (fun cs => f (c::cs)) bs)
def fhe : Prop := ∃ (p : PKE) (E : Sampler Word Word) (D a : ℕ), securePKE true p ∧ fastSampler id id E ∧
  (∀ n c (K : Cube (randLen p.key unary n)) (cs : List Word), c.valid → c.outputs.length=1 → cs.length=c.inputs →
    let pk := (p.key.sample n (List.ofFn K)).1; let input := tuple ([unary n,pk,explicitBC c]++cs)
    (∀ z ∈ cs, ∃ (b : Bool) (u : Cube (randLen p.enc enc3 (n,pk,b))), p.enc.sample (n,pk,b) (List.ofFn u)=z) →
    ∀ r : Cube (randLen E id input), (E.sample input (List.ofFn r)).length ≤ polyBound D a n) ∧
  ∀ (F : ℕ → BC) (x : ℕ → Word), (∀ n, (F n).valid ∧ (F n).outputs.length=1 ∧ (x n).length=(F n).inputs) →
    polynomialN (fun n => (explicitBC (F n)).length) → negligible (fun n => mean p.key unary n (fun K =>
      encryptMany p n K.1 (fun cs => mean E id (tuple ([unary n,K.1,explicitBC (F n)]++cs)) (fun z =>
        indicator (p.dec (n,K.2,z) ≠ ((F n).run (x n)).head?))) (x n)))
def tcs6551 := (∀ c : ℕ, 3≤c → lwe c false) → fhe
def tcs7277 := (∃ p, securePKE true p) → fhe

def tcs7236 : Prop := ∃ (C : ℕ) (α : ℕ → ℝ) (M : Sampler Word Word) (E : Word → ℚ), C≥1 ∧ fastSampler id id M ∧ efficient id encRat E ∧
  (∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ d≥N, α d≤ε) ∧ ∀ d≥2, 0≤α d ∧ α d≤1 ∧
  let n := d^C
  let enc := fun D : Fin n → Cube d => tuple [unary d,(List.ofFn (fun i => List.ofFn (D i))).flatten]
  (∀ D D' : Fin n → Cube d, (∃ i, ∀ j, j≠i → D j=D' j) → ∀ O : Set Word,
    mean M id (enc D) (fun s => indicator (s∈O)) ≤ Real.exp 1*mean M id (enc D') (fun s => indicator (s∈O))+1/(100*(n:ℝ)^2)) ∧
  ∀ D : Fin n → Cube d, mean M id (enc D) (fun s => indicator (∀ q : Fin d → Option Bool,
    let input := tuple [unary d,s,(List.ofFn q).flatMap (fun z => match z with | none => [false,false] | some b => [true,b])]
    |(E input:ℝ) - frac (fun i : Fin n => ∀ j b, q j=some b → D i j=b)| ≤ α d)) ≥ 2/3

def ncp : Language := fun w => ∃ a b : ℕ, a≥1 ∧ b≥1 ∧ ∃ (G : Fin a → Cube b) (y : Cube a) (t : ℕ), t≤a ∧
  w=tuple [encNat a,encNat b,(List.ofFn (fun i => List.ofFn (G i))).flatten,List.ofFn y,encNat t] ∧
  ∃ z : Cube b, (Finset.univ.filter (fun i => decide (lpnValue (G i) z) ≠ y i)).card≤t
def tcs6454 : Prop := ¬InBPP ncp → ∀ D : Sampler Word Bool, fastSampler id (fun b => [b]) D →
  ∀ k : ℕ, 1≤k → ∃ N : ℕ, ∀ h ≥ N, let n := h*h; let m := n*n
    let expA := fun (realNoise : Bool) => meanFin (fun A : Fin m → Cube n => meanFin (fun z : Cube n =>
      ∑ y : Cube m, (∏ i, if realNoise then (if y i=decide (lpnValue (A i) z) then 1-1/(h:ℝ) else 1/(h:ℝ)) else 1/2)*
        mean D id (tuple [unary n,(List.ofFn (fun i => List.ofFn (A i))).flatten,List.ofFn y]) (fun b => indicator (b=true))))
    |expA true-expA false| < 1/(n:ℝ)^k

def splitDec {k} (D : Word → Word) (k₀ : ℕ) (L R : Word) (o : Option (Cube k)) :=
  match o with | none => D (tuple [unary k₀,L,R])=[] | some m => D (tuple [unary k₀,L,R])=true::List.ofFn m
def tcs7454 : Prop := ∃ (l : ℕ → ℕ) (E : Sampler Word (Word × Word)) (D : Word → Word) (η : ℕ → ℝ),
  efficient unary unary l ∧ fastSampler id encPair E ∧ FP D ∧ negligible η ∧
  (∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ k≥N, |(k:ℝ)/(2*l k)-1/2|≤ε) ∧
  ∀ k≥1, (∀ L R : Cube (l k), ∃ o : Option (Cube k), splitDec D k (List.ofFn L) (List.ofFn R) o) ∧
  (∀ m : Cube k, ∀ r : Cube (randLen E id (List.ofFn m)), let z := E.sample (List.ofFn m) (List.ofFn r)
    z.1.length=l k ∧ z.2.length=l k ∧ splitDec D k z.1 z.2 (some m)) ∧
  ∀ F G : Word → Word, (∀ w, w.length=l k → (F w).length=l k ∧ (G w).length=l k) →
  ∃ p : Option (Option (Cube k)) → ℝ, distribution p ∧ ∀ m : Cube k,
    (∑ o : Option (Cube k), |mean E id (List.ofFn m) (fun z => indicator (splitDec D k (F z.1) (G z.2) o))-
      (p (some o)+(if o=some m then p none else 0))|)/2 ≤ η k
end
end Atlas500.B
end


/- Source: Atlas500/GroupB/Protocols.lean -/
section
namespace Atlas500.B
open scoped BigOperators
noncomputable section
open Classical
abbrev Party := Word → Word
def partyInput (pub input seed : Word) (history : List Word) := tuple [pub,input,seed,tuple history]
def exchange (A B : Party) (pub x y ra rb : Word) : ℕ → List Word
  | 0 => []
  | n+1 =>
    let t := exchange A B pub x y ra rb n
    t++[if n%2=0 then A (partyInput pub x ra t) else B (partyInput pub y rb t)]

structure Talk where
  A : Party
  B : Party
  endA : Party
  endB : Party
  bits : ℕ → ℕ
  rounds : ℕ → ℕ
  cap : ℕ → ℕ
def Talk.fast (p : Talk) := FP p.A ∧ FP p.B ∧ FP p.endA ∧ FP p.endB ∧
  efficient unary unary p.bits ∧ efficient unary unary p.rounds ∧ polynomialN p.cap
def Talk.out (p : Talk) (pub x y ra rb : Word) :=
  let t := exchange p.A p.B pub x y ra rb (p.rounds pub.length)
  (t,p.endA (partyInput pub x ra t),p.endB (partyInput pub y rb t))
def Talk.capped (p : Talk) (pub x y ra rb : Word) := (tuple (p.out pub x y ra rb).1).length≤p.cap pub.length
def viewP (who : Bool) (pub x y a b : Word) (out : List Word × Word × Word) :=
  tuple [pub,if who then y else x,if who then b else a,tuple out.1,if who then out.2.2 else out.2.1]
def toss (p : Talk) (pub x y : Word) (f : Word → Word → (List Word × Word × Word) → ℝ) :=
  dollars (p.bits pub.length) fun a => dollars (p.bits pub.length) fun b =>
    let r := List.ofFn a; let s := List.ofFn b
    f r s (p.out pub x y r s)

def tcs7229 : Prop := (∃ f, oneWay true false f) → ∃ p : Talk, p.fast ∧
  (∀ n (a b : Cube (p.bits n)), let pub := unary n; let r := List.ofFn a; let s := List.ofFn b
    p.capped pub [] [] r s ∧ (p.out pub [] [] r s).2.1.length=n ∧ (p.out pub [] [] r s).2.2.length=n) ∧
  negligible (fun n => toss p (unary n) [] [] (fun _ _ o => indicator (o.2.1≠o.2.2))) ∧
  indist false (fun n f => toss p (unary n) [] [] (fun _ _ o => f (tuple [tuple o.1,o.2.1])))
    (fun n f => toss p (unary n) [] [] (fun _ _ o => dollars n (fun b => f (tuple [tuple o.1,List.ofFn b]))))

/-- The PKE hypothesis of oblivious transfer permits fresh coins during decryption. -/
def randomizedDecryptPKE (p : PKE) (D : Sampler DecInput (Option Bool)) : Prop :=
  fastSampler unary encPair p.key ∧ fastSampler enc3 id p.enc ∧ fastSampler encDec encOpt D ∧
  (∀ b, negligible (fun n => mean p.key unary n (fun K => mean p.enc enc3 (n,K.1,b)
    (fun c => mean D encDec (n,K.2,c) (fun result => indicator (result ≠ some b)))))) ∧
  pkeHidesBit true p

def tcs6549 : Prop := (∃ p D, randomizedDecryptPKE p D) → ∃ (p : Talk) (S R : Sampler Word Word),
  p.fast ∧ fastSampler id id S ∧ fastSampler id id R ∧
  (∀ n x y z (a b : Cube (p.bits n)),
    let r := List.ofFn a; let s := List.ofFn b; let o := p.out (unary n) [x,y] [z] r s
    p.capped (unary n) [x,y] [z] r s ∧ o.2.1 = [] ∧ (o.2.2 = [] ∨ ∃ b : Bool, o.2.2 = [b])) ∧
  ∀ x y z : ℕ → Bool, let xb := fun n => [x n,y n]; let yb := fun n => [z n]
    let selected := fun n => if z n then y n else x n
    negligible (fun n => toss p (unary n) (xb n) (yb n) (fun _ _ o => indicator (o.2.2≠[selected n]))) ∧
    indist true (fun n f => toss p (unary n) (xb n) (yb n) (fun a b o => f (viewP false (unary n) (xb n) (yb n) a b o)))
      (fun n f => mean S id (tuple [unary n,xb n]) f) ∧
    indist true (fun n f => toss p (unary n) (xb n) (yb n) (fun a b o => f (viewP true (unary n) (xb n) (yb n) a b o)))
      (fun n f => mean R id (tuple [unary n,yb n,[selected n]]) f)

def tcs5013 : Prop := ∃ (p : Talk) (dealer : Sampler Word (Word × Word)) (g : ℕ → ℝ) (K : ℕ),
  p.fast ∧ fastSampler id encPair dealer ∧ (∀ s, 1≤g s) ∧
  (∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ s≥N, g s/(s:ℝ)≤ε) ∧
  ∀ (n : ℕ) (c : BC), c.inputs=2*n → c.outputs.length=1 → c.valid →
  let pub := explicitBC c; let s := c.inputs+c.gates.length
  (∀ (x y : Cube n) (r : Cube (randLen dealer id pub)), let z := dealer.sample pub (List.ofFn r)
    let o := p.out pub (List.ofFn x) (List.ofFn y) z.1 z.2
    (tuple o.1).length ≤ K*(n+g s) ∧ ∃ a b : Bool, o.2.1=[a] ∧ o.2.2=[b] ∧ c.run (List.ofFn x++List.ofFn y)=[xor a b]) ∧
  ∀ (x y y' : Cube n) (who : Bool) (event : Word), let xp := List.ofFn x
    let obs := fun (v : Cube n) (z : Word × Word) => let i := if who then List.ofFn v else xp
      let j := if who then xp else List.ofFn v
      viewP who pub i j z.1 z.2 (p.out pub i j z.1 z.2)
    mean dealer id pub (fun z => indicator (obs y z=event))=mean dealer id pub (fun z => indicator (obs y' z=event))

inductive Formula (n : ℕ) where
 | var (i : Fin n) | constB (b : Bool) | inv (x : Formula n) | dis (x y : Formula n) | conj (x y : Formula n)
def Formula.run {n} (v : Cube n) : Formula n → Bool
 | .var i => v i | .constB b => b | .inv x => !(x.run v) | .dis x y => x.run v || y.run v | .conj x y => x.run v && y.run v
def Formula.code {n} : Formula n → Word
 | .var i => [false,false,false]++encNat i.val | .constB b => [false,true,b] | .inv x => [false,false,true]++x.code
 | .dis x y => [true,false]++x.code++y.code | .conj x y => [true,true]++x.code++y.code
def inst {n} (f : Formula n) := unary n++[false]++f.code
def countF {n} (f : Formula n) := (Finset.univ.filter (fun x => f.run x)).card
def simBound (M : TM) (w : Word) (t : ℕ) (r : Cube t) :=
  sim M t (fun j => if h : j<t then r ⟨j,h⟩ else false) (initial M w)

def countBits (k : ℕ) : Word := ((List.range (k.log2+1)).reverse).map k.testBit

def tcs1138 : Prop := ∃ (P V : TM) (C c K : ℕ), c≥1 ∧ c<C ∧ 2≤K ∧
  let time := fun n : ℕ => 2^(K*(n+1)^c)
  let verify := fun (w pf : Word) => det V (frame w++pf) (K*(w.length+1)^C)
  (∀ w pf, (verify w pf = some [] ∨ ∃ k, verify w pf = some (countBits k)) ∧ ((¬ ∃ n, ∃ φ : Formula n, inst φ=w) ∨ (w.length+1)^C<pf.length → verify w pf=some [])) ∧
  (∀ n (f : Formula n), let w := inst f
    ∃ pf, det P w (time w.length)=some pf ∧ pf.length≤(w.length+1)^C ∧ verify w pf=some (countBits (countF f))) ∧
  ∀ (A : TM) (a d : ℕ), a≥1 → d≥1 → ∃ N : ℕ, ∀ n≥N,
    frac (fun r => ∃ m, ∃ φ : Formula m, ∃ pf bad : Word, let w := inst φ
      w.length=n ∧ simBound A (unary n) ((time n)^a) r=some (tuple [w,pf]) ∧
      verify w pf=some bad ∧ bad≠[] ∧ bad≠countBits (countF φ)) ≤ 1/((time n:ℕ):ℝ)^d
end
end Atlas500.B
end


/-- The TCS-6551 predicate from this collection of definitions. -/
noncomputable def TCS500_B_Crypto := @Atlas500.B.tcs6551


