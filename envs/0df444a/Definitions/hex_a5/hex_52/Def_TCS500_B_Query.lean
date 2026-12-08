-- Prove2me | Definitions.hex_a5.hex_52.Def_TCS500_B_Query
-- name    : TCS500_B_Query
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:51:47.249696+00:00
-- url     : https://prove2.me/theorems/a5525234-e05a-521a-8997-380cb907e4cf
-- title:
--   TCS500 · Query models, measurements and proof systems
-- statement:
--   Defines query access, measurements, adaptive experiments and proof-system predicates.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-0027, TCS-0029, TCS-1573, TCS-4811, TCS-4894, TCS-4927, TCS-6521, TCS-6933.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Query.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Measurements.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Adaptive.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/ProofSystems.lean

import Definitions.hex_55.hex_1d.Def_TCS500_B_Crypto

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupB/Query.lean -/
section
namespace Atlas500.B
open scoped BigOperators
noncomputable section
open Classical
def unitaryM {α : Type} [Fintype α] (U : QM α) := ∀ i j, (∑ t, star (U t i)*U t j)=if i=j then 1 else 0
def effect {α : Type} [Fintype α] (E : QM α) := psd E ∧ psd (fun i j => (if i=j then 1 else 0)-E i j)
abbrev QReg (n w : ℕ) := Option (Fin n) × Bool × Fin w
def qbit {n w} (x : Cube n) (z : QReg n w) : QReg n w := (z.1, xor z.2.1 (z.1.elim false x),z.2.2)
def goodProb (b : Bool) (p : ℝ) := if b then p≥2/3 else p≤1/3
def quantumQueries {n} (D : Set (Cube n)) (f : Cube n → Bool) := sInf {t : ℕ | ∃ w : ℕ, 0<w ∧
  ∃ (v : QReg n w → ℂ) (U : Fin t → QM (QReg n w)) (E : QM (QReg n w)), normSqV v=1 ∧ (∀ i, unitaryM (U i)) ∧ effect E ∧
  ∀ x∈D, goodProb (f x) (form E ((List.finRange t).foldl (fun a i => matVecQ (U i) (fun z => a (qbit x z))) v))}
abbrev ClassicalTree (n t : ℕ) := (Fin t → Cube t → Fin n) × (Cube t → Bool)
def walkTree {n t} (d : ClassicalTree n t) (x : Cube n) := d.2 ((List.finRange t).foldl
  (fun z i => Function.update z i (x (d.1 i z))) (fun _ => false))
def randomQueries {n} (f : Cube n → Bool) := sInf {t : ℕ | ∃ p : ClassicalTree n t → ℝ, distribution p ∧
  ∀ x, (∑ h, p h*indicator (walkTree h x=f x))≥2/3}
def tcs0029 (guess : ℝ) : Prop := |guess-sInf {a : ℝ | 0≤a ∧ ∃ C : ℝ, C>0 ∧ ∀ n≥1, ∀ f : Cube n → Bool,
  (∃ x y, f x≠f y) → (randomQueries f : ℝ)≤C*(quantumQueries Set.univ f:ℝ)^a}| ≤ 1/100

def ccomm {X Y : Type} (D : X → Y → Prop) (f : X → Y → Bool) := sInf {t : ℕ | ∃ a b : ℕ, 0<a ∧ 0<b ∧
  ∃ (v : Fin a × Fin b × Bool → ℂ) (A : X → Fin t → QM (Fin a × Bool)) (B : Y → Fin t → QM (Fin b × Bool))
    (E : Y → QM (Fin b)), normSqV v=1 ∧ (∀ x i, unitaryM (A x i)) ∧ (∀ y i, unitaryM (B y i)) ∧ (∀ y, effect (E y)) ∧
    ∀ x y, D x y → let out := (List.finRange t).foldl (fun (s : Fin a × Fin b × Bool → ℂ) i =>
      let s' := fun (j : Fin a) (k : Fin b) (z : Bool) => ∑ p, ∑ r, A x i (j,z) (p,r)*s (p,k,r)
      fun (j,k,z) => ∑ q, ∑ r, B y i (k,z) (q,r)*s' j q r) v
    goodProb (f x y) (form (fun i j => if i.1=j.1 ∧ i.2.2=j.2.2 then E y i.2.1 j.2.1 else 0) out)}
def tcs3709 : Prop := ∃ (C : ℝ) (k : ℕ), C≥1 ∧ ∀ n≥2, ∃ a b : ℕ, a≥1 ∧ b≥1 ∧ ∃ g : Cube a → Cube b → Bool,
  (∃ x y u v, g x y≠g u v) ∧ ∀ D : Set (Cube n), ∀ f : Cube n → Bool,
    let z := fun (x : Fin n → Cube a) (y : Fin n → Cube b) i => g (x i) (y i)
    let cost := 2*ccomm (fun x y => z x y∈D) (fun x y => f (z x y))
    let q := quantumQueries D f
    (q:ℝ)/(C*(logtwo n)^k)≤cost ∧ (cost:ℝ)≤C*(logtwo n)^k*q

inductive OG | localG (g : QGate) | oracleG (input output : List ℕ)
def OG.code : OG → Word | .localG g => false::g.code | .oracleG a b => true::tuple [a.flatMap encNat,b.flatMap encNat]
def OG.valid (w m l : ℕ) : OG → Prop | .localG g => g.valid w | .oracleG a b => a.length=m ∧ b.length=l ∧ (a++b).Nodup ∧ ∀ i∈a++b, i<w
def oqgate {n} (f : Word → Word) (ψ : QState n) (g : OG) : QState n := match g with
  | .localG h => qgate ψ h
  | .oracleG a b => fun x =>
    let mask := f (a.map (atBit x))
    ψ (fun i => xor (x i) (mask[b.idxOf i.val]?.getD false && decide (i.val∈b)))
structure OQC where
  wires : ℕ
  gates : List OG
def OQC.code (c : OQC) := tuple [unary c.wires,tuple (c.gates.map OG.code)]
def OQC.run (c : OQC) (f : Word → Word) (v : QState c.wires) := c.gates.foldl (oqgate f) v
def init0 {n} : QState n := basis (fun _=>false)

def tcs0027 : Prop := ∃ (m : ℕ → ℕ) (F : ℕ → OQC), efficient unary unary m ∧ efficient unary OQC.code F ∧
  ∀ n≥1, let c := F n; n≤c.wires ∧ (∀ g∈c.gates, g.valid c.wires (m n) 1) ∧
  ∀ U : QM (Cube n), unitaryM U → ∃ f : Word → Bool, ∀ v : Cube n × Cube n → ℂ,
    normSqV v=1 → ∀ E : QM (Cube n × Cube n), effect E →
    let embed := fun (r : Cube n) (x : Cube c.wires) =>
      if ∀ j, n≤j.val → x j=false then v (fun i => atBit x i.val,r) else 0
    let full := fun (z : Cube c.wires × Cube n) => c.run (fun w => [f w]) (embed z.2) z.1
    let actual := form (fun (z z' : Cube c.wires × Cube n) => if ∀ i : Fin c.wires, n ≤ i.val → z.1 i=z'.1 i then
        E (fun i => atBit z.1 i.val,z.2) (fun i => atBit z'.1 i.val,z'.2) else 0) full
    let ideal := form E (fun (x,r) => ∑ y, U x y*v (y,r))
    |actual-ideal| ≤ 1/10

def dm {N} (hN : 0<N) (g h : Fin N × Bool) : Fin N × Bool :=
  (⟨(g.1.val+(if g.2 then N-h.1.val else h.1.val))%N,Nat.mod_lt _ hN⟩,xor g.2 h.2)
def subgroupD {N} (hN : 0<N) (H : Set (Fin N × Bool)) := (⟨0,hN⟩,false) ∈ H ∧
  ∀ g∈H, ∀ h∈H, dm hN g h∈H
def fixedBits (width value : ℕ) : Word := List.ofFn (fun i : Fin width => value.testBit (width-1-i.val))

def tcs6521 : Prop := ∃ (F : ℕ × ℕ → OQC) (post : Word → Word), efficient (fun x => tuple [encNat x.1,unary x.2]) OQC.code F ∧ FP post ∧
  ∀ N : ℕ, ∀ h : 2≤N, ∀ l≥1, let hN : 0<N := lt_of_lt_of_le (by decide : 0<2) h; let b := (N-1).log2+1; let c := F (N,l)
    (∀ g∈c.gates, g.valid c.wires (b+1) l) ∧ ∀ H, subgroupD hN H → ∀ f : Fin N × Bool → Cube l,
      (∀ g g', f g=f g' ↔ (dm hN g '' H)=(dm hN g' '' H)) →
      let oracle := fun w : Word => let v := binaryValue (w.take b)
        if hv : v<N then List.ofFn (f (⟨v,hv⟩,w[b]?.getD false)) else List.replicate l false
      (∑ z, Complex.normSq (c.run oracle init0 z) * indicator (∃ out : List (Fin N × Bool),
        post (tuple [encNat N,unary l,List.ofFn z])=tuple (out.map (fun p => fixedBits b p.1.val++[p.2])) ∧
        ∀ S, subgroupD hN S → ((∀ g∈out, g∈S) ↔ H⊆S))) ≥ 2/3
end
end Atlas500.B
end


/- Source: Atlas500/GroupB/Measurements.lean -/
section
namespace Atlas500.B
open scoped BigOperators
noncomputable section
open Classical
abbrev Cyc (N : ℕ) := Bool × Fin N
def cosetV {N} (s u : Fin N) (x : Cyc N) : ℂ :=
  if (!x.1 ∧ x.2=u) ∨ (x.1=true ∧ x.2.val=(u.val+s.val)%N) then 1/(Real.sqrt 2:ℝ) else 0
def cosetM {N k} (s : Fin N) : QM (Fin k → Cyc N) := fun x y =>
  ∏ i, ((∑ u : Fin N, cosetV s u (x i)*star (cosetV s u (y i)))/(N:ℂ))
def diagInv {α : Type} [Fintype α] (G T P : QM α) := ∃ (U : QM α) (l : α → ℝ),
  unitaryM U ∧ (∀ i, 0≤l i) ∧ ∀ i j,
    G i j = ∑ t, U i t*(l t:ℂ)*star (U j t) ∧
    T i j = ∑ t, U i t*((Real.sqrt (l t))⁻¹:ℝ)*star (U j t) ∧
    P i j = ∑ t, if 0<l t then U i t*star (U j t) else 0
def cosetInput {N k} (x : Fin k → Cyc N) := (List.ofFn x).flatMap (fun (b,i) => b::fixedBits ((N-1).log2+1) i.val)
def tcs4811 : Prop := ∃ (F : Word → QC) (out : Word → Word), efficient id (fun c => unary c.wires++c.code) F ∧ FP out ∧
  ∀ N k m : ℕ, 2≤N → 1≤k → 2≤m →
  let w := tuple [encNat N,unary k,unary m]; let c := F w; let h := k*(2+(N-1).log2)
  c.valid ∧ h≤c.wires ∧
  ∀ T P : QM (Fin k → Cyc N), diagInv (∑ s : Fin N, cosetM s) T P →
  let E : Option (Fin N) → QM (Fin k → Cyc N) := fun j => match j with
    | none => fun i l => (if i=l then 1 else 0)-P i l
    | some s => T * cosetM s * T
  ∀ v : (Fin k → Cyc N) → ℂ, normSqV v=1 →
    let start : QState c.wires := fun x => ∑ z, if cosetInput z++List.replicate (c.wires-h) false=List.ofFn x then v z else 0
    let ψ := c.gates.foldl qgate start
    let dec := fun z => out (tuple [w,List.ofFn z])
    (∀ z : Cube c.wires, dec z=[] ∨ ∃ i : Fin N, dec z=encNat i.val) ∧
    (∑ j : Option (Fin N), |(∑ z, if dec z=j.elim [] (fun i => encNat i.val) then Complex.normSq (ψ z) else 0)-form (E j) v|)/2 ≤ 1/(m:ℝ)

def bosonPermanent {n} (A : CMat (Fin n) (Fin n)) := ∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i)
def dyad (d : ℤ × ℕ) : ℝ := d.1/(2:ℝ)^d.2
def dyadWord (d : ℤ × ℕ) := encInt d.1++unary d.2++[false]
def tcs6933 : Prop := ¬∃ M : Sampler Word Word, fastSampler id id M ∧
  ∀ m n k : ℕ, 1≤n → n≤m → k≥2 → ∀ w : Entries m n ((ℤ × ℕ) × (ℤ × ℕ)),
  let B : CMat (Fin m) (Fin n) := fun i j => (dyad (w i j).1:ℂ)+(dyad (w i j).2:ℂ)*Complex.I
  let inp := tuple [matWord (fun (a,b) => dyadWord a++dyadWord b) w,unary k]
  let gram : QM (Fin n) := fun i j => (∑ t, star (B t i)*B t j)-(if i=j then 1 else 0)
  (∀ x : Fin n → ℂ, normSqV (matVecQ gram x) ≤ normSqV x/4) →
  ∀ A : CMat (Fin m) (Fin n), (∀ i, let v := fun j => B j i-∑ k, if k < i then A j k*(∑ h, star (A h k)*B h i) else 0
    ∀ j, A j i=v j/(Real.sqrt (normSqV v):ℝ)) →
  let occ := fun z : Fin m → Fin (n+1) => (∑ j, (z j).val)=n
  let code := fun z : Fin m → Fin (n+1) => vector (fun j : Fin (n+1) => encNat j.val) z
  (∀ r : Cube (randLen M id inp), ∃ z, occ z ∧ M.sample inp (List.ofFn r)=code z) ∧
  (∑ z : Fin m → Fin (n+1), if occ z then
    let rows := (List.finRange m).flatMap (fun j => List.replicate (z j).val j)
    let perm := @bosonPermanent n (fun i j => (rows[i.val]?.map (fun row => A row j)).getD 0)
    |mean M id inp (fun o => indicator (o=code z)) - Complex.normSq perm/(∏ j, ((z j).val.factorial:ℝ))| else 0)/2 ≤ 1/(k:ℝ)

structure ArbitraryGate where
  arity : ℕ
  op : QM (Cube arity)
def locAction {n} (pos : List (Fin n)) (G : ArbitraryGate) (v : QState n) (x : Cube n) : ℂ :=
  ∑ y : Cube n, if ∀ j, j∉pos → x j=y j then
    let bits := fun (z : Cube n) (i : Fin G.arity) => (pos[i.val]?.map z).getD false
    G.op (bits x) (bits y)*v y else 0
inductive CGate | conj | disj | inv | constB (b : Bool) | modG (m : ℕ)
abbrev WideGate := CGate × List ℕ
def refsOK (n d : ℕ) (l : List WideGate) (o : ℕ) :=
  o<n+l.length ∧ (∀ i : Fin l.length, ∀ j∈l[i].2, j<n+i.val) ∧
  let dep := l.foldl (fun dep g => dep++[1+(g.2.map (fun v => dep[v]?.getD 0)).foldl max 0]) (List.replicate n 0)
  dep[o]?.getD 0 ≤ d
def wideValue (x : Word) (l : List WideGate) (o : ℕ) : Bool :=
  ((l.foldl (fun env (g,refs) => let b := refs.map (fun j => env[j]?.getD false)
    env++[match g with | .conj => b.all id | .disj => b.any id | .inv => !(b.head?.getD false) | .constB v => v
                       | .modG m => decide (b.count true % m=0)]) x)[o]?.getD false)
def tcs4894 : Prop := ∀ (C k d : ℕ) (ε : ℝ), 0<ε → ∃ N : ℕ, ∀ n≥N, ∀ m : ℕ, m≤polyBound C k n →
  ∀ layers : List (List (List (Fin (n+m)) × ArbitraryGate)), layers.length≤d → layers.flatten.length≤polyBound C k n →
  (∀ L∈layers, (L.flatMap Prod.fst).Nodup ∧ ∀ u∈L, u.1.length=u.2.arity ∧ 1≤u.2.arity ∧ u.2.arity≤2 ∧ unitaryM u.2.op) →
  ∀ (h : List WideGate) (o : ℕ), refsOK (n+m) d h o → (∀ g∈h, (∀ v, g.1≠.modG v) ∧ (g.1=.inv → g.2.length=1)) →
    h.length+(h.flatMap Prod.snd).length≤polyBound C k n →
    |dollars n (fun x => let w := List.ofFn x++List.replicate m false
      let v := layers.flatten.foldl (fun ψ g => locAction g.1 g.2 ψ) (fun z => if List.ofFn z=w then 1 else 0)
      ∑ z, Complex.normSq (v z)*(if wideValue (List.ofFn z) h o then 1 else -1)*(-1)^((List.ofFn x).count true))|≤ε

def algebraicC (z : ℂ) := ∃ l : List ℚ, (∃ a∈l, a≠0) ∧ (∑ i : Fin l.length, (l[i]:ℂ)*z^i.val)=0
structure GUses (G : List ArbitraryGate) where
  wires : ℕ
  initial : Word
  gates : List (Fin G.length × List (Fin wires))
  out : Fin wires
def GUses.code {G : List ArbitraryGate} (c : GUses G) := tuple ([unary c.wires,c.initial,encNat c.out.val]++
  c.gates.map (fun (i,p) => tuple [encNat i.val,p.flatMap (fun j => encNat j.val)]))
def gclass (G : List ArbitraryGate) (L : Language) := ∃ F : Word → GUses G, efficient id GUses.code F ∧ ∀ x,
  let c := F x; c.initial.length=c.wires ∧ (∀ u∈c.gates, u.2.Nodup ∧ u.2.length=G[u.1].arity) ∧
  let v := c.gates.foldl (fun z (g,p) => locAction p G[g] z) (fun z => if List.ofFn z=c.initial then 1 else 0)
  goodProb (decide (L x)) (∑ z, if z c.out then Complex.normSq (v z) else 0)
def clifford {n} (V : QM (Cube n)) := ∀ p k, ∃ p' k', V*pauliM p k*V.conjTranspose=pauliM p' k'
def tcs4927 : Prop := ∃ G : List ArbitraryGate, (∀ g∈G, g.arity≥1 ∧ unitaryM g.op ∧ ∀ i j, algebraicC (g.op i j)) ∧
  (∀ L, InP L → gclass G L) ∧ (∃ L, gclass G L ∧ ¬InP L) ∧ (∀ L, gclass G L → bqp L) ∧ (∃ L, bqp L ∧ ¬gclass G L) ∧
  ¬∃ U : QM Bool, unitaryM U ∧ ∀ g∈G, let V : QM (Cube g.arity) := fun x y => ∏ i, U (x i) (y i)
    clifford (V*g.op*V.conjTranspose)
end
end Atlas500.B
end


/- Source: Atlas500/GroupB/Adaptive.lean -/
section
namespace Atlas500.B
open scoped BigOperators
noncomputable section
open Classical
/-- A fixed number of requests with polynomial-size messages suffices after padding.
The strategy sees the previous requests and replies and one private random tape. -/
def dialogue (A : Party) (O : Word → Word) (pub r : Word) (cap : ℕ) : ℕ → List (Word × Word)
 | 0 => []
 | t+1 => let l := dialogue A O pub r cap t
          let q := (A (tuple [pub,r,tuple (l.map encPair)])).take cap
          l++[(q,O q)]
def talkCode (l : List (Word × Word)) := tuple (l.map encPair)
structure Attack where
  pre : Party
  challenge : Party
  post : Party
  guess : Party
  a : ℕ
  k : ℕ
def Attack.fast (A : Attack) := FP A.pre ∧ FP A.challenge ∧ FP A.post ∧ FP A.guess
def Attack.T (A : Attack) (n : ℕ) := polyBound A.a A.k n

def ccaGame (e : PKE) (A : Attack) (ad : ℕ → Word) (b : Bool) (n : ℕ) := mean e.key unary n (fun z =>
  dollars (A.T n) (fun r => let seed := List.ofFn r; let pub := tuple [unary n,z.1,ad n]
    let decrypt := fun c => encOpt (e.dec (n,z.2,c))
    let one := dialogue A.pre decrypt pub seed (A.T n) (A.T n)
    let st := tuple [pub,talkCode one]
    mean e.enc enc3 (n,z.1,b) (fun c => let pub' := tuple [st,c]
      let two := dialogue A.post (fun w => if w=c then [] else decrypt w) pub' seed (A.T n) (A.T n)
      indicator (A.guess (tuple [pub',seed,talkCode two])=[true]))))
def tcs6548 : Prop := (∃ p, securePKE true p) → ∃ e, securePKE true e ∧
  ∀ A : Attack, A.fast → ∀ ad, adviceOK ad → negligible (fun n => |ccaGame e A ad true n-ccaGame e A ad false n|)

structure VR where
  keys : Sampler ℕ (Word × Word)
  eval : Party
  proof : Party
  verify : Party
def vrfGame (v : VR) (A : Attack) (ad : ℕ → Word) (ideal : Bool) (n : ℕ) := mean v.keys unary n (fun z =>
  dollars (A.T n) (fun r => let seed := List.ofFn r; let pub := tuple [unary n,z.1,ad n]
    let E := fun x => v.eval (tuple [unary n,z.2,x])
    let oracle := fun x : Word => if x.length=n then tuple [E x,v.proof (tuple [unary n,z.2,x])] else []
    let one := dialogue A.pre oracle pub seed (A.T n) (A.T n)
    let st := tuple [pub,seed,talkCode one]; let x := A.challenge st
    if x.length≠n ∨ x∈one.map Prod.fst then 0 else
    dollars n (fun u => let st' := tuple [st,x,if ideal then List.ofFn u else E x]
      let two := dialogue A.post (fun y => if x=y then [] else oracle y) st' seed (A.T n) (A.T n)
      indicator (A.guess (tuple [st',talkCode two])=[true]))))
def tcs7455 : Prop := (∃ f, oneWay true true f ∧ lengthRegular f) → ∃ v : VR,
  fastSampler unary encPair v.keys ∧ FP v.eval ∧ FP v.proof ∧ FP v.verify ∧
  (∀ n≥1, ∀ r : Cube (randLen v.keys unary n), ∀ x : Cube n, let z := v.keys.sample n (List.ofFn r)
    let w := tuple [unary n,z.2,List.ofFn x]; let y := v.eval w
    y.length=n ∧ v.verify (tuple [unary n,z.1,List.ofFn x,y,v.proof w])=[true]) ∧
  (∀ n≥1, ∀ pk (x : Cube n) y z a b, v.verify (tuple [unary n,pk,List.ofFn x,y,a])=[true] →
    v.verify (tuple [unary n,pk,List.ofFn x,z,b])=[true] → y=z) ∧
  ∀ A : Attack, A.fast → ∀ ad, adviceOK ad → negligible (fun n => |vrfGame v A ad true n-vrfGame v A ad false n|)

def learnMQ : Prop := ∃ (A F : Party) (B k : ℕ), FP A ∧ FP F ∧ ∀ n s t : ℕ, 1≤n → 1≤s → t≥2 →
  ∀ g : Cube n → Bool, circuitClass n s g →
    let T := polyBound B k (n+s+t)
    frac (fun r : Cube T => let p := tuple [unary n,unary s,unary t]; let seed := List.ofFn r
      let O := fun w => if h : w.length=n then [g (fun i => w[i.val]'(h.symm ▸ i.isLt))] else []
      let l := dialogue A O p seed T T
      ∃ c : BC, F (tuple [p,seed,talkCode l])=c.code ∧ c.inputs=n ∧ c.valid ∧ c.outputs.length=1 ∧
        frac (fun x : Cube n => prediction c x≠g x)≤1/(t:ℝ))≥2/3

def tcs5793 : Prop := ¬learnMQ → ∃ G : Sampler ℕ BC, fastSampler unary explicitBC G ∧
  (∀ n≥1, ∀ r : Cube (randLen G unary n), let c := G.sample n (List.ofFn r); c.valid ∧ c.inputs=n ∧ c.outputs.length=1) ∧
  ∀ (A F : Party) (B k : ℕ), FP A → FP F → negligible (fun n =>
    let T := polyBound B k n
    let query := fun (O : Word → Word) => dollars T (fun r => let p := unary n; let seed := List.ofFn r
      indicator (F (tuple [p,seed,talkCode (dialogue A O p seed T T)])=[true]))
    |mean G unary n (fun c => query (fun w => if w.length=n then c.run w else [])) -
      meanFin (fun g : Cube n → Bool => query (fun w => if h : w.length=n then [g (fun i => w[i.val]'(h.symm ▸ i.isLt))] else []))|)

def riskBC (c h : BC) := frac (fun r : Cube c.inputs => let w := c.run (List.ofFn r)
  (h.run (w.take (w.length-1))).head?.getD false≠w.getLast?.getD false)
def validReply (a b r : ℕ) (c h : BC) := let m := c.outputs.length-1
  h.valid ∧ h.outputs.length=1 ∧ h.inputs=m ∧ h.gates.length≤(m+1)^b ∧
  ∀ g : BC, g.valid → g.inputs=m → g.outputs.length=1 → g.gates.length≤(m+1)^a →
    riskBC c h≤riskBC c g+1/((m+1:ℕ):ℝ)^r
/-- A single oracle machine builds a query one charged bit at a time and reads its
reply one cell at a time. The history is visible to the oracle policy only.
Programs may retain any desired history on their own ordinary work tapes. -/
inductive LearningPort where
  | idle | append (bit : Bool)
inductive LearningCommand (Q Γ I : Type) where
  | stop (answer : Bool)
  | ask (next : Q)
  | step (next : Q) (write : I → Γ) (motion : I → Move) (replyMotion : Move) (port : LearningPort)
structure LearningMachine where
  states : ℕ
  symbols : ℕ
  tapes : ℕ
  table : Fin (states+1) → (Fin (tapes+1) → Fin (symbols+3)) → Option Bool → Bool →
    LearningCommand (Fin (states+1)) (Fin (symbols+3)) (Fin (tapes+1))
structure LearningState (M : LearningMachine) where
  pc : Fin (M.states+1)
  heads : Fin (M.tapes+1) → ℤ
  work : Fin (M.tapes+1) → ℤ → Fin (M.symbols+3)
  queryRev : Word
  reply : Word
  pos : ℤ
  history : List (BC × BC)

def LearningMachine.start (M : LearningMachine) (w : Word) : LearningState M :=
  ⟨0, fun _ => 0, fun tape pos => if tape = 0 ∧ 0 ≤ pos then
    match w[pos.toNat]? with | none => 0 | some false => 1 | some true => 2
    else 0, [], [], 0, []⟩
def learningShift (x : ℤ) : Move → ℤ
  | .stay => x | .left => x-1 | .right => x+1

def LearningMachine.run (M : LearningMachine) (oracle : List (BC × BC) → BC → BC) :
    ℕ → (ℕ → Bool) → LearningState M → Option Bool
  | 0, _, _ => none
  | t+1, r, s =>
    let next := M.run oracle t (fun j => r (j+1))
    let sym := if s.pos<0 then none else s.reply[s.pos.toNat]?
    match M.table s.pc (fun i => s.work i (s.heads i)) sym (r 0) with
    | .stop answer => some answer
    | .ask q =>
      if h : ∃ c : BC, c.code=s.queryRev.reverse ∧ c.valid ∧ c.outputs.length≥2 then
        let c := Classical.choose h
        let a := oracle s.history c
        next {s with pc := q, queryRev := [], reply := a.code, pos := 0, history := s.history++[(c,a)]}
      else none
    | .step q wr mv dir port => next {s with
        pc := q
        heads := fun i => learningShift (s.heads i) (mv i)
        work := fun i j => if j=s.heads i then wr i else s.work i j
        pos := learningShift s.pos dir
        queryRev := match port with | .idle => s.queryRev | .append b => b::s.queryRev}

def tcs1573 : Prop := ∃ a : ℕ, a≥1 ∧ ∀ b≥a, ∃ (r B k : ℕ) (M : LearningMachine), 1≤r ∧ 1≤B ∧
  ∀ O : List (BC × BC) → BC → BC, (∀ history c, c.valid → c.outputs.length≥2 → validReply a b r c (O history c)) →
  ∀ w : Word, let T := polyBound B k w.length
    let run := fun s : Cube T =>
      M.run O T (fun j => if h : j<T then s ⟨j,h⟩ else false) (M.start w)
    (∀ s, (run s).isSome) ∧
    ((¬ ∃ (n : ℕ) (φ : Formula n), inst φ=w) → ∀ s, run s=some false) ∧
    frac (fun s => run s=some (decide (∃ (n : ℕ) (φ : Formula n), inst φ=w ∧ ∃ x, φ.run x=true))) ≥ 2/3

end
end Atlas500.B
end


/- Source: Atlas500/GroupB/ProofSystems.lean -/
section
namespace Atlas500.B
open scoped BigOperators
noncomputable section
open Classical
/-- The prover sees the public input and the message history including the fresh challenge.
Replies of the indicated width are probability masses on explicitly finite strings. -/
abbrev InteractiveP := Word → List Word → (k : ℕ) → Cube k → ℝ
def properP (P : InteractiveP) := ∀ w h k, distribution (P w h k)
structure Verifier where
  step : Party
  accept : Party
  bits : ℕ → ℕ
  width : ℕ → ℕ
  rounds : ℕ → ℕ
def Verifier.valid (V : Verifier) := FP V.step ∧ FP V.accept ∧ efficient unary unary V.bits ∧
  efficient unary unary V.width ∧ efficient unary unary V.rounds
def interact (V : Verifier) (P : InteractiveP) (pub aux seed : Word) (f : Word → Bool → ℝ) : ℕ → List Word → ℝ
 | 0, h =>
   let accept := V.accept (tuple [pub,aux,seed,tuple h])=[true]
   f (tuple [pub,aux,seed,tuple h,[decide accept]]) (decide accept)
 | t+1, h =>
   let w := V.width (pub.length+aux.length)
   let q := (V.step (tuple [pub,aux,seed,tuple h])).take w
   let h' := h++[q]
   ∑ a : Cube w, P pub h' w a * interact V P pub aux seed f t (h'++[List.ofFn a])
def proofExp (V : Verifier) (P : InteractiveP) (w aux : Word) (f : Word → Bool → ℝ) :=
  dollars (V.bits (w.length+aux.length)) (fun r => interact V P w aux (List.ofFn r) f (V.rounds (w.length+aux.length)) [])
def proveLanguage (V : Verifier) (P : InteractiveP) (Y N : Language) (err : ℕ → ℝ) :=
  V.valid ∧ properP P ∧ (∀ w, Y w → 1-err w.length ≤ proofExp V P w [] (fun _ b => indicator (b=true))) ∧
  ∀ w, N w → ∀ C : InteractiveP, properP C → proofExp V C w [] (fun _ b => indicator (b=true))≤err w.length

def zkClass (perfect : Bool) (Y N : Language) := ∃ (V : Verifier) (P : InteractiveP) (err : ℕ → ℝ),
  negligible err ∧ proveLanguage V P Y N err ∧ ∀ W : Verifier, W.valid →
  ∃ (S : Sampler Word (Option Word)) (μ : ℕ → ℝ), fastSampler id (fun o => o.elim [] (fun v => true::v)) S ∧ negligible μ ∧
  ∀ x, Y x → let fail := mean S id x (fun o => indicator (o=none))
    (if perfect then fail≤1/2 else fail=0) ∧ ∀ E : Set Word,
    let p := proofExp W P x [] (fun v _ => indicator (v∈E))
    let q := mean S id x (fun o => indicator (∃ w∈E, o=some w))
    if perfect then q=(1-fail)*p else |p-q|≤μ x.length
def tcs7225 : Prop := ∀ Y N, (∀ w, ¬(Y w ∧ N w)) → zkClass false Y N → zkClass true Y N

def smallTable (n : ℕ) (t : ℝ) (w : Word) := ∃ c : BC, c.valid ∧ c.inputs=n ∧ c.outputs.length=1 ∧
  (c.gates.length:ℝ)≤t ∧ w=List.ofFn (fun z : Fin (2^n) => prediction c (fun i : Fin n => z.val.testBit i.val))
def smallYES (ε : ℚ) (w : Word) := ∃ n : ℕ, w.length=2^n ∧ smallTable n ((w.length:ℝ)^(ε:ℝ)) w
def smallNO (ε : ℚ) (w : Word) := ∃ n : ℕ, w.length=2^n ∧ ¬smallTable n ((w.length:ℝ)^(1-(ε:ℝ))) w
def tcs4754 : Prop := ∃ ε : ℚ, 0<ε ∧ ε<1/2 ∧ ∃ (V : Verifier) (P : InteractiveP),
  proveLanguage V P (smallYES ε) (smallNO ε) (fun _=>1/3) ∧ ∀ W : Verifier, W.valid →
  ∃ S : Sampler Word Word, fastSampler id id S ∧ ∀ D : Sampler Word Bool, fastSampler id (fun b => [b]) D →
  ∀ ad aux : ℕ → Word, adviceOK ad → adviceOK aux → ∃ μ : ℕ → ℝ, negligible μ ∧ ∀ x, smallYES ε x →
    let z := aux x.length; let test := fun v => mean D id (tuple [x,z,ad x.length,v]) (fun b => indicator (b=true))
    |proofExp W P x z (fun v _ => test v) -mean S id (tuple [x,z]) test| ≤ μ x.length

def feasibleQP (P : InteractiveP) := ∃ F : Word → QC, efficient id (fun c => unary c.wires++c.code) F ∧
  ∀ x l k, let c := F (tuple [x,tuple l,unary k]); c.valid ∧ k≤c.wires ∧
    ∀ b : Cube k, P x l k b=∑ z : Cube c.wires, if (List.ofFn z).take k=List.ofFn b then Complex.normSq (c.gates.foldl qgate init0 z) else 0
def tcs6580 : Prop := ∃ (V : Verifier) (P : InteractiveP), feasibleQP P ∧ proveLanguage V P
  (fun w => ∃ c : QC, w=c.code ∧ c.valid ∧ qcAccept c vzero vzero≥2/3)
  (fun w => ∃ c : QC, w=c.code ∧ c.valid ∧ qcAccept c vzero vzero≤1/3) (fun _=>1/3)

structure Blind where
  keys : Sampler ℕ (Word × Word)
  talk : Talk
  verify : Party
def blindStart (v : Blind) (n : ℕ) (key message : Word) (f : Word × Word → ℝ) :=
  mean v.keys unary n (fun z => let pub := tuple [unary n,z.1]
    toss v.talk pub z.2 message (fun r _ o => f (tuple [z.1,z.2,r,tuple o.1,key],o.2.2)))
def tcs7460 : Prop := (∃ f, oneWay true true f ∧ lengthRegular f) → ∃ v : Blind,
  v.talk.fast ∧ fastSampler unary encPair v.keys ∧ FP v.verify ∧
  (∀ n m (r : Cube (randLen v.keys unary n)), let z := v.keys.sample n (List.ofFn r); let pub := tuple [unary n,z.1]
    ∀ a b : Cube (v.talk.bits pub.length), v.talk.capped pub z.2 m (List.ofFn a) (List.ofFn b)) ∧
  (∀ m : ℕ → Word, adviceOK m → negligible (fun n => mean v.keys unary n (fun z => toss v.talk (tuple [unary n,z.1]) z.2 (m n)
    (fun _ _ o => indicator (v.verify (tuple [unary n,z.1,m n,o.2.2])≠[true]))))) ∧
  (∀ m₀ m₁ : ℕ → Word, adviceOK m₀ → adviceOK m₁ →
   indist true (fun n f => blindStart v n [] (m₀ n) (fun x => f x.1)) (fun n f => blindStart v n [] (m₁ n) (fun x => f x.1))) ∧
  ∀ A : Sampler Word Word, fastSampler id id A → ∀ ad m : ℕ → Word, adviceOK ad → adviceOK m →
    negligible (fun n => mean v.keys unary n (fun z => let pub := tuple [unary n,z.1]
      toss v.talk pub z.2 (m n) (fun _ b o => mean A id (tuple [pub,ad n,m n,b,tuple o.1,o.2.2])
        (fun ans => indicator (∃ x y a c : Word, x≠y ∧ ans=tuple [x,a,y,c] ∧
          v.verify (tuple [unary n,z.1,x,a])=[true] ∧ v.verify (tuple [unary n,z.1,y,c])=[true])))))
end
end Atlas500.B
end


/-- The TCS-1573 predicate from this collection of definitions. -/
noncomputable def TCS500_B_Query := @Atlas500.B.tcs1573


