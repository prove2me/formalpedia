-- Prove2me | Definitions.hex_db.hex_52.Def_TCS500_B_Interactive
-- name    : TCS500_B_Interactive
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:14.627607+00:00
-- url     : https://prove2.me/theorems/db520e61-222b-5e0e-b5d0-1c23f6c2be13
-- title:
--   TCS500 · Interaction, zero knowledge and memory
-- statement:
--   Defines interactive experiments, statistical information, zero-knowledge requirements, and memory bounds for protocols.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-3691, TCS-4754, TCS-5013, TCS-5847, TCS-6517, TCS-6548, TCS-6580, TCS-7225, TCS-7447, TCS-7455, TCS-7460.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/ExtendedStatistics.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Memory.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/ProtocolExtensions.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/ExtendedInteractive.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/ExtendedZeroKnowledge.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/ExtendedBlind.lean

import Definitions.hex_a5.hex_52.Def_TCS500_B_Query
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupB/ExtendedStatistics.lean -/
section
namespace Atlas500.B.Extended
open Atlas500.B MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section
open Classical

abbrev Supersample (X : Type) (n : ℕ) := Fin n × Bool → X × Bool

def selectorBranch {X W : Type} [MeasurableSpace X] [MeasurableSpace W] {n : ℕ}
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] (A : Kernel (Fin n → X × Bool) W) (b : Cube n) :
    Measure (Supersample X n × Cube n × W) :=
  let selector := fun (z : Supersample X n) (i : Fin n) => z (i,b i)
  let K := A.comap selector (measurable_pi_lambda _ (fun i => measurable_pi_apply (i,b i)))
  (Measure.compProd (Measure.pi (fun _ : Fin n × Bool => P)) K).map (fun (z,w) => (z,b,w))

def experimentCMI {X W : Type} [MeasurableSpace X] [MeasurableSpace W] {n : ℕ}
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] (A : Kernel (Fin n → X × Bool) W) :
    Measure (Supersample X n × Cube n × W) :=
  (1/(2:ℝ≥0∞)^n) • ∑ b : Cube n, selectorBranch P A b

theorem experimentCMI_probability {X W : Type} [MeasurableSpace X] [MeasurableSpace W] {n : ℕ}
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] (A : Kernel (Fin n → X × Bool) W) [IsMarkovKernel A] :
    IsProbabilityMeasure (experimentCMI P A) := by
  unfold experimentCMI
  constructor
  have hb (b : Cube n) : (selectorBranch P A b) Set.univ=1 := by
    unfold selectorBranch
    dsimp only
    rw [Measure.map_apply (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)) MeasurableSet.univ]
    simp
  simp only [Measure.smul_apply, Measure.finsetSum_apply, hb, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul, one_div]
  push_cast
  apply ENNReal.inv_mul_cancel <;> simp

theorem experimentCMI_selector {X W : Type} [MeasurableSpace X] [MeasurableSpace W] {n : ℕ}
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] (A : Kernel (Fin n → X × Bool) W) [IsMarkovKernel A] (a : Cube n) :
    experimentCMI P A {s | s.2.1=a}=1/(2:ℝ≥0∞)^n := by
  let E := {s : Supersample X n × Cube n × W | s.2.1=a}
  have hE : MeasurableSet E := (measurable_fst.comp measurable_snd) (measurableSet_singleton a)
  have hb (b : Cube n) : selectorBranch P A b E=if b=a then 1 else 0 := by
    unfold selectorBranch
    dsimp only
    rw [Measure.map_apply (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)) hE]
    by_cases h : b=a
    · have hpre : (fun (v : Supersample X n × W) => (v.1,b,v.2)) ⁻¹' E=Set.univ := by ext s; simp [E,h]
      rw [hpre]; simp [h]
    · have hpre : (fun (v : Supersample X n × W) => (v.1,b,v.2)) ⁻¹' E=∅ := by ext s; simp [E,h]
      rw [hpre]; simp [h]
  change experimentCMI P A E=_
  simp [experimentCMI,Measure.finsetSum_apply,hb]

def fullCMI {X W : Type} [MeasurableSpace X] [MeasurableSpace W] {n : ℕ}
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] (A : Kernel (Fin n → X × Bool) W) :=
  let μ := experimentCMI P A
  let obs := MeasurableSpace.comap (fun s : Supersample X n × Cube n × W => (s.1,s.2.2)) inferInstance
  (n:ℝ)+(∫ s, ∑ b : Cube n, let p := condExp obs μ (fun v => indicator (v.2.1=b)) s
                            p*logtwo p ∂μ)

def conditionalInformation : Prop := ∃ c : ℝ, 0<c ∧ ∀ (X : Type) [MeasurableSpace X] (H : Set (X → Bool)), H.Nonempty →
  ∀ mH : MeasurableSpace H, letI : MeasurableSpace H := mH
  Measurable (fun z : H × X => z.1.val z.2) →
  ∀ n d : ℕ, 1≤d → d≤n → vc H d → ∃ A : Kernel (Fin n → X × Bool) H, IsMarkovKernel A ∧
    (∀ (P : Measure (X × Bool)) [IsProbabilityMeasure P], fullCMI P A≤c*d) ∧
    ∀ s : Fin n → X × Bool, ∀ h : H, (∫ w : H, loss s w.val ∂(A s))≤loss s h.val+c*Real.sqrt ((d:ℝ)/n)

abbrev Other {n : ℕ} (i : Fin n) := {j : Fin n // j ≠ i}

def without {n : ℕ} {Z : Type} (i : Fin n) (s : Fin n → Z) : Other i → Z := fun j => s j.val

def coordinateVersion {Z : Type} [MeasurableSpace Z] {n : ℕ} (P : Measure (Fin n → Z)) (i : Fin n)
    (K : Kernel (Other i → Z) Z) :=
  IsMarkovKernel K ∧ ∀ E : Set (Other i → Z), MeasurableSet E →
    ∀ F : Set Z, MeasurableSet F → (∫⁻ s in (without i ⁻¹' E), K (without i s) F ∂P) =
      P {s | without i s ∈ E ∧ s i ∈ F}
def dobrushin {Z : Type} [MeasurableSpace Z] {n : ℕ} (P : Measure (Fin n → Z)) (a : ℝ) :=
  ∃ (K : (i : Fin n) → Kernel (Other i → Z) Z) (c : Fin n → Fin n → ℝ),
  (∀ i, coordinateVersion P i (K i) ∧ c i i=0 ∧ (∑ j, c i j)≤a) ∧
  ∀ i j, i≠j → 0 ≤ c i j ∧ ∀ s t : Other i → Z, (∀ k, k.val≠j → s k=t k) →
    ∀ E : Set Z, MeasurableSet E → |((K i s) E).toReal-((K i t) E).toReal| ≤ c i j
def dobrushinGeneralization : Prop := ∀ a : ℝ, 0≤a → a<1 → ∃ C : ℝ, 0≤C ∧
  ∀ (X : Type) [MeasurableSpace X] (H : Set (X → Bool)) (m d : ℕ), 1≤m → H.Nonempty → vc H d →
    (∀ h∈H, Measurable h) → ∀ (D : Measure (X × Bool)) [IsProbabilityMeasure D],
    ∀ (P : Measure (Fin m → X × Bool)) [IsProbabilityMeasure P],
    (∀ i : Fin m, P.map (fun s => s i)=D) → dobrushin P a →
    let dev := fun s : Fin m → X × Bool => sSup {v : ℝ | ∃ h∈H, v=|loss s h - ∫ z, indicator (h z.1≠z.2) ∂D|}
    Measurable dev → ∀ δ : ℝ, 0<δ → δ<1 →
    P.real {s | dev s>C*Real.sqrt ((d+Real.log (2/δ))/m)} ≤ δ
end
end Atlas500.B.Extended
end


/- Source: Atlas500/GroupB/Memory.lean -/
section
namespace Atlas500.B
open scoped BigOperators
noncomputable section
open Classical
def projectEnergy {n m} (c : Fin m → CheckP n) (e : Fin (m+1)) : QM (Cube n) :=
  ∑ x : Cube m, if (List.ofFn x).count true=e.val then (List.finRange m).foldl (fun v i =>
    v*((1/2:ℂ) • (1+(if x i then (-1:ℂ) else 1) • checkOp (c i)))) 1 else 0
def jumpOp {n m} (π : Fin (m+1) → QM (Cube n)) (P : QM (Cube n)) (w : ℤ) :=
  ∑ i : Fin (m+1), ∑ j : Fin (m+1), if (j.val:ℤ)-i.val=w then π j*P*π i else 0
def davies {n m} (c : Fin m → CheckP n) (β : ℝ) (X : QM (Cube n)) :=
  let π := projectEnergy c
  let H : QM (Cube n) := ∑ i : Fin (m+1), (i.val:ℂ) • π i
  (-Complex.I) • (H*X-X*H) + ∑ u : Fin n, ∑ p : Fin 3, ∑ w : Fin (2*m+1),
    let ω : ℤ := (w.val:ℤ)-m
    let A := jumpOp π (pauliM (fun j => if j=u then p.succ else 0) 0) ω
    let B := A.conjTranspose * A
    ((min 1 (Real.exp (-β*ω)) : ℝ):ℂ) • (A*X*A.conjTranspose-(1/2:ℂ) • (B*X+X*B))
def physEvolve {n m} (c : Fin m → CheckP n) (β t : ℝ) (X : QM (Cube n)) : QM (Cube n) :=
  fun i j => ∑' k : ℕ, ((t:ℂ)^k/(k.factorial:ℂ)) * (((davies c β)^[k]) X) i j
def applyCh {α β : Type} [Fintype α] (J : Channel α β) (X : QM α) : QM β :=
  fun u v => ∑ i, ∑ j, J (i,u) (j,v)*X i j
/-- The trace norm is the trace of the unique positive semidefinite square root
of A†A. This definition uses the unhalved convention even for density differences. -/
def traceOneNorm (A : QM Bool) : ℝ :=
  sInf {v | ∃ S : QM Bool, psd S ∧ S*S = A.conjTranspose*A ∧ v = (∑ i, S i i).re}

structure MemoryDevice (n : ℕ) where
  count : ℕ
  locations : Fin n → Vec 3
  checks : Fin count → CheckP n
  encode : Channel Bool (Cube n)

def memoryAdmissible {n} (B : ℕ) (R : ℝ) (D : MemoryDevice n) :=
  (∀ z : Vec 3, (Finset.univ.filter (fun j => distanceE (D.locations j) z ≤ 1)).card ≤ B) ∧
  (∀ j, (Finset.univ.filter (fun i => (D.checks i).2 j ≠ 0)).card ≤ B) ∧
  (∀ i, (∃ j, (D.checks i).2 j ≠ 0) ∧
    (∃ z : Vec 3, ∀ j, (D.checks i).2 j ≠ 0 → distanceE (D.locations j) z ≤ R) ∧
    ∀ j, checkOp (D.checks i)*checkOp (D.checks j) = checkOp (D.checks j)*checkOp (D.checks i)) ∧
  Nonempty (stabilizerSpace D.checks ≃ₗ[ℂ] (Fin 2 → ℂ)) ∧
  cptp D.encode ∧ ∃ decoder : Channel (Cube n) Bool, cptp decoder ∧
    ∀ X : QM Bool, applyCh decoder (applyCh D.encode X) = X

def memoryError {n} (D : MemoryDevice n) (β t : ℝ) : ℝ :=
  sInf {e | ∃ dec : Channel (Cube n) Bool, cptp dec ∧ e = sSup {v |
    ∃ X : QM Bool, state X ∧
      v = traceOneNorm (applyCh dec (physEvolve D.checks β t (applyCh D.encode X)) - X)}}

def lifetime {n} (D : MemoryDevice n) (β : ℝ) : ENNReal :=
  sInf {u | ∃ t : ℝ, 0 ≤ t ∧ u = ENNReal.ofReal t ∧ 1/10 < memoryError D β t}

def tcs6517 : Prop := ∃ (B : ℕ) (R β : ℝ) (size : ℕ → ℕ) (D : (j : ℕ) → MemoryDevice (size j)),
  0 < B ∧ 0 < R ∧ 0 < β ∧ StrictMono size ∧ (∀ j, memoryAdmissible B R (D j)) ∧
  ∀ T : ℝ, 0 < T → ∃ j₀ : ℕ, ∀ j ≥ j₀, ENNReal.ofReal T < lifetime (D j) β

end
end Atlas500.B
end


/- Source: Atlas500/GroupB/ProtocolExtensions.lean -/
section
namespace Atlas500.B
namespace ProtocolExtensions
noncomputable section
open scoped BigOperators Classical

/-- The next request is a polynomial-time function of the complete previous
transcript and the private seed. A leading true submits a request; any other
control word ends the stage. Each oracle invocation samples its reply afresh. -/
abbrev Hist := List (Word × Word)
abbrev ExperimentOracle := Word → (Word → ℝ) → ℝ
def interact (A : Party) (O : ExperimentOracle) (pub seed : Word) (bound : ℕ) :
    ℕ → Hist → (Hist → ℝ) → ℝ
  | 0,h,finish => finish h
  | j+1,h,finish =>
    match A (tuple [pub,seed,talkCode h]) with
    | true::w => let q := w.take bound
                 O q (fun z => interact A O pub seed bound j (h++[(q,z)]) finish)
    | _ => finish h

structure Encryption where
  key : Sampler ℕ (Word × Word)
  enc : Sampler DecInput Word
  dec : DecInput → Option Word
def encodeResult : Option Word → Word | none => [false] | some m => true::m
def Encryption.works (p : Encryption) := fastSampler unary encPair p.key ∧
  fastSampler encDec id p.enc ∧ efficient encDec encodeResult p.dec ∧
  ∀ B d : ℕ, ∃ μ : ℕ → ℝ, negligible μ ∧ ∀ n≥1, ∀ m : Word, m.length ≤ polyBound B d n →
    mean p.key unary n (fun z => mean p.enc encDec (n,z.1,m) (fun c => indicator (p.dec (n,z.2,c)≠some m))) ≤ μ n

def cryptGame (p : Encryption) (A : Attack) (choose : Word → Word × Word)
    (ad : ℕ → Word) (cca b : Bool) (n : ℕ) := mean p.key unary n fun z =>
  dollars (A.T n) fun r =>
    let seed := List.ofFn r; let t := A.T n; let pub := tuple [unary n,z.1,ad n]
    let decrypt w := encodeResult (p.dec (n,z.2,w))
    let pre : ExperimentOracle := fun w f => f (if cca then decrypt w else [])
    interact A.pre pre pub seed t t [] fun h =>
      let state := tuple [pub,seed,talkCode h]
      let (m₀,m₁) := choose state
      if m₀.length≠m₁.length then (1/2:ℝ) else
      mean p.enc encDec (n,z.1,if b then m₁ else m₀) fun c =>
        let st := tuple [state,c]
        let post : ExperimentOracle := fun w f => f (if !cca then [] else if w=c then encodeResult none else decrypt w)
        interact A.post post st seed t t [] (fun j => indicator (A.guess (tuple [st,talkCode j])=[true]))
def Encryption.secure (p : Encryption) (cca : Bool) := p.works ∧
  ∀ (A : Attack) (choose : Word → Word × Word), A.fast → efficient id encPair choose →
  ∀ ad, adviceOK ad → negligible (fun n => |cryptGame p A choose ad cca true n - cryptGame p A choose ad cca false n|/2)
def tcs6548 : Prop := (∃ p : Encryption, p.secure false) → ∃ p : Encryption, p.secure true

structure RandomVRF where
  keys : Sampler ℕ (Word × Word)
  eval : Party
  prove : Sampler Word Word
  verify : Party

def vrGame (v : RandomVRF) (A : Attack) (ad : ℕ → Word) (ideal : Bool) (n : ℕ) := mean v.keys unary n fun z =>
  dollars (A.T n) fun r =>
    let seed := List.ofFn r; let t := A.T n; let pub := tuple [unary n,z.1,ad n]
    let arg (x : Word) := tuple [unary n,z.2,x]
    let O : ExperimentOracle := fun x f => if x.length≠n then f [] else
      mean v.prove id (arg x) (fun pf => f (tuple [v.eval (arg x),pf]))
    interact A.pre O pub seed t t [] fun h =>
      let state := tuple [pub,seed,talkCode h]; let x := A.challenge state
      if x.length≠n ∨ x∈h.map Prod.fst then (1/2:ℝ) else
      dollars n fun u =>
        let st := tuple [state,x,if ideal then List.ofFn u else v.eval (arg x)]
        let post : ExperimentOracle := fun q f => if q=x then f [] else O q f
        interact A.post post st seed t t [] (fun j => indicator (A.guess (tuple [st,talkCode j])=[true]))

def tcs7455 : Prop := (∃ f, oneWay true true f ∧ lengthRegular f) → ∃ v : RandomVRF,
  fastSampler unary encPair v.keys ∧ FP v.eval ∧ fastSampler id id v.prove ∧ FP v.verify ∧
  (∀ n≥1, ∀ r : Cube (randLen v.keys unary n), ∀ x : Cube n, let z := v.keys.sample n (List.ofFn r)
    let w := tuple [unary n,z.2,List.ofFn x]; let y := v.eval w
    y.length=n ∧ ∀ u : Cube (randLen v.prove id w),
      v.verify (tuple [unary n,z.1,List.ofFn x,y,v.prove.sample w (List.ofFn u)])=[true]) ∧
  (∀ n≥1, ∀ pk (x : Cube n) y z a b, v.verify (tuple [unary n,pk,List.ofFn x,y,a])=[true] →
    v.verify (tuple [unary n,pk,List.ofFn x,z,b])=[true] → y=z) ∧
  ∀ A : Attack, A.fast → ∀ ad, adviceOK ad → negligible (fun n => |vrGame v A ad true n-vrGame v A ad false n|)

/-- The public state determines the next bit's speaker or termination; these
choices convey nothing privately. A private decision to change direction or
terminate must be transmitted. Neither message padding nor empty rounds incur
a mandatory cost. Local outputs of the two parties remain private. -/
structure BitProtocol where
  schedule : Party
  send : Party
  finish : Party
def BitProtocol.fast (P : BitProtocol) := FP P.schedule ∧ FP P.send ∧ FP P.finish
def transcript (P : BitProtocol) (c x y a b : Word) : ℕ → Word → Option (Word × Word × Word)
  | 0,_ => none
  | t+1,h =>
    let args (who : Bool) := tuple [c,[who],if who then y else x,if who then b else a,h]
    match P.schedule (tuple [c,h]) with
    | [] => some (h,P.finish (args false),P.finish (args true))
    | [who] => match P.send (args who) with | [bit] => transcript P c x y a b t (h++[bit]) | _ => none
    | _ => none

def tcs5013 : Prop := ∃ (P : BitProtocol) (D : Sampler Word (Word × Word)) (g : ℕ → ℝ) (K q : ℕ),
  P.fast ∧ fastSampler id encPair D ∧ (∀ s, 1 ≤ g s) ∧ 1 ≤ K ∧ 1 ≤ q ∧
  (∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ s≥N, g s/(s:ℝ) ≤ ε) ∧
  ∀ (n : ℕ) (c : BC), c.inputs=2*n → c.outputs.length=1 → c.valid →
  let pub := explicitBC c; let s := c.inputs+c.gates.length; let t := K*(n+s+1)^q+1
  let go (x y : Word) (z : Word × Word) := transcript P pub x y z.1 z.2 t []
  (∀ (x y : Cube n) (r : Cube (randLen D id pub)), let z := D.sample pub (List.ofFn r)
    ∃ (h : Word) (u v : Bool), go (List.ofFn x) (List.ofFn y) z=some (h,[u],[v]) ∧
      (h.length:ℝ) ≤ K*(n+g s) ∧ c.run (List.ofFn x++List.ofFn y)=[xor u v]) ∧
  ∀ (x y y' : Cube n) (who : Bool) (event : Word),
    let obs (v : Cube n) (z : Word × Word) := let i := List.ofFn (if who then v else x)
      let j := List.ofFn (if who then x else v)
      (go i j z).map (fun o => tuple [pub,if who then j else i,if who then z.2 else z.1,
        o.1,if who then o.2.2 else o.2.1])
    mean D id pub (fun z => indicator (obs y z=some event))=mean D id pub (fun z => indicator (obs y' z=some event))
end
end ProtocolExtensions
end Atlas500.B
end


/- Source: Atlas500/GroupB/ExtendedInteractive.lean -/
section
namespace Atlas500.B.Extended
open Atlas500.B MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
open Classical

/-- Following a fixed transcript, state vectors remain unnormalized. Their squared
norms are the probabilities of all previously announced measurement results. -/
def qHistory (m : ℕ) (F : Word → QC) (x : Word) :
    List Word → List Word → QState m → QState m
 | acc, q::y::rest, v =>
   let c := F (tuple [x,tuple (acc++[q]),unary y.length])
   let u := c.gates.foldl qgate v
   qHistory m F x (acc++[q,y]) rest (fun z => if (List.ofFn z).take y.length=y then u z else 0)
 | _, _, v => v

def efficientInteractiveQuantum (P : InteractiveP) (V : Verifier) :=
  ∃ (m : ℕ → ℕ) (F : Word → QC), efficient unary unary m ∧ efficient id (fun c => tuple (c.gates.map QGate.code)) F ∧
  (∀ x : Word, V.width x.length≤m x.length) ∧
  ∀ x pre q k (b : Cube k), k≤m x.length → ∀ c : QC, c=F (tuple [x,tuple (pre++[q]),unary k]) →
    (∀ g∈c.gates, g.valid (m x.length)) ∧
    let v := qHistory (m x.length) F x [] pre init0
    let u := c.gates.foldl qgate v
    (pre.length%2=0 ∧ normSqV v>0 → P x (pre++[q]) k b =
      (∑ z : Cube (m x.length), if (List.ofFn z).take k=List.ofFn b then Complex.normSq (u z) else 0)/normSqV v)

/-- The published circuit format uses a unary wire count and one-based wire names. -/
def verificationCircuitCode (c : QC) : Word :=
  let index := fun (i : ℕ) => frame (((List.range (i.log2+1)).reverse).map i.testBit)
  let gate : QGate → Word
    | .h i => [false,false] ++ index (i+1)
    | .t i => [false,true] ++ index (i+1)
    | .cx i j => [true,false] ++ index (i+1) ++ index (j+1)
  unary c.wires ++ [false] ++ index c.gates.length ++ index (c.out+1) ++ c.gates.flatMap gate

def classicalQuantumVerification : Prop := ∃ (V : Verifier) (P : InteractiveP),
  efficientInteractiveQuantum P V ∧
  proveLanguage V P
    (fun w => ∃ c : QC, w=verificationCircuitCode c ∧ c.valid ∧ qcAccept c vzero vzero≥2/3)
    (fun w => ∃ c : QC, w=verificationCircuitCode c ∧ c.valid ∧ qcAccept c vzero vzero≤1/3) (fun _=>1/3) ∧
  ∀ w, (¬ ∃ c : QC, c.valid ∧ verificationCircuitCode c = w) →
    ∀ C : InteractiveP, properP C → proofExp V C w [] (fun _ b => indicator (b=true)) = 0

abbrev Layers (H : ℕ) := Fin (H+1) → ℕ
abbrev PolicyF {H} (s : Layers H) := (i : Fin (H+1)) → Fin (s i) → Bool
abbrev Path {H} (s : Layers H) := (i : Fin (H+1)) → Fin (s i)
abbrev Visits {H} (s : Layers H) := Path s × Cube (H+1)
structure MDP {H} (s : Layers H) where
  trans : (i : Fin H) → Fin (s i.castSucc) → Bool → Fin (s i.succ) → ℝ
  reward : Fin (s (Fin.last H)) → Bool → Measure ℝ
def MDP.valid {H s} (M : @MDP H s) := (∀ i z a, distribution (M.trans i z a)) ∧
  ∀ z a, M.reward z a Set.univ=1 ∧ M.reward z a (Set.Icc 0 1)=1
def transitions {H s} (M : @MDP H s) (start : Fin (s 0)) (path : Path s) (a : Cube (H+1)) :=
  if path 0=start then ∏ i : Fin H, M.trans i (path i.castSucc) (a i.castSucc) (path i.succ) else 0
def value {H s} (M : @MDP H s) (start : Fin (s 0)) (π : PolicyF s) :=
  ∑ path : Path s, let a := fun i => π i (path i)
    transitions M start path a * ∫ r, r ∂(M.reward (path (Fin.last H)) (a (Fin.last H)))

abbrev Behavior {H} (s : Layers H) (t : ℕ) := Fin t → Fin (H+1) → (Fin t → Visits s) → Vec t → ℝ
def online {H s t} (A : @Behavior H s t) := (∀ j h e, Measurable (A j h e) ∧ ∀ r, 0≤A j h e r ∧ A j h e r≤1) ∧
  ∀ j h e e' r r', (∀ i, i<j → e i=e' i ∧ r i=r' i) →
    (∀ i, i≤h → (e j).1 i=(e' j).1 i) → (∀ i, i<h → (e j).2 i=(e' j).2 i) → A j h e r=A j h e' r'

def episodesFull {H s} (policies : Finset (@PolicyF H s)) (init : Fin (s 0)) (ε : ℝ) :=
  sInf {t : ℕ | ∃ (A : Behavior s t) (O : (Fin t → Visits s) → Vec t → policies → ℝ),
    online A ∧ (∀ e, (∀ π, Measurable (fun z => O e z π)) ∧ ∀ z, distribution (O e z)) ∧
    ∀ M : MDP s, M.valid →
      (∑ e : Fin t → Visits s, let law := fun j : Fin t => M.reward ((e j).1 (Fin.last H)) ((e j).2 (Fin.last H))
        ∫ r : Vec t, (∏ j, transitions M init (e j).1 (e j).2 *
          ∏ h, (if (e j).2 h then A j h e r else 1-A j h e r))*
          (∑ π : policies, O e r π*indicator (∀ other∈policies, value M init other≤value M init π.val+ε))
          ∂(Measure.pi law)) ≥ 2/3}
/-- The submitted function sees the public horizon (number of state layers).
The episode evaluator uses H as the last zero-based index, hence has H+1 layers. -/
abbrev RLProfile := (H : ℕ) → (positive : 0<H) → (s : Fin H → ℕ) →
  Finset ((i : Fin H) → Fin (s i) → Bool) → Fin (s ⟨0,positive⟩) → ℝ → ℝ
def reinforcementLearning (guess : RLProfile) : Prop :=
  ∃ c C : ℝ, 0<c ∧ c≤C ∧ ∀ H s (policies : Finset (@PolicyF H s)) (init : Fin (s 0)) (ε : ℝ),
    (∀ i, 0<s i) → policies.Nonempty → 0<ε → ε<1/2 →
    let g := guess (H+1) (Nat.zero_lt_succ H) s policies init ε
    c*g ≤ (episodesFull policies init ε:ℝ)+1 ∧ (episodesFull policies init ε:ℝ)+1 ≤ C*g
end
end Atlas500.B.Extended
end


/- Source: Atlas500/GroupB/ExtendedZeroKnowledge.lean -/
section
namespace Atlas500.B.Extended
open Atlas500.B
noncomputable section
open scoped BigOperators
open Classical

inductive Event | sent (message : Word) | received (symbol : Option Bool)
def Event.code : Event → Word
 | .sent w => false::w
 | .received none => [true,false]
 | .received (some b) => [true,true,b]

/-- Provers choose their next data bit or the end of this message, based on the
common input and communicated prefix. They never receive a verifier clock, word
width, private auxiliary input or private coin tape. -/
abbrev Prover := Word → List Event → Option Bool → ℝ
def lawful (P : Prover) := ∀ x h, distribution (P x h)
inductive VAction | halt (b : Bool) | ask (q : Word) | readReply
def VAction.code : VAction → Word | .halt b => [false,b] | .ask q => true::true::q | .readReply => [true,false]
structure Ver where
  step : Word → VAction
  B : ℕ
  k : ℕ
def Ver.clock (V : Ver) (x z : Word) := polyBound V.B V.k (x.length+z.length)
def view (x z seed : Word) (h : List Event) (b : Bool) := tuple [x,z,seed,tuple (h.map Event.code),[b]]
def viewRun (V : Ver) (P : Prover) (x z seed : Word) (score : Word → Bool → ℝ) :
    ℕ → List Event → ℝ
 | 0, h => score (view x z seed h false) false
 | t+1, h =>
   match V.step (tuple [x,z,seed,tuple (h.map Event.code)]) with
   | .halt b => score (view x z seed h b) b
   | .ask q => if q.length≤V.clock x z then viewRun V P x z seed score t (h++[.sent q])
                else score (view x z seed h false) false
   | .readReply => ∑ reply : Option Bool, P x h reply*viewRun V P x z seed score t (h++[.received reply])
def expectation (V : Ver) (P : Prover) (x z : Word) (score : Word → Bool → ℝ) :=
  let t := V.clock x z
  dollars t (fun r => viewRun V P x z (List.ofFn r) score t [])
def protocol (V : Ver) (P : Prover) (Y N : Language) (err : ℕ → ℝ) :=
  efficient id VAction.code V.step ∧ lawful P ∧
  (∀ w, Y w → 1-err w.length ≤ expectation V P w [] (fun _ b => indicator (b=true))) ∧
  ∀ w, N w → ∀ C : Prover, lawful C → expectation V C w [] (fun _ b => indicator (b=true))≤err w.length

def zeroKnowledge (perfect : Bool) (Y N : Language) :=
  ∃ (V : Ver) (P : Prover) (err : ℕ → ℝ), negligible err ∧ protocol V P Y N err ∧
  ∀ W : Ver, efficient id VAction.code W.step →
  ∃ (S : Sampler Word (Option Word)) (μ : ℕ → ℝ), fastSampler id (fun o => o.elim [] (fun w => true::w)) S ∧ negligible μ ∧
  ∀ x, Y x → let fail := mean S id x (fun o => indicator (o=none))
    (if perfect then fail≤1/2 else fail=0) ∧ ∀ E : Set Word,
    let p := expectation W P x [] (fun v _ => indicator (v∈E))
    let q := mean S id x (fun o => indicator (∃ w∈E, o=some w))
    if perfect then q=(1-fail)*p else |p-q|≤μ x.length
def pzkSzk : Prop := ∀ Y N, (∀ w, ¬(Y w ∧ N w)) → zeroKnowledge false Y N → zeroKnowledge true Y N

def nonconstantGate : Gate → Bool | .constB _ => false | _ => true
def smallFunction (n : ℕ) (threshold : ℝ) (w : Word) := ∃ c : BC, c.valid ∧ c.inputs=n ∧ c.outputs.length=1 ∧
  ((c.gates.filter nonconstantGate).length:ℝ)≤threshold ∧ w=List.ofFn (fun z : Fin (2^n) =>
    prediction c (fun i : Fin n => z.val.testBit (n-1-i.val)))
def lowComplexity (ε : ℚ) (w : Word) := ∃ n≥1, w.length=2^n ∧ smallFunction n ((w.length:ℝ)^(ε:ℝ)) w
def highComplexity (ε : ℚ) (w : Word) := ∃ n≥1, w.length=2^n ∧ ¬smallFunction n ((w.length:ℝ)^(1-(ε:ℝ))) w
def zkGapMCSP : Prop := ∃ ε : ℚ, 0<ε ∧ ε<1/2 ∧ ∃ (V : Ver) (P : Prover),
  protocol V P (lowComplexity ε) (highComplexity ε) (fun _=>1/3) ∧
  ∀ W : Ver, efficient id VAction.code W.step → ∃ S : Sampler Word Word, fastSampler id id S ∧
  ∀ D : Sampler Word Bool, fastSampler id (fun b => [b]) D → ∀ B k : ℕ, ∃ μ : ℕ → ℝ, negligible μ ∧
  ∀ x z ad : Word, lowComplexity ε x → z.length≤polyBound B k x.length → ad.length≤polyBound B k x.length →
    let test := fun v => mean D id (tuple [x,z,ad,v]) (fun b => indicator (b=true))
    |expectation W P x z (fun v _ => test v)-mean S id (tuple [x,z]) test| ≤ μ x.length
end
end Atlas500.B.Extended
end


/- Source: Atlas500/GroupB/ExtendedBlind.lean -/
section
namespace Atlas500.B.Extended
open Atlas500.B
noncomputable section
open Classical

inductive PartyMove | send (v : Word) | finish (signature : Word) | abort
def PartyMove.code : PartyMove → Word | .send v => false::v | .finish v => true::true::v | .abort => [true,false]
structure BlindScheme where
  keys : Sampler ℕ (Word × Word)
  user : Word → PartyMove
  signer : Word → PartyMove
  verify : Word → Bool
  B : ℕ
  k : ℕ
def BlindScheme.efficient (S : BlindScheme) := fastSampler unary encPair S.keys ∧
  Atlas500.B.efficient id PartyMove.code S.user ∧ Atlas500.B.efficient id PartyMove.code S.signer ∧ Atlas500.B.efficient id (fun b => [b]) S.verify
def BlindScheme.cap (S : BlindScheme) (n : ℕ) (pk : Word) (L : ℕ) := polyBound S.B S.k (n+pk.length+L)
def accepts (S : BlindScheme) (n : ℕ) (pk m sig : Word) := S.verify (tuple [unary n,pk,m,sig])
structure LocalSession where
  secret : Word
  declared : ℕ
  coins : Word
  history : List Word := []
  outcome : Option (Option Word) := none

/-- The only public closing notification is the common stop symbol. A user
records a signature privately only after successful local verification. -/
def activate (S : BlindScheme) (user : Bool) (n : ℕ) (pk w : Word) (s : LocalSession) : LocalSession × Option Word :=
  let cap := S.cap n pk s.declared
  let fail := ({s with outcome:=some none},none)
  if s.outcome.isSome then (s,none) else if w.length>cap ∨ s.history.length>2*cap then fail else
  let h := s.history++[w]
  let input := tuple [unary n,pk,unary s.declared,s.secret,s.coins,tuple h]
  match (if user then S.user else S.signer) input with
  | .abort => fail
  | .send m => if m.length≤cap then ({s with history:=h++[m]},some m) else fail
  | .finish sig => if user ∧ sig.length≤cap ∧ accepts S n pk s.secret sig=true then
      ({s with history:=h,outcome:=some (some sig)},none) else fail

def completeSession (S : BlindScheme) (n : ℕ) (pk : Word) :
  ℕ → LocalSession → LocalSession → Word → Bool
 | 0, _, _, _ => false
 | t+1, signer, user, incoming =>
   let (s,msg) := activate S false n pk incoming signer
   match msg with
   | none => false
   | some w =>
     let (u,reply) := activate S true n pk w user
     match reply with
     | none => (u.outcome.join).isSome
     | some ans => completeSession S n pk t s u ans
def sessionOK (S : BlindScheme) (n : ℕ) (m : Word) := mean S.keys unary n (fun k =>
  let t := S.cap n k.1 m.length
  dollars t (fun a => dollars t (fun b =>
    indicator (completeSession S n k.1 (t+2) ⟨k.2,m.length,List.ofFn a,[],none⟩ ⟨m,m.length,List.ofFn b,[],none⟩ []=false))))

inductive SchedulerMove | newSession (m : Word) | deliver (session : ℕ) (m : Word) | reveal | stop (out : Word)
def SchedulerMove.code : SchedulerMove → Word
 | .newSession m => false::false::m | .deliver i m => false::true::(encNat i++m)
 | .reveal => [true,false] | .stop w => true::true::w
structure Scheduler where
  initial : Word → Word × Word × Word
  step : Word → SchedulerMove
  B : ℕ
  k : ℕ
def Scheduler.efficient (A : Scheduler) := Atlas500.B.efficient id (fun (p,x,y) => tuple [p,x,y]) A.initial ∧ Atlas500.B.efficient id SchedulerMove.code A.step
def Scheduler.time (A : Scheduler) (n : ℕ) := polyBound A.B A.k n
def displayed (s : Option Word) := s.elim [false] (fun w => true::w)

def challengeRevelation (sessions : List LocalSession) (swap : Bool) : Word :=
  let sig := fun (id : ℕ) => (sessions[id]?.bind (fun s => s.outcome)).join
  match sig 0, sig 1 with
  | some a,some b => true::(if swap then tuple [b,a] else tuple [a,b])
  | _,_ => [false]

def validForgery (S : BlindScheme) (n : ℕ) (pk : Word) (num : ℕ) (w : Word) := ∃ pairs : List (Word × Word),
  w=tuple (pairs.map encPair) ∧ pairs.length>num ∧ (pairs.map Prod.fst).Nodup ∧
  ∀ p∈pairs, accepts S n pk p.1 p.2=true

/-- When the adversary is the signer, two hidden user sessions have already
been opened. When it is the user, every newly opened session counts at once. -/
def schedule (S : BlindScheme) (A : Scheduler) (blind swap : Bool) (n : ℕ) (pk sk ctx : Word) :
    ℕ → List LocalSession → List Word → ℝ
 | 0, _, _ => 0
 | t+1, sessions, log =>
   let cmd := A.step (tuple [ctx,tuple log])
   let cont := schedule S A blind swap n pk sk ctx t
   let report := fun m => log++[SchedulerMove.code cmd,m]
   if (SchedulerMove.code cmd).length>A.time n then 0 else match cmd with
   | .stop v => if blind then indicator (v=[true]) else indicator (validForgery S n pk sessions.length v)
   | .reveal => cont sessions (report (if blind then challengeRevelation sessions swap else [false]))
   | .deliver i w =>
      match sessions[i]? with
      | none => cont sessions (report [false])
      | some s =>
        let (u,response) := activate S blind n pk w s
        let info := if blind ∧ 2 ≤ i ∧ u.outcome.isSome then tuple [displayed response,displayed u.outcome.join] else displayed response
        cont (sessions.set i u) (report info)
   | .newSession m =>
      let cap := S.cap n pk m.length
      dollars cap (fun r =>
        let s : LocalSession := ⟨if blind then m else sk,m.length,List.ofFn r,[],none⟩
        if blind then cont (sessions++[s]) (report (encNat sessions.length)) else
          let (s',response) := activate S false n pk [] s
          cont (sessions++[s']) (report (tuple [encNat sessions.length,displayed response])))

def blindness (S : BlindScheme) (A : Scheduler) (ad : ℕ → Word) (swap : Bool) (n : ℕ) :=
  let T := A.time n
  dollars T (fun r =>
    let seed := tuple [unary n,ad n,List.ofFn r]
    let (pk,m₀,m₁) := A.initial seed
    let cap := S.cap n pk m₀.length
    if m₀.length≠m₁.length ∨ pk.length+m₀.length+m₁.length>T then 0 else
    let ctx := tuple [seed,pk,m₀,m₁]
    dollars cap (fun a => dollars cap (fun b => schedule S A true swap n pk [] ctx T
      [⟨if swap then m₁ else m₀,m₀.length,List.ofFn a,[],none⟩,
       ⟨if swap then m₀ else m₁,m₀.length,List.ofFn b,[],none⟩] [])))
def oneMore (S : BlindScheme) (A : Scheduler) (ad : ℕ → Word) (n : ℕ) :=
  mean S.keys unary n (fun z => dollars (A.time n) (fun r =>
    schedule S A false false n z.1 z.2 (tuple [unary n,z.1,ad n,List.ofFn r]) (A.time n) [] []))

def blindSignatures : Prop := (∃ f, oneWay true true f ∧ lengthRegular f) → ∃ S : BlindScheme, S.efficient ∧
  (∀ m : ℕ → Word, adviceOK m → negligible (fun n => sessionOK S n (m n))) ∧
  ∀ A : Scheduler, A.efficient → ∀ ad, adviceOK ad →
    negligible (fun n => |blindness S A ad true n-blindness S A ad false n|) ∧
    negligible (oneMore S A ad)
end
end Atlas500.B.Extended
end


/-- The TCS-5847 predicate from this collection of definitions. -/
noncomputable def TCS500_B_Interactive := @Atlas500.B.Extended.conditionalInformation


