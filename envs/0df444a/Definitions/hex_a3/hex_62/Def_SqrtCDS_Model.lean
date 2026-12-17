-- Prove2me | Definitions.hex_a3.hex_62.Def_SqrtCDS_Model
-- name    : SqrtCDS_Model
-- status  : Definition
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:13:20.10223+00:00
-- url     : https://prove2.me/theorems/a3626521-6324-5ea8-95eb-9ba02567ed03
-- title:
--   Inner product, disclosure and routing models, and information and matrix bounds
-- statement:
--   For $n$-bit strings $x,y$, the predicate is the parity of the number of coordinates where both strings have a one. The shared resource is independent of the inputs and the secret. All alphabets and registers are finite. The decoders know both inputs. In disclosure, the referee holds no initial share. The classical model uses conditional probability laws with independent private randomness. Quantum operations use local isometries with discarded environments, and the shared state is a finite ensemble with a hidden index. The bit models allow both senders to know the bit. In the qubit models Alice receives the qubit. Total communication is the sum of the binary logarithms of the message alphabet sizes or dimensions. The model also defines the Holevo information of a fair bit, the Walsh sign and the mean of the square roots of the singular values of a matrix.
-- source:
--   Hexagon 2612.02818v1, §§1.1–1.2, 2.1 and 3.1, pp. 1–2 and 4 (Theorem 1 and Lemmas 2–3). https://hexagonmath.org/2612.02818v1 · Lean source https://github.com/kevinbogner/sqrt-CDS/blob/37edfaced1acb1d52d74996767aa7fc4be917118/Statement.lean#L19-L366

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Square-root lower bounds for classical and quantum conditional disclosure of secrets and f-routing

Theorem 1 is the conjunction `SqrtCDS.Theorem1`. Lemmas 2 and 3 are
`QuantumCDS.HolevoBound` and `QuantumCDS.MatrixWalshBound`.
The two inputs are n-bit strings and the predicate is inner product modulo two.
The constants are independent of every register size. All logarithms are binary.
A conjunction of two cost bounds charges each resource separately.
-/

/-! ## Classical conditional disclosure

Both senders may know the secret. Given the shared tape, the input pair and
the secret, the senders sample their messages independently.
-/

namespace ExplicitCDS
noncomputable section

abbrev Word (n : ℕ) := Fin n → Bool

def ip {n : ℕ} (x y : Word n) : Bool :=
  decide ((Finset.univ.filter fun i => x i && y i).card % 2 = 1)

/-- A finite probability distribution. -/
structure Law (T : Type) [Fintype T] where
  mass : T → ℝ
  nonneg : ∀ t, 0 ≤ mass t
  total : ∑ t, mass t = 1

/-- R is the alphabet of the shared random variable. A and B are
the message alphabets. The prior is independent of the inputs and
the secret. The senders' private coins are represented by local laws. -/
structure Scheme (n : ℕ) (R A B : Type) [Fintype R] [Fintype A] [Fintype B] where
  prior : Law R
  alice : Word n → Bool → R → Law A
  bob : Word n → Bool → R → Law B

variable {n : ℕ} {R A B : Type} [Fintype R] [Fintype A] [Fintype B]

namespace Scheme
variable (p : Scheme n R A B)

/-- Transcript distribution for a fixed value of the shared variable. -/
def localLaw (x y : Word n) (s : Bool) (r : R) (z : A × B) : ℝ :=
  (p.alice x s r).mass z.1 * (p.bob y s r).mass z.2

def transcript (x y : Word n) (s : Bool) (z : A × B) : ℝ :=
  ∑ r, p.prior.mass r * p.localLaw x y s r z

def tapeEntropy : ℝ :=
  ∑ r, p.prior.mass r * Real.logb 2 (1 / p.prior.mass r)

def communication (_p : Scheme n R A B) : ℝ :=
  Real.logb 2 (Fintype.card A) + Real.logb 2 (Fintype.card B)

/-- A randomized referee decodes each secret on every true input.
On every false input one simulator works for both secrets. -/
def Errors (e d : ℝ) : Prop :=
  (∃ zero : Word n → Word n → A × B → ℝ,
    (∀ x y z, zero x y z ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ x y, ip x y = true →
      1 - e ≤ ∑ z, p.transcript x y false z * zero x y z ∧
      (∑ z, p.transcript x y true z * zero x y z) ≤ e) ∧
  ∀ x y, ip x y = false → ∃ sim : Law (A × B), ∀ s,
    (∑ z, |p.transcript x y s z - sim.mass z|) / 2 ≤ d

end Scheme

/-- Theorem 1, classical CDS. Charge total message bits and shared Shannon entropy. -/
def ClassicalLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (R A B : Type) [Fintype R] [Fintype A] [Fintype B] (p : Scheme n R A B),
    p.Errors (1 / 10) (1 / 10) →
      c * Real.sqrt n ≤ p.communication ∧ c * Real.sqrt n ≤ p.tapeEntropy

end
end ExplicitCDS

/-! ## Quantum model

Registers are indexed by arbitrary finite types. Isometries followed by
discarding a register describe local channels, including private randomness.
Both parties use the same input-independent source. A decoder knows both
inputs. The referee in disclosure has no share of the source.
-/

namespace QuantumCDS
noncomputable section

abbrev Q := Fin 2
abbrev Word (n : ℕ) := Fin n → Bool

def ip {n : ℕ} (x y : Word n) : Bool :=
  decide ((Finset.univ.filter fun i => x i && y i).card % 2 = 1)

/-- The entries of an isometry, in output-input order. -/
structure Iso (I O : Type) [Fintype I] [Fintype O] where
  amp : O → I → ℂ
  preserves : ∀ v : I → ℂ, ∑ o, ‖∑ i, amp o i * v i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2

/-- A channel to a qubit. Its environment is discarded. -/
structure Decoder (Y : Type) [Fintype Y] where
  Env : Type
  [envFinite : Fintype Env]
  op : Iso Y (Q × Env)

attribute [instance] Decoder.envFinite

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Uniform mean over all input pairs. -/
def mean {n : ℕ} (f : Word n → Word n → ℝ) : ℝ :=
  (∑ x, ∑ y, f x y) / 4^n

variable {L R U V : Type} [Fintype L] [Fintype R] [Fintype U] [Fintype V] {n : ℕ}

structure Pure (L R : Type) [Fintype L] [Fintype R] where
  amp : L → R → ℂ
  normalized : ∑ l, ∑ r, ‖amp l r‖ ^ 2 = 1

/-- A mixed resource given by an ensemble. Its index is hidden. -/
structure Source (L R : Type) [Fintype L] [Fintype R] where
  count : ℕ
  p : Fin count → ℝ
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  state : Fin count → Pure L R

def Source.density (w : Source L R) : Matrix (L × R) (L × R) ℂ :=
  fun i j => ∑ k, (w.p k : ℂ) * (w.state k).amp i.1 i.2 * star ((w.state k).amp j.1 j.2)

def left (w : Source L R) : Matrix L L ℂ :=
  fun i j => ∑ r, w.density (i,r) (j,r)

def right (w : Source L R) : Matrix R R ℂ :=
  fun i j => ∑ l, w.density (l,i) (l,j)

def entropy {I : Type} [Fintype I] [DecidableEq I] (ρ : Matrix I I ℂ) : ℝ :=
  if h : ρ.IsHermitian then ∑ i, -(h.eigenvalues i * Real.logb 2 (h.eigenvalues i)) else 0

def shared [DecidableEq L] [DecidableEq R] (w : Source L R) : ℝ :=
  min (entropy (left w)) (entropy (right w))

def pureLeft (v : Pure L R) : Matrix L L ℂ :=
  fun i j => ∑ r, v.amp i r * star (v.amp j r)

/-- Infimum of the average pure-state entropy over all finite decompositions of w. -/
def formation [DecidableEq L] (w : Source L R) : ℝ :=
  sInf {e : ℝ | ∃ v : Source L R, v.density = w.density ∧
    e = ∑ i, v.p i * entropy (pureLeft (v.state i))}

def communication (U V : Type) [Fintype U] [Fintype V] : ℝ :=
  Real.logb 2 (Fintype.card U) + Real.logb 2 (Fintype.card V)

/-! The trace norm is the sum of the singular values. -/
section Operators
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]

def singular (M : Matrix I I ℂ) (i : I) : ℝ :=
  Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues i)

def nuclear (M : Matrix I I ℂ) : ℝ := ∑ i, singular M i

end Operators

/-! ## Disclosure of a bit -/

/-- For disclosure of a bit, either sender can use the secret s.
The local environments X,Y are discarded and the messages U,V are sent. -/
structure BitEncoders (n : ℕ) (L R X Y U V : Type)
    [Fintype L] [Fintype R] [Fintype X] [Fintype Y] [Fintype U] [Fintype V] where
  a : Word n → Q → Iso L (X × U)
  b : Word n → Q → Iso R (Y × V)

def BitEncoders.wave (e : BitEncoders n L R X Y U V) (v : Pure L R)
    (x y : Word n) (s : Q) (t : X × Y) (u : U × V) : ℂ :=
  ∑ l, (e.a x s).amp (t.1,u.1) l * ∑ r, (e.b y s).amp (t.2,u.2) r * v.amp l r

/-- Probability of the correct computational-basis outcome on a fixed secret. -/
def bitCorrect (w : Source L R) (e : BitEncoders n L R X Y U V) (x y : Word n)
    (d : Decoder (U × V)) (s : Q) : ℝ :=
  ∑ i, w.p i * ∑ t : X × Y, ∑ j : d.Env,
    ‖∑ u, d.op.amp (s,j) u * e.wave (w.state i) x y s t u‖ ^ 2

/-- The state of the two messages after discarding the local environments. -/
def bitMessage (w : Source L R) (e : BitEncoders n L R X Y U V)
    (x y : Word n) (s : Q) : Matrix (U × V) (U × V) ℂ :=
  fun i j => ∑ h, (w.p h : ℂ) * ∑ t,
    e.wave (w.state h) x y s t i * star (e.wave (w.state h) x y s t j)

open scoped ComplexOrder in
/-- A single state σ simulates both secrets at each zero. Trace distance is
half the trace norm. At each one, the same decoder must work for either bit. -/
def bitErrorsAtMost [DecidableEq U] [DecidableEq V]
    (w : Source L R) (e : BitEncoders n L R X Y U V) (ε : ℝ) : Prop :=
  (∀ x y, ip x y = true → ∃ d : Decoder (U × V), ∀ s,
    1 - ε ≤ bitCorrect w e x y d s) ∧
  (∀ x y, ip x y = false → ∃ σ : Matrix (U × V) (U × V) ℂ,
    σ.PosSemidef ∧ σ.trace = 1 ∧ ∀ s, nuclear (bitMessage w e x y s - σ) / 2 ≤ ε)

/-- Theorem 1, quantum CDS with a bit secret. -/
def BitLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (L R X Y U V : Type) [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
      [Fintype U] [Fintype V] [DecidableEq L] [DecidableEq R] [DecidableEq U] [DecidableEq V]
      (w : Source L R) (e : BitEncoders n L R X Y U V),
      bitErrorsAtMost w e (1 / 10) →
      c * Real.sqrt n ≤ shared w ∧ c * Real.sqrt n ≤ communication U V

/-! ## Disclosure and routing of a qubit

Alice receives the qubit. In disclosure, Alice and Bob send U and V to
the referee and discard X and Y. In routing, Alice keeps X and sends U,
while Bob sends Y and keeps V. The selected receiver decodes after the
simultaneous exchange. We compare channels using the unhalved trace norm
on every input with an arbitrary finite reference Z.
-/

structure Operations (n : ℕ) (L R X Y U V : Type)
    [Fintype L] [Fintype R] [Fintype X] [Fintype Y] [Fintype U] [Fintype V] where
  a : Word n → Iso (Q × L) (X × U)
  b : Word n → Iso R (Y × V)

variable {Z : Type} [Fintype Z]

structure Decoders (n : ℕ) (X Y U V : Type) [Fintype X] [Fintype Y] [Fintype U] [Fintype V] where
  a : Word n → Word n → Decoder (X × Y)
  b : Word n → Word n → Decoder (U × V)

def Operations.out (p : Operations n L R X Y U V) (x y : Word n) (v : Pure L R)
    (ξ : Z → Q → ℂ) (z : Z) (t : X × Y) (u : U × V) : ℂ :=
  ∑ i, ξ z i * ∑ l, (p.a x).amp (t.1,u.1) (i,l) * ∑ r, (p.b y).amp (t.2,u.2) r * v.amp l r

def vectorState (v : Z → Y → ℂ) : Matrix (Z × Y) (Z × Y) ℂ :=
  fun i j => v i.1 i.2 * star (v j.1 j.2)

def decodeState (v : Z → X → Y → ℂ) (d : Decoder Y) : Matrix (Z × Q) (Z × Q) ℂ :=
  ∑ t, ∑ j : d.Env, vectorState (fun z s => ∑ y, d.op.amp (s,j) y * v z t y)

def averageState (τ : Source Z Q) (A : (Z → Q → ℂ) → Matrix (Z × Y) (Z × Y) ℂ) :=
  ∑ i, τ.p i • A (τ.state i).amp

/-- Raw trace norm on every mixed input, including a reference Z. -/
def mixedClose [DecidableEq Z] [DecidableEq Y]
    (A B : (Z → Q → ℂ) → Matrix (Z × Y) (Z × Y) ℂ) (ε : ℝ) : Prop :=
  ∀ τ : Source Z Q, nuclear (averageState τ A - averageState τ B) ≤ ε

def recoveredState (w : Source L R) (p : Operations n L R X Y U V)
    (x y : Word n) (d : Decoder (U × V)) (ξ : Z → Q → ℂ) : Matrix (Z × Q) (Z × Q) ℂ :=
  ∑ i, w.p i • decodeState (p.out x y (w.state i) ξ) d

def messageState (w : Source L R) (p : Operations n L R X Y U V)
    (x y : Word n) (ξ : Z → Q → ℂ) : Matrix (Z × U × V) (Z × U × V) ℂ :=
  ∑ i, w.p i • ∑ t, vectorState (fun z b => p.out x y (w.state i) ξ z t b)

def simulatedState {K : Type} [Fintype K] (m : K → Y → ℂ)
    (ξ : Z → Q → ℂ) : Matrix (Z × Y) (Z × Y) ℂ :=
  ∑ i, ∑ k, vectorState (fun z b => ξ z i * m k b)

/-- Recovery on ones and simulation by a fixed output state on zeros.
The simulator m purifies this state with environment K. -/
def recoveryErrors [DecidableEq U] [DecidableEq V]
    (w : Source L R) (p : Operations n L R X Y U V) (u v : ℝ) : Prop :=
  (∀ x y, ip x y = true → ∃ d : Decoder (U × V),
    ∀ (Z : Type) [Fintype Z] [DecidableEq Z],
      mixedClose (Z := Z) (recoveredState w p x y d) vectorState u) ∧
  (∀ x y, ip x y = false → ∃ (K : Type) (_ : Fintype K) (m : K → U × V → ℂ),
    (∑ k, ∑ t, ‖m k t‖ ^ 2) = 1 ∧
    ∀ (Z : Type) [Fintype Z] [DecidableEq Z],
      mixedClose (Z := Z) (messageState w p x y) (simulatedState m) v)

/-- Theorem 1, quantum CDS with a qubit secret. -/
def QubitLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (L R X Y U V : Type) [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
      [Fintype U] [Fintype V] [DecidableEq L] [DecidableEq R] [DecidableEq U] [DecidableEq V]
      (w : Source L R) (p : Operations n L R X Y U V),
      recoveryErrors w p (1 / 10) (1 / 10) →
      c * Real.sqrt n ≤ shared w ∧ c * Real.sqrt n ≤ communication U V

/-- Bob recovers on ones and Alice on zeros. -/
def routedState (w : Source L R) (p : Operations n L R X Y U V) (d : Decoders n X Y U V)
    (x y : Word n) (ξ : Z → Q → ℂ) : Matrix (Z × Q) (Z × Q) ℂ :=
  ∑ i, w.p i • (if ip x y then decodeState (p.out x y (w.state i) ξ) (d.b x y)
    else decodeState (fun z u t => p.out x y (w.state i) ξ z t u) (d.a x y))

def routingError (w : Source L R) (p : Operations n L R X Y U V)
    (d : Decoders n X Y U V) (x y : Word n) (ε : ℝ) : Prop :=
  ∀ (Z : Type) [Fintype Z] [DecidableEq Z],
    mixedClose (Z := Z) (routedState w p d x y) vectorState ε

/-- Theorem 1, one simultaneous round of routing. The diamond error is
averaged over uniform input pairs. Messages and local memory are free. -/
def RoutingLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (L R X Y U V : Type) [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
      [Fintype U] [Fintype V] [DecidableEq L] [DecidableEq R]
      (w : Source L R) (p : Operations n L R X Y U V) (d : Decoders n X Y U V)
      (err : Word n → Word n → ℝ),
      (∀ x y, routingError w p d x y (err x y)) → mean err ≤ 1 / 10 →
      c * Real.sqrt n ≤ formation w

end
end QuantumCDS

/-- All rows of the resource table in Theorem 1. -/
def SqrtCDS.Theorem1 : Prop :=
  ExplicitCDS.ClassicalLowerBound ∧ QuantumCDS.BitLowerBound ∧
  QuantumCDS.QubitLowerBound ∧ QuantumCDS.RoutingLowerBound

namespace QuantumCDS
noncomputable section

/-! ## Lemma 2. Information about a fair bit -/

/-- The entropy of the average state minus the average of the two entropies. -/
def holevo {I : Type} [Fintype I] [DecidableEq I] (A B : Matrix I I ℂ) : ℝ :=
  entropy ((1 / 2 : ℝ) • (A + B)) - (entropy A + entropy B) / 2

def walsh {n : ℕ} (x y : Word n) : ℝ := if ip x y then -1 else 1

/-- A fixed absolute Walsh correlation of the Holevo information forces both
costs to grow. The local encoders may depend on the bit. There is no decoder
or privacy hypothesis. The constants depend only on g. -/
def HolevoBound : Prop :=
  ∀ g : ℝ, 0 < g → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (L R X Y U V : Type) [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
      [Fintype U] [Fintype V] [DecidableEq L] [DecidableEq R] [DecidableEq U] [DecidableEq V]
      (w : Source L R) (e : BitEncoders n L R X Y U V),
      g ≤ |mean (fun x y => walsh x y * holevo (bitMessage w e x y 0) (bitMessage w e x y 1))| →
      c * Real.sqrt n ≤ shared w ∧ c * Real.sqrt n ≤ communication U V

/-! ## Lemma 3. Matrix Walsh bound -/

abbrev Table (n : ℕ) (A B : Type) :=
  Word n → Word n → Matrix (A × B) (A × B) ℂ

variable {n : ℕ} {I A B : Type}

/-- A decomposition into r products of local matrices. Zero terms are allowed. -/
def HasRank (M : Table n A B) (r : ℕ) : Prop :=
  ∃ (u : Word n → A → A → Fin r → ℂ) (v : Word n → B → B → Fin r → ℂ),
    ∀ x y i j k l, M x y (i,k) (j,l) = ∑ t, u x i j t * v y k l t

variable [Fintype I] [DecidableEq I]

/-- The mean of the square roots of the singular values. -/
def loss (M : Matrix I I ℂ) : ℝ :=
  (∑ i, Real.sqrt (singular M i)) / Fintype.card I

/-- The loss is averaged over independent uniform x and y. The same constants
work in every dimension and for every decomposition, including a shortest one. -/
def MatrixWalshBound : Prop :=
  ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (r : ℕ) (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      [Nonempty A] [Nonempty B] (M : Table n A B), HasRank M r →
      mean (fun x y => loss (M x y - (walsh x y : ℂ) • 1)) ≤ δ →
      c * Real.sqrt n ≤ Real.logb 2 (r : ℝ)

end
end QuantumCDS


