-- Prove2me | Definitions.hex_6d.hex_b6.Def_CityOT
-- name    : CityOT
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-04T22:24:34.013752+00:00
-- url     : https://prove2.me/theorems/6db635f2-4095-5116-8f8d-013f05c2000d
-- title:
--   Oblivious transfer: EGL, Beaver precomputation, IKNP extension (models)
-- statement:
--   Semi-honest 1-out-of-2 oblivious transfer models over uniform finite probability spaces: trapdoor permutation families with a hardcore predicate and the Even–Goldreich–Lempel protocol (views, the hardcore game and the fixed reduction `eglRed`); Beaver's derandomization of a precomputed random OT over an abelian group; the IKNP OT extension with ideal base OTs and a tweakable hash $H:[m]\times\{0,1\}^k\to\{0,1\}^\ell$ (views, the receiver simulator, the correlation-robustness game and the fixed reduction `ikRed`); and the random-oracle model (oracle computations, query bounds, `advCRro`, `advIKNPro`, the reduction `ikRedRO`).
-- source:
--   Even–Goldreich–Lempel, CACM 28(6) 1985, https://doi.org/10.1145/3812.3818 (semi-honest version: Goldreich, Foundations of Cryptography Vol. 2, Construction 7.3.6); Beaver, Precomputing Oblivious Transfer, CRYPTO 1995, https://doi.org/10.1007/3-540-44750-4_8; Ishai–Kilian–Nissim–Petrank, Extending Oblivious Transfers Efficiently, CRYPTO 2003, https://doi.org/10.1007/978-3-540-45146-4_9

import Mathlib

/-!
# Oblivious transfer: EGL from trapdoor permutations, Beaver precomputation, IKNP extension

Semi-honest (honest-but-curious) 1-out-of-2 oblivious transfer. Privacy of each party is
stated about the *view* of the other party when it follows the protocol:

* **Receiver privacy**: the sender's view does not depend on the receiver's choice.
* **Sender privacy**: the receiver's view depends only on the message it chose.

All randomness is uniform over finite types. Perfect statements quantify over all
(unbounded) distinguishers. Computational statements relate the advantage of every
distinguisher `D` (exactly, in concrete form) to the advantage of an explicit reduction
defined in this file, before any scheme or distinguisher is chosen. There is no
running-time accounting; the reductions only run `D` and evaluate public algorithms.

Contents:
* `TDP`, the hardcore-bit game `advHC`, the Even–Goldreich–Lempel protocol (`egl*`) and its
  reduction `eglRed`.
* Beaver's derandomization of a precomputed random OT (`beaver*`).
* The IKNP extension of `k` base OTs to `m` OTs on `ℓ`-bit strings in the ideal base-OT
  model (`iknp*`), with a tweakable hash `H : Fin m → {0,1}^k → {0,1}^ℓ`; the
  correlation-robustness game `advCR`, the reduction `ikRed`, and the random-oracle versions
  (`OComp`, `advCRro`, `advIKNPro`, `ikRedRO`).
-/

namespace CityOT

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-- An `n`-bit string. -/
abbrev Bits (n : ℕ) := Fin n → Bool

/-- Bitwise XOR. -/
def bxor {n : ℕ} (a b : Bits n) : Bits n := fun i => xor (a i) (b i)

/-- The string `s` if `c = true`, else the all-zero string. -/
def bmask {n : ℕ} (c : Bool) (s : Bits n) : Bits n := fun i => c && s i

/-- A randomized distinguisher with finite nonempty coins `Ω` for inputs of type `I`. -/
structure Dist (I : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  run : Ω → I → Bool

attribute [instance] Dist.fintypeΩ Dist.nonemptyΩ

/-! ## Even–Goldreich–Lempel OT from a trapdoor permutation -/

/-- A trapdoor permutation family on a finite domain `X` with a hardcore predicate.
Key generation with coins `g` outputs a public key `key g` and a trapdoor `td g`;
`f k` is the forward map, `inv t` the inverse with trapdoor `t`, `h k` the predicate.
The EGL receiver samples a uniform element of `X` directly, so the domain is assumed
obliviously samplable (as for "enhanced" trapdoor permutations). -/
structure TDP (X : Type) where
  G : Type
  [fintypeG : Fintype G]
  [nonemptyG : Nonempty G]
  K : Type
  T : Type
  key : G → K
  td : G → T
  f : K → X → X
  inv : T → X → X
  h : K → X → Bool

attribute [instance] TDP.fintypeG TDP.nonemptyG

namespace TDP

variable {X : Type} (P : TDP X)

/-- Correct inversion: `inv (td g) (f (key g) x) = x`. (On a finite domain this forces
`f (key g)` to be a permutation for every key-generation coin `g`.) -/
def Correct : Prop := ∀ (g : P.G) (x : X), P.inv (P.td g) (P.f (P.key g) x) = x

end TDP

/-- A hardcore-bit adversary: given a public key and `y`, guesses a bit. -/
abbrev HCAdv (X K : Type) := Dist (K × X)

/-- Hardcore advantage: `|Pr[B(k, f_k(w)) = h_k(w)] - 1/2|` for `k` from key generation
and uniform `w`. -/
noncomputable def advHC {X : Type} [Fintype X] (P : TDP X) (B : HCAdv X P.K) : ℝ :=
  |prob (fun u : B.Ω × P.G × X =>
      B.run u.1 (P.key u.2.1, P.f (P.key u.2.1) u.2.2) = P.h (P.key u.2.1) u.2.2) - 1 / 2|

/-- The EGL protocol for bit OT. The sender, with bits `(b₀, b₁)`, samples key-generation
coins `g` and sends `k = key g`. The receiver, with choice `σ`, samples `x, y' ∈ X` and sends
`(y₀, y₁)` with `y_σ = f_k(x)` and `y_{1-σ} = y'`. -/
def eglMsg {X : Type} (P : TDP X) (σ : Bool) (g : P.G) (x y' : X) : X × X :=
  if σ then (y', P.f (P.key g) x) else (P.f (P.key g) x, y')

/-- The sender's reply `(c₀, c₁)` with `c_i = b_i ⊕ h_k(f_k⁻¹(y_i))`. -/
def eglReply {X : Type} (P : TDP X) (b₀ b₁ : Bool) (g : P.G) (y : X × X) : Bool × Bool :=
  (xor b₀ (P.h (P.key g) (P.inv (P.td g) y.1)), xor b₁ (P.h (P.key g) (P.inv (P.td g) y.2)))

/-- The receiver's output `c_σ ⊕ h_k(x)`. -/
def eglOut {X : Type} (P : TDP X) (σ b₀ b₁ : Bool) (g : P.G) (x y' : X) : Bool :=
  let c := eglReply P b₀ b₁ g (eglMsg P σ g x y')
  xor (if σ then c.2 else c.1) (P.h (P.key g) x)

/-- The sender's view (beyond its inputs): its key-generation coins (hence key and
trapdoor) and the receiver's message. -/
def eglSView {X : Type} (P : TDP X) (σ : Bool) (g : P.G) (x y' : X) : P.G × (X × X) :=
  (g, eglMsg P σ g x y')

/-- The receiver's view (beyond its input `σ`): the public key, its coins `(x, y')` and the
sender's reply. Here `b` is the chosen bit `b_σ` and `b'` is the other bit `b_{1-σ}`. -/
def eglRView {X : Type} (P : TDP X) (σ b b' : Bool) (g : P.G) (x y' : X) :
    P.K × X × X × Bool × Bool :=
  (P.key g, x, y',
    if σ then eglReply P b' b g (eglMsg P σ g x y') else eglReply P b b' g (eglMsg P σ g x y'))

/-- Sender-privacy advantage of `D` against the EGL protocol for choice `σ` and chosen bit
`b`: how well `D` tells whether the other bit is `false` or `true` from the receiver's view. -/
noncomputable def advEGL {X : Type} [Fintype X] (P : TDP X) (σ b : Bool)
    (D : Dist (P.K × X × X × Bool × Bool)) : ℝ :=
  |prob (fun u : D.Ω × P.G × X × X => D.run u.1 (eglRView P σ b false u.2.1 u.2.2.1 u.2.2.2) = true) -
    prob (fun u : D.Ω × P.G × X × X => D.run u.1 (eglRView P σ b true u.2.1 u.2.2.1 u.2.2.2) = true)|

/-- **EGL reduction** to the hardcore bit. Coins: `D`'s coins, `x ∈ X` and a bit `c`. On
`(k, y)` it builds the view with `y_σ = f_k(x)`, `y_{1-σ} = y`, `c_σ = b ⊕ h_k(x)` and
`c_{1-σ} = c`, runs `D` to get a guess `β` for the other bit, and outputs `c ⊕ β`. -/
def eglRed {X : Type} [Fintype X] [Nonempty X] (P : TDP X) (σ b : Bool) (D : Dist (P.K × X × X × Bool × Bool)) :
    HCAdv X P.K where
  Ω := D.Ω × X × Bool
  run w z :=
    let cσ := xor b (P.h z.1 w.2.1)
    xor w.2.2 (D.run w.1 (z.1, w.2.1, z.2, if σ then (w.2.2, cσ) else (cσ, w.2.2)))

/-! ## Beaver's OT precomputation

Offline, a random OT gives the sender uniform `(r₀, r₁) ∈ M²` and the receiver a uniform bit
`c` together with `r_c`. Online, the receiver with choice `σ` sends `e = σ ⊕ c`; the sender
with `(m₀, m₁)` sends `z_j = m_j + r_{j ⊕ e}`; the receiver outputs `z_σ - r_c`. -/

section Beaver

variable {M : Type} [AddCommGroup M]

/-- Pick `r₀` or `r₁` by a bit. -/
def pick {α : Type} (r : α × α) (b : Bool) : α := if b then r.2 else r.1

/-- The receiver's online message `e = σ ⊕ c`. -/
def beaverE (σ c : Bool) : Bool := xor σ c

/-- The sender's online message `(z₀, z₁)` with `z_j = m_j + r_{j ⊕ e}`. -/
def beaverZ (m r : M × M) (e : Bool) : M × M :=
  (m.1 + pick r (xor false e), m.2 + pick r (xor true e))

/-- The receiver's output `z_σ - r_c`. -/
def beaverOut (σ c : Bool) (m r : M × M) : M :=
  pick (beaverZ m r (beaverE σ c)) σ - pick r c

/-- The sender's view (beyond its inputs): its random-OT output `(r₀, r₁)` and `e`. -/
def beaverSView (σ c : Bool) (r : M × M) : (M × M) × Bool := (r, beaverE σ c)

/-- The receiver's view (beyond its input): `c`, `r_c` and `(z₀, z₁)`. -/
def beaverRView (σ c : Bool) (m r : M × M) : Bool × M × (M × M) :=
  (c, pick r c, beaverZ m r (beaverE σ c))

end Beaver

/-! ## IKNP OT extension (semi-honest, ideal base OTs)

The sender holds `m` pairs `x j b ∈ {0,1}^ℓ`; the receiver holds choices `r ∈ {0,1}^m`.
The receiver samples a uniform `m × k` bit matrix `T` (rows `T j`); the sender samples
`s ∈ {0,1}^k`. In `k` base OTs with roles reversed, the sender with choice `s_i` receives
column `i` of `T` (if `s_i = 0`) or of `T ⊕ r·1ᵀ` (if `s_i = 1`), i.e. it learns the matrix
`Q` with rows `q_j = t_j ⊕ (r_j · s)`. The sender sends
`y j b = x j b ⊕ H j (q_j ⊕ (b · s))`; the receiver outputs `y j r_j ⊕ H j t_j`. -/

section IKNP

variable {k m ℓ : ℕ}

/-- Row `j` of the sender's base-OT output `Q`: `q_j = t_j ⊕ (r_j · s)`. -/
def iknpQ (r : Fin m → Bool) (T : Fin m → Bits k) (s : Bits k) : Fin m → Bits k :=
  fun j => bxor (T j) (bmask (r j) s)

/-- The sender's message `y j b = x j b ⊕ H j (q_j ⊕ (b · s))`. -/
def iknpY (H : Fin m → Bits k → Bits ℓ) (x : Fin m → Bool → Bits ℓ) (r : Fin m → Bool)
    (T : Fin m → Bits k) (s : Bits k) : Fin m → Bool → Bits ℓ :=
  fun j b => bxor (x j b) (H j (bxor (iknpQ r T s j) (bmask b s)))

/-- The receiver's output `z_j = y j r_j ⊕ H j t_j`. -/
def iknpOut (H : Fin m → Bits k → Bits ℓ) (x : Fin m → Bool → Bits ℓ) (r : Fin m → Bool)
    (T : Fin m → Bits k) (s : Bits k) : Fin m → Bits ℓ :=
  fun j => bxor (iknpY H x r T s j (r j)) (H j (T j))

/-- The sender's view (beyond its inputs): `s` and the base-OT outputs `Q`. -/
def iknpSView (r : Fin m → Bool) (T : Fin m → Bits k) (s : Bits k) :
    Bits k × (Fin m → Bits k) :=
  (s, iknpQ r T s)

/-- The receiver's view (beyond its input `r`): its matrix `T` and the sender's message. -/
def iknpRView (H : Fin m → Bits k → Bits ℓ) (x : Fin m → Bool → Bits ℓ) (r : Fin m → Bool)
    (T : Fin m → Bits k) (s : Bits k) : (Fin m → Bits k) × (Fin m → Bool → Bits ℓ) :=
  (T, iknpY H x r T s)

/-- The receiver simulator, given `r` and the chosen messages `xr j = x j r_j`. Coins: `T`
and `U`. It outputs `T` and `y` with `y j r_j = xr j ⊕ H j (T j)` and `y j (¬r_j) = U j`. -/
def iknpSim (H : Fin m → Bits k → Bits ℓ) (r : Fin m → Bool) (xr : Fin m → Bits ℓ)
    (T : Fin m → Bits k) (U : Fin m → Bits ℓ) : (Fin m → Bits k) × (Fin m → Bool → Bits ℓ) :=
  (T, fun j b => if b = r j then bxor (xr j) (H j (T j)) else U j)

/-- Receiver-view simulation advantage: real view (coins `T`, `s`) versus simulated view
(coins `T`, `U`) given only `r` and the chosen messages. -/
noncomputable def advIKNP (H : Fin m → Bits k → Bits ℓ) (x : Fin m → Bool → Bits ℓ)
    (r : Fin m → Bool) (D : Dist ((Fin m → Bits k) × (Fin m → Bool → Bits ℓ))) : ℝ :=
  |prob (fun u : D.Ω × (Fin m → Bits k) × Bits k =>
      D.run u.1 (iknpRView H x r u.2.1 u.2.2) = true) -
    prob (fun u : D.Ω × (Fin m → Bits k) × (Fin m → Bits ℓ) =>
      D.run u.1 (iknpSim H r (fun j => x j (r j)) u.2.1 u.2.2) = true)|

/-- Correlation-robustness advantage of `A` against `H`: `(t, (H j (t_j ⊕ s))_j)` for
uniform `t ∈ ({0,1}^k)^m`, `s ∈ {0,1}^k` versus `(t, u)` for uniform `u ∈ ({0,1}^ℓ)^m`. -/
noncomputable def advCR (H : Fin m → Bits k → Bits ℓ)
    (A : Dist ((Fin m → Bits k) × (Fin m → Bits ℓ))) : ℝ :=
  |prob (fun w : A.Ω × (Fin m → Bits k) × Bits k =>
      A.run w.1 (w.2.1, fun j => H j (bxor (w.2.1 j) w.2.2)) = true) -
    prob (fun w : A.Ω × (Fin m → Bits k) × (Fin m → Bits ℓ) => A.run w.1 (w.2.1, w.2.2) = true)|

/-- **IKNP reduction** to correlation robustness. On `(t, u)` it runs `D` on `T = t` and
`y j r_j = x j r_j ⊕ H j (t j)`, `y j (¬r_j) = x j (¬r_j) ⊕ u j`. -/
def ikRed (H : Fin m → Bits k → Bits ℓ) (x : Fin m → Bool → Bits ℓ) (r : Fin m → Bool)
    (D : Dist ((Fin m → Bits k) × (Fin m → Bool → Bits ℓ))) :
    Dist ((Fin m → Bits k) × (Fin m → Bits ℓ)) where
  Ω := D.Ω
  run ω z := D.run ω (z.1, fun j b =>
    if b = r j then bxor (x j b) (H j (z.1 j)) else bxor (x j b) (z.2 j))

/-! ### Random-oracle model -/

/-- A computation making adaptive queries in `Q` to an oracle with answers in `R`. -/
inductive OComp (Q R α : Type) : Type
  | ret : α → OComp Q R α
  | query : Q → (R → OComp Q R α) → OComp Q R α

namespace OComp

variable {Q R α : Type}

/-- Run against a fixed function oracle `O`. -/
def run (O : Q → R) : OComp Q R α → α
  | .ret a => a
  | .query q c => run O (c (O q))

/-- The list of queries made when run against `O`, in order. -/
def queries (O : Q → R) : OComp Q R α → List Q
  | .ret _ => []
  | .query q c => q :: queries O (c (O q))

end OComp

/-- An oracle distinguisher with finite nonempty coins, input `I`, and queries to an oracle
`Q → R`. Query budgets are imposed separately by `ODist.Bounded`. -/
structure ODist (Q R I : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  comp : Ω → I → OComp Q R Bool

attribute [instance] ODist.fintypeΩ ODist.nonemptyΩ

/-- At most `q` oracle queries (counted with repetition) on every run: for every coin value,
input and oracle function. -/
def ODist.Bounded {Q R I : Type} (A : ODist Q R I) (q : ℕ) : Prop :=
  ∀ (ω : A.Ω) (i : I) (O : Q → R), ((A.comp ω i).queries O).length ≤ q

/-- The random oracle's type: a tweakable function `Fin m → {0,1}^k → {0,1}^ℓ`, queried at
`(j, z)`. -/
abbrev RO (k m ℓ : ℕ) := Fin m → Bits k → Bits ℓ

/-- Correlation-robustness advantage in the random-oracle model: `H` is a uniform random
function, also available to `A` as an oracle. -/
noncomputable def advCRro
    (A : ODist (Fin m × Bits k) (Bits ℓ) ((Fin m → Bits k) × (Fin m → Bits ℓ))) : ℝ :=
  |prob (fun w : A.Ω × RO k m ℓ × (Fin m → Bits k) × Bits k =>
      (A.comp w.1 (w.2.2.1, fun j => w.2.1 j (bxor (w.2.2.1 j) w.2.2.2))).run
        (fun p => w.2.1 p.1 p.2) = true) -
    prob (fun w : A.Ω × RO k m ℓ × (Fin m → Bits k) × (Fin m → Bits ℓ) =>
      (A.comp w.1 (w.2.2.1, w.2.2.2)).run (fun p => w.2.1 p.1 p.2) = true)|

/-- IKNP receiver-view simulation advantage in the random-oracle model: the protocol and the
simulator use a uniform random `H`, to which `D` also has oracle access. -/
noncomputable def advIKNPro (x : Fin m → Bool → Bits ℓ) (r : Fin m → Bool)
    (D : ODist (Fin m × Bits k) (Bits ℓ) ((Fin m → Bits k) × (Fin m → Bool → Bits ℓ))) : ℝ :=
  |prob (fun u : D.Ω × RO k m ℓ × (Fin m → Bits k) × Bits k =>
      (D.comp u.1 (iknpRView u.2.1 x r u.2.2.1 u.2.2.2)).run (fun p => u.2.1 p.1 p.2) = true) -
    prob (fun u : D.Ω × RO k m ℓ × (Fin m → Bits k) × (Fin m → Bits ℓ) =>
      (D.comp u.1 (iknpSim u.2.1 r (fun j => x j (r j)) u.2.2.1 u.2.2.2)).run
        (fun p => u.2.1 p.1 p.2) = true)|

/-- Make the queries `qs 0, …, qs (n-1)` in order, then continue with the answers. -/
def queryAll {Q R α : Type} : (n : ℕ) → (Fin n → Q) → ((Fin n → R) → OComp Q R α) → OComp Q R α
  | 0, _, c => c Fin.elim0
  | n + 1, qs, c =>
      .query (qs 0) (fun a => queryAll n (fun i => qs i.succ) (fun as => c (Fin.cons a as)))

/-- **IKNP reduction in the random-oracle model.** On `(t, u)` it queries `H j (t j)` for every
`j`, builds the view as `ikRed` does, and runs `D` with the same oracle. -/
def ikRedRO (x : Fin m → Bool → Bits ℓ) (r : Fin m → Bool)
    (D : ODist (Fin m × Bits k) (Bits ℓ) ((Fin m → Bits k) × (Fin m → Bool → Bits ℓ))) :
    ODist (Fin m × Bits k) (Bits ℓ) ((Fin m → Bits k) × (Fin m → Bits ℓ)) where
  Ω := D.Ω
  comp ω z := queryAll m (fun j => (j, z.1 j)) (fun a => D.comp ω (z.1, fun j b =>
    if b = r j then bxor (x j b) (a j) else bxor (x j b) (z.2 j)))

end IKNP

end CityOT


