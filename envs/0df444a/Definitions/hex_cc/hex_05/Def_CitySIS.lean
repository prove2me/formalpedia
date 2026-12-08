-- Prove2me | Definitions.hex_cc.hex_05.Def_CitySIS
-- name    : CitySIS
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T22:29:34.540873+00:00
-- url     : https://prove2.me/theorems/cc0554c0-bffd-5d26-a258-67fddec060dc
-- title:
--   Ajtai's function, SIS and ISIS games, and the SIS commitment
-- statement:
--   The model shared by every statement of the mission. `prob` is the uniform counting probability on a finite type ($0$ on an empty type) and `sd` the statistical distance between the outputs of two samplers with uniform coins. Keys are matrices $A \in \mathbb{Z}_q^{n\times\iota}$ for a modulus $q \ge 1$ and a finite column set $\iota$. `ajtai A x` $= Ax \bmod q$ for $x\in\{0,1\}^\iota$. `IsSIS β A z`: $z \in \mathbb{Z}^\iota$ is nonzero, $\lVert z\rVert_\infty \le \beta$ and $Az \equiv 0 \pmod q$; `IsISIS β A u z`: $\lVert z\rVert_\infty\le\beta$ and $Az \equiv u \pmod q$. Adversaries are arbitrary functions with a finite coin set (no running-time bound). Games, all for uniform $A$: `advSIS`, `advISIS` (uniform target $u$), collision resistance `advCR` and one-wayness `advOW` of Ajtai's function, decision LWE `advLWE` (errors $\chi(\epsilon_j)$, $\epsilon_j$ uniform in a finite set), and binding `advBind` and hiding `advHide` of the commitment `com A μ ρ` $= A(\mu\Vert\rho)$. The fixed reductions `crRed`, `sisRed`, `owRed`, `isisRed`, `bindRed`, `lweRed` map an adversary for one game to an adversary for another.
-- source:
--   M. Ajtai, Generating hard instances of lattice problems, STOC 1996, https://doi.org/10.1145/237814.237838; O. Goldreich, S. Goldwasser, S. Halevi, Collision-free hashing from lattice problems, 1996, https://eprint.iacr.org/1996/009; D. Micciancio, O. Regev, Worst-case to average-case reductions based on Gaussian measures, SIAM J. Comput. 2007, https://doi.org/10.1137/S0097539705447360; C. Gentry, C. Peikert, V. Vaikuntanathan, Trapdoors for hard lattices and new cryptographic constructions, STOC 2008, https://eprint.iacr.org/2007/432; A. Kawachi, K. Tanaka, K. Xagawa, Concurrently secure identification schemes based on the worst-case hardness of lattice problems, ASIACRYPT 2008, https://doi.org/10.1007/978-3-540-89255-7_23; D. Micciancio, O. Regev, Lattice-based cryptography, in Post-Quantum Cryptography, Springer 2009, https://doi.org/10.1007/978-3-540-88702-7_5

import Mathlib

/-!
# Ajtai's hash function and the short integer solution problem

Parameters: a modulus `q ≥ 1` (not necessarily prime), a number of rows `n`, and a finite type
`ι` of columns (`m = |ι|`). Matrices are `A ∈ ℤ_q^{n × ι}`.

* `prob`: probability of an event under the uniform distribution on a finite type; `sd`:
  statistical distance between the output distributions of two samplers with uniform coins.
* `ajtai A x = A x mod q` for `x ∈ {0,1}^ι` (Ajtai's function).
* `IsSIS β A z`: `z ∈ ℤ^ι` is nonzero, `‖z‖∞ ≤ β` and `A z = 0 mod q`;
  `IsISIS β A u z`: `‖z‖∞ ≤ β` and `A z = u mod q`.
* Games (uniform `A`; adversaries are arbitrary functions with a finite coin set):
  `advSIS`, `advISIS`, collision resistance `advCR` and one-wayness `advOW` of Ajtai's function,
  decision LWE `advLWE`, and binding `advBind` / hiding `advHide` of the commitment
  `com A μ ρ = A (μ ‖ ρ)`.
* Fixed black-box reductions `crRed`, `sisRed`, `owRed`, `isisRed`, `bindRed`, `lweRed`.
-/

namespace CitySIS

open Matrix

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-- Statistical distance between the distributions of `X ω` and `Y ω'` for uniform coins
`ω : Ω` and `ω' : Ω'`. -/
noncomputable def sd {Ω Ω' α : Type*} [Fintype Ω] [Fintype Ω'] [Fintype α]
    (X : Ω → α) (Y : Ω' → α) : ℝ :=
  (1 / 2) * ∑ a, |prob (fun ω => X ω = a) - prob (fun ω => Y ω = a)|

/-- Matrices in `ℤ_q^{n × ι}`. -/
abbrev Mat (q n : ℕ) (ι : Type) := Matrix (Fin n) ι (ZMod q)

variable {q n : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A binary vector as a vector over `ℤ_q`. -/
def bvec (x : ι → Bool) : ι → ZMod q := fun j => if x j then 1 else 0

/-- A binary vector as an integer vector. -/
def bint (x : ι → Bool) : ι → ℤ := fun j => if x j then 1 else 0

/-- Reduction of an integer vector modulo `q`. -/
def zvec (z : ι → ℤ) : ι → ZMod q := fun j => (z j : ZMod q)

/-- Ajtai's function `f_A(x) = A x mod q` on `x ∈ {0,1}^ι`. -/
def ajtai (A : Mat q n ι) (x : ι → Bool) : Fin n → ZMod q := A *ᵥ bvec x

/-- `z` is a solution of `SIS_β` for `A`: a nonzero integer vector with `‖z‖∞ ≤ β` and
`A z = 0 mod q`. -/
def IsSIS (β : ℕ) (A : Mat q n ι) (z : ι → ℤ) : Prop :=
  z ≠ 0 ∧ (∀ j, |z j| ≤ (β : ℤ)) ∧ A *ᵥ zvec z = 0

/-- `z` is a solution of inhomogeneous `SIS_β` for `(A, u)`: `‖z‖∞ ≤ β` and `A z = u mod q`. -/
def IsISIS (β : ℕ) (A : Mat q n ι) (u : Fin n → ZMod q) (z : ι → ℤ) : Prop :=
  (∀ j, |z j| ≤ (β : ℤ)) ∧ A *ᵥ zvec z = u

/-! ## Adversaries and games -/

/-- An SIS solver: from coins and a matrix, an integer vector. -/
structure SISAdv (q n : ℕ) (ι : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  run : Ω → Mat q n ι → (ι → ℤ)

attribute [instance] SISAdv.fintypeΩ

/-- `SIS_β` advantage: the solver finds a solution for a uniform matrix. -/
noncomputable def advSIS (β : ℕ) (B : SISAdv q n ι) : ℝ :=
  prob (fun w : B.Ω × Mat q n ι => IsSIS β w.2 (B.run w.1 w.2))

/-- An inhomogeneous SIS solver: from coins, a matrix and a target, an integer vector. -/
structure ISISAdv (q n : ℕ) (ι : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  run : Ω → Mat q n ι → (Fin n → ZMod q) → (ι → ℤ)

attribute [instance] ISISAdv.fintypeΩ

/-- `ISIS_β` advantage: uniform matrix and uniform target. -/
noncomputable def advISIS (β : ℕ) (B : ISISAdv q n ι) : ℝ :=
  prob (fun w : B.Ω × Mat q n ι × (Fin n → ZMod q) =>
    IsISIS β w.2.1 w.2.2 (B.run w.1 w.2.1 w.2.2))

/-- A collision finder for Ajtai's function. -/
structure CRAdv (q n : ℕ) (ι : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  run : Ω → Mat q n ι → (ι → Bool) × (ι → Bool)

attribute [instance] CRAdv.fintypeΩ

/-- Collision-resistance advantage: two distinct binary inputs with the same image under
`f_A`, for a uniform `A`. -/
noncomputable def advCR (C : CRAdv q n ι) : ℝ :=
  prob (fun w : C.Ω × Mat q n ι =>
    (C.run w.1 w.2).1 ≠ (C.run w.1 w.2).2 ∧
      ajtai w.2 (C.run w.1 w.2).1 = ajtai w.2 (C.run w.1 w.2).2)

/-- An inverter for Ajtai's function. -/
structure OWAdv (q n : ℕ) (ι : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  run : Ω → Mat q n ι → (Fin n → ZMod q) → (ι → Bool)

attribute [instance] OWAdv.fintypeΩ

/-- One-wayness advantage: given `(A, f_A(x))` for uniform `A` and uniform `x ∈ {0,1}^ι`, the
inverter outputs some preimage of `f_A(x)`. -/
noncomputable def advOW (I : OWAdv q n ι) : ℝ :=
  prob (fun w : I.Ω × Mat q n ι × (ι → Bool) =>
    ajtai w.2.1 (I.run w.1 w.2.1 (ajtai w.2.1 w.2.2)) = ajtai w.2.1 w.2.2)

/-- A decision-LWE distinguisher on `(A, b)` with `b ∈ ℤ_q^ι`. -/
structure LWEAdv (q n : ℕ) (ι : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  run : Ω → Mat q n ι → (ι → ZMod q) → Bool

attribute [instance] LWEAdv.fintypeΩ

/-- Decision-LWE advantage for the error distribution `χ(e)`, `e` uniform in the finite type
`E`: `b = sᵀ A + e` with uniform `s ∈ ℤ_q^n` and independent errors, versus uniform `b`. -/
noncomputable def advLWE {E : Type} [Fintype E] (χ : E → ZMod q) (D : LWEAdv q n ι) : ℝ :=
  |prob (fun w : D.Ω × Mat q n ι × (Fin n → ZMod q) × (ι → E) =>
      D.run w.1 w.2.1 (w.2.2.1 ᵥ* w.2.1 + fun j => χ (w.2.2.2 j)) = true) -
    prob (fun w : D.Ω × Mat q n ι × (ι → ZMod q) => D.run w.1 w.2.1 w.2.2 = true)|

/-! ## The commitment scheme `Com_A(μ; ρ) = A (μ ‖ ρ)` -/

section Commitment

variable {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- Commitment to the message `μ ∈ {0,1}^ι₁` with randomness `ρ ∈ {0,1}^ι₂` under the key
`A = [A₁ | A₂]`: `A₁ μ + A₂ ρ`. -/
def com (A : Mat q n (ι₁ ⊕ ι₂)) (μ : ι₁ → Bool) (ρ : ι₂ → Bool) : Fin n → ZMod q :=
  ajtai A (Sum.elim μ ρ)

/-- A binding adversary: from coins and the key, two openings `(μ, ρ)` and `(μ', ρ')`. -/
structure BindAdv (q n : ℕ) (ι₁ ι₂ : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  run : Ω → Mat q n (ι₁ ⊕ ι₂) → ((ι₁ → Bool) × (ι₂ → Bool)) × ((ι₁ → Bool) × (ι₂ → Bool))

attribute [instance] BindAdv.fintypeΩ

/-- Binding advantage: openings of one commitment to two distinct messages. -/
noncomputable def advBind (C : BindAdv q n ι₁ ι₂) : ℝ :=
  prob (fun w : C.Ω × Mat q n (ι₁ ⊕ ι₂) =>
    (C.run w.1 w.2).1.1 ≠ (C.run w.1 w.2).2.1 ∧
      com w.2 (C.run w.1 w.2).1.1 (C.run w.1 w.2).1.2 =
        com w.2 (C.run w.1 w.2).2.1 (C.run w.1 w.2).2.2)

/-- A hiding adversary: sees the key, picks two messages, then guesses from a commitment. -/
structure HideAdv (q n : ℕ) (ι₁ ι₂ : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  choose : Ω → Mat q n (ι₁ ⊕ ι₂) → (ι₁ → Bool) × (ι₁ → Bool)
  guess : Ω → Mat q n (ι₁ ⊕ ι₂) → (Fin n → ZMod q) → Bool

attribute [instance] HideAdv.fintypeΩ

/-- Hiding advantage: uniform key and uniform commitment randomness `ρ ∈ {0,1}^ι₂`; the
commitment is to the first or to the second chosen message. -/
noncomputable def advHide (C : HideAdv q n ι₁ ι₂) : ℝ :=
  |prob (fun w : C.Ω × Mat q n (ι₁ ⊕ ι₂) × (ι₂ → Bool) =>
      C.guess w.1 w.2.1 (com w.2.1 (C.choose w.1 w.2.1).1 w.2.2) = true) -
    prob (fun w : C.Ω × Mat q n (ι₁ ⊕ ι₂) × (ι₂ → Bool) =>
      C.guess w.1 w.2.1 (com w.2.1 (C.choose w.1 w.2.1).2 w.2.2) = true)|

/-- Binding reduction: the two openings, concatenated, as a collision for `f_A`. -/
def bindRed (C : BindAdv q n ι₁ ι₂) : CRAdv q n (ι₁ ⊕ ι₂) where
  Ω := C.Ω
  run ω A :=
    (Sum.elim (C.run ω A).1.1 (C.run ω A).1.2, Sum.elim (C.run ω A).2.1 (C.run ω A).2.2)

end Commitment

/-! ## Reductions -/

/-- Collision finder to `SIS_1` solver: output `x - x'`. -/
def crRed (C : CRAdv q n ι) : SISAdv q n ι where
  Ω := C.Ω
  run ω A := bint (C.run ω A).1 - bint (C.run ω A).2

/-- `SIS_1` solver to collision finder: output the positive and the negative part of `z`. -/
def sisRed (B : SISAdv q n ι) : CRAdv q n ι where
  Ω := B.Ω
  run ω A := (fun j => decide (B.run ω A j = 1), fun j => decide (B.run ω A j = -1))

/-- Inverter to collision finder: sample `x`, invert `f_A(x)`, output `(x, x')`. -/
def owRed (I : OWAdv q n ι) : CRAdv q n ι where
  Ω := I.Ω × (ι → Bool)
  run w A := (w.2, I.run w.1 A (ajtai A w.2))

/-- `ISIS_β` solver to `SIS_{β+1}` solver: sample `x ∈ {0,1}^ι`, solve for the target `A x`,
output `x - z`. -/
def isisRed (B : ISISAdv q n ι) : SISAdv q n ι where
  Ω := B.Ω × (ι → Bool)
  run w A := bint w.2 - B.run w.1 A (ajtai A w.2)

open Classical in
/-- `SIS_β` solver to decision-LWE distinguisher: on `(A, b)`, run the solver on `A` and accept
iff its output `z` is an `SIS_β` solution and the centred representative of `⟨z, b⟩ mod q` has
absolute value at most `T`. -/
noncomputable def lweRed (β T : ℕ) (B : SISAdv q n ι) : LWEAdv q n ι where
  Ω := B.Ω
  run ω A b :=
    decide (IsSIS β A (B.run ω A) ∧ (zvec (B.run ω A) ⬝ᵥ b).valMinAbs.natAbs ≤ T)

end CitySIS


