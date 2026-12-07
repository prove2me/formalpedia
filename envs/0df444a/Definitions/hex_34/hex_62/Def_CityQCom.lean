-- Prove2me | Definitions.hex_34.hex_62.Def_CityQCom
-- name    : CityQCom
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T20:19:46.969943+00:00
-- url     : https://prove2.me/theorems/3462b9ca-e170-5f9a-b3d4-970c0f6f5d00
-- title:
--   Quantum bit commitments in canonical form: hiding, honest/sum binding, flavor conversion
-- statement:
--   Finite-dimensional model of **quantum bit commitments in canonical form** (Yan, ASIACRYPT 2022). Registers are finite types, vectors are functions to $\mathbb{C}$, operators are matrices, and product types are tensor products.
--
--   - A canonical commitment is a pair of states $\psi_0,\psi_1$ on $C\otimes R$. The sender commits to $b$ by sending $C$ of $\psi_b$, and opens by sending $R$; the receiver projects onto $\psi_b$. Write $\rho_b=\operatorname{tr}_R|\psi_b\rangle\langle\psi_b|$.
--   - **Hiding advantage** of an effect $0\le E\le1$ on $C$: $|\operatorname{tr}(E\rho_0)-\operatorname{tr}(E\rho_1)|$.
--   - **Honest binding.** An attack is an auxiliary state $\tau$ on $Z$ and a unitary $U$ on $R\otimes Z$. Its advantage is $\|(|\psi_1\rangle\langle\psi_1|\otimes1_Z)(1_C\otimes U)|\psi_0\rangle|\tau\rangle\|^2$, and `restoreAmp` is the auxiliary-restoring amplitude $\langle\psi_1\otimes\tau|(1_C\otimes U)|\psi_0\otimes\tau\rangle$.
--   - **Sum binding.** An attack prepares $\phi$ on $C\otimes R\otimes Z$ and opens $b$ by applying $U_b$ to $R\otimes Z$; `openProb` is the acceptance probability of opening $b$.
--   - **Flavor conversion** (Hhan–Morimae–Yamakawa, EUROCRYPT 2023): `flip S` has commitment register $\mathbb{C}^2\otimes R$, reveal register $C$, and states $(|0\rangle|\psi_0\rangle+(-1)^b|1\rangle|\psi_1\rangle)/\sqrt2$.
--   - **Fixed reductions:**
--     - `bindOfDist`: the binding attack $X_q(1-2W^\dagger PW)$ with auxiliary state $|0\rangle|\tau\rangle$, built from a distinguisher given as a unitary circuit $(\tau,W,P)$.
--     - `hadEffect`: the Hadamard test $\langle\tau|(2+\omega U+\bar\omega U^\dagger)/4|\tau\rangle$ of a binding attack.
--     - `honestOfSum`: the honest-binding attack $(\tilde\tau,U_1U_0^\dagger)$ derived from a sum-binding attack.
-- source:
--   Yan, General Properties of Quantum Bit Commitments, ASIACRYPT 2022, https://eprint.iacr.org/2020/1488 (canonical form, honest/sum binding); Hhan–Morimae–Yamakawa, EUROCRYPT 2023, https://eprint.iacr.org/2022/1375 (flavor conversion); Brakerski–Canetti–Qian, ITCS 2023, https://eprint.iacr.org/2022/1181 (EFI)

import Mathlib

/-!
# Quantum bit commitments in canonical form

Finite-dimensional model. Every register is a finite type `X`; a vector is a function
`X → ℂ`, an operator is a `Matrix X X ℂ`. A pair of registers is the product type, so
`C × R` is the tensor product `C ⊗ R`.

* A quantum bit commitment in **canonical form** (Yan, ASIACRYPT 2022) is a pair of pure states
  `ψ 0, ψ 1` on `C ⊗ R`. To commit to `b` the sender prepares `ψ b` and sends the commitment
  register `C`; to open, the sender sends the reveal register `R` and the receiver projects
  `C ⊗ R` onto `ψ b`.
* **Hiding.** A distinguisher is an effect `E` (`0 ≤ E ≤ 1`) on `C`; its advantage is
  `|tr(E ρ₀) − tr(E ρ₁)|`, where `ρ_b = tr_R |ψ_b⟩⟨ψ_b|`.
* **Honest binding.** A binding attack is an auxiliary register `Z` in a state `τ` and a
  unitary `U` on `R ⊗ Z`. Its advantage is the probability that, after an honest commitment to
  `0`, applying `U` makes the receiver's opening of `1` accept:
  `‖(|ψ₁⟩⟨ψ₁| ⊗ 1_Z)(1_C ⊗ U)(|ψ₀⟩ ⊗ |τ⟩)‖²`.
  `restoreAmp` is the amplitude `⟨ψ₁ ⊗ τ|(1_C ⊗ U)|ψ₀ ⊗ τ⟩` of opening `1` *and* returning the
  auxiliary register to `τ`.
* **Sum binding.** A sum-binding attack prepares any state `ϕ` on `C ⊗ R ⊗ Z`, sends `C`, and
  later applies `U_b` to `R ⊗ Z` to open `b`; `openProb A b` is the probability that the
  opening of `b` is accepted.
* **Flavor conversion** (Hhan–Morimae–Yamakawa, EUROCRYPT 2023; Yan 2022): `flip S` has
  commitment register `Bool ⊗ R`, reveal register `C`, and states
  `(|0⟩|ψ₀⟩ + (−1)^b |1⟩|ψ₁⟩)/√2`.

Fixed reductions:
* `bindOfDist D` turns a distinguisher `D` for `flip S`, given as a unitary circuit
  `(Z, τ, W, P)` (prepare `τ`, apply `W`, measure the projector `P`), into the binding attack
  "apply `X_q (1 − 2 W†PW)`" on `R ⊗ (Bool ⊗ Z)` with auxiliary state `|0⟩|τ⟩`.
* `hadEffect A ω` is the Hadamard test of the binding attack `A` (phase `ω`): the effect
  `⟨τ|(2 + ωU + ω̄U†)/4|τ⟩` on `C`.
* `honestOfSum S A` turns a sum-binding attack into the honest-binding attack
  `(Z, τ̃, U₁U₀†)`, where `τ̃` is the normalised auxiliary state left on `Z` when `U₀ϕ` is
  projected onto `ψ₀`.

Restricting distinguishers to unitary circuits `(Z, τ, W, P)` loses no generality: every effect
arises this way (Naimark dilation).

`Bool` plays the role of a qubit and of the committed bit (`false = 0`, `true = 1`).
-/

namespace CityQCom

open scoped BigOperators Matrix ComplexOrder

/-- Inner product `⟨u|v⟩ = ∑ᵢ conj(uᵢ) vᵢ`. -/
def ip {ι : Type*} [Fintype ι] (u v : ι → ℂ) : ℂ := ∑ i, star (u i) * v i

/-- `u` is a unit vector (a pure state). -/
def IsUnitVec {ι : Type*} [Fintype ι] (u : ι → ℂ) : Prop := ip u u = 1

/-- An effect: `0 ≤ E ≤ 1`. -/
def IsEffect {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℂ) : Prop :=
  E.PosSemidef ∧ (1 - E).PosSemidef

/-- A unitary operator. -/
def IsUnitaryOp {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup ι ℂ

/-- An orthogonal projector. -/
def IsProjector {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P

/-! ## Commitments, hiding and binding -/

/-- A quantum bit commitment in canonical form: commitment register `C`, reveal register `R`,
and the state `ψ b` prepared to commit to `b`. -/
structure Commitment (C R : Type) where
  ψ : Bool → C × R → ℂ

/-- Both commitment states are unit vectors. -/
def Commitment.IsValid {C R : Type} [Fintype C] [Fintype R] (S : Commitment C R) : Prop :=
  ∀ b, IsUnitVec (S.ψ b)

/-- The receiver's state `ρ_b = tr_R |ψ_b⟩⟨ψ_b|` on the commitment register. -/
noncomputable def Commitment.rho {C R : Type} [Fintype R] (S : Commitment C R) (b : Bool) :
    Matrix C C ℂ :=
  fun c c' => ∑ r, S.ψ b (c, r) * star (S.ψ b (c', r))

/-- Hiding advantage of the distinguisher `E` (an effect on `C`): `|tr(Eρ₀) − tr(Eρ₁)|`. -/
noncomputable def hideAdv {C R : Type} [Fintype C] [Fintype R] (S : Commitment C R)
    (E : Matrix C C ℂ) : ℝ :=
  ‖(E * S.rho false).trace - (E * S.rho true).trace‖

/-- An honest-binding attack against reveal register `R`: auxiliary register `Z` in state `τ`
and a unitary `U` on `R ⊗ Z`. -/
structure BindAttack (R : Type) where
  Z : Type
  [fintypeZ : Fintype Z]
  [decEqZ : DecidableEq Z]
  τ : Z → ℂ
  U : Matrix (R × Z) (R × Z) ℂ

attribute [instance] BindAttack.fintypeZ BindAttack.decEqZ

/-- `τ` is a unit vector and `U` is unitary. -/
def BindAttack.IsValid {R : Type} [Fintype R] [DecidableEq R] (A : BindAttack R) : Prop :=
  IsUnitVec A.τ ∧ IsUnitaryOp A.U

/-- `(1_C ⊗ U)(|ψ⟩ ⊗ |τ⟩)` on `C ⊗ (R ⊗ Z)`. -/
noncomputable def attackState {C R : Type} [Fintype R] (A : BindAttack R) (ψ : C × R → ℂ) :
    C × (R × A.Z) → ℂ :=
  fun p => ∑ q : R × A.Z, A.U p.2 q * (ψ (p.1, q.1) * A.τ q.2)

/-- `(⟨ψ₁| ⊗ 1_Z)(1_C ⊗ U)(|ψ₀⟩ ⊗ |τ⟩)`, a vector on `Z`. -/
noncomputable def bindVec {C R : Type} [Fintype C] [Fintype R] (S : Commitment C R)
    (A : BindAttack R) : A.Z → ℂ :=
  fun z => ∑ c, ∑ r, star (S.ψ true (c, r)) * attackState A (S.ψ false) (c, (r, z))

/-- Honest-binding advantage: `‖(|ψ₁⟩⟨ψ₁| ⊗ 1_Z)(1_C ⊗ U)(|ψ₀⟩ ⊗ |τ⟩)‖²`. -/
noncomputable def bindAdv {C R : Type} [Fintype C] [Fintype R] (S : Commitment C R)
    (A : BindAttack R) : ℝ :=
  ∑ z, Complex.normSq (bindVec S A z)

/-- Auxiliary-restoring binding amplitude `⟨ψ₁ ⊗ τ|(1_C ⊗ U)|ψ₀ ⊗ τ⟩`. -/
noncomputable def restoreAmp {C R : Type} [Fintype C] [Fintype R] (S : Commitment C R)
    (A : BindAttack R) : ℂ :=
  ∑ z, star (A.τ z) * bindVec S A z

/-! ## Flavor conversion -/

/-- The converted commitment: commitment register `Bool ⊗ R`, reveal register `C`, and
`ψ'_b = (|0⟩|ψ₀⟩ + (−1)^b |1⟩|ψ₁⟩)/√2` (registers reordered as `(Bool ⊗ R) ⊗ C`). -/
noncomputable def flip {C R : Type} (S : Commitment C R) : Commitment (Bool × R) C where
  ψ b p :=
    if p.1.1 then (if b then -1 else 1) * S.ψ true (p.2, p.1.2) / (Real.sqrt 2 : ℂ)
    else S.ψ false (p.2, p.1.2) / (Real.sqrt 2 : ℂ)

/-- A distinguisher on register `X` given as a unitary circuit: prepare `τ` on `Z`, apply the
unitary `W` to `X ⊗ Z`, and accept iff the projector `P` succeeds. -/
structure UDist (X : Type) where
  Z : Type
  [fintypeZ : Fintype Z]
  [decEqZ : DecidableEq Z]
  τ : Z → ℂ
  W : Matrix (X × Z) (X × Z) ℂ
  P : Matrix (X × Z) (X × Z) ℂ

attribute [instance] UDist.fintypeZ UDist.decEqZ

/-- `τ` is a unit vector, `W` is unitary and `P` is a projector. -/
def UDist.IsValid {X : Type} [Fintype X] [DecidableEq X] (D : UDist X) : Prop :=
  IsUnitVec D.τ ∧ IsUnitaryOp D.W ∧ IsProjector D.P

/-- The effect implemented by `D`: `E = (1_X ⊗ ⟨τ|) W† P W (1_X ⊗ |τ⟩)`. -/
noncomputable def UDist.effect {X : Type} [Fintype X] (D : UDist X) : Matrix X X ℂ :=
  fun x x' => ∑ z, ∑ z', star (D.τ z) * (D.Wᴴ * D.P * D.W) (x, z) (x', z') * D.τ z'

/-- Fixed reduction (binding of `S` ⇒ hiding of `flip S`): from a distinguisher `D` on
`Bool ⊗ R`, the binding attack on `R` with auxiliary register `Bool ⊗ Z` in state `|0⟩|τ⟩`
and unitary `X_q (1 − 2 W†PW)` (`X_q` flips the `Bool` qubit). -/
noncomputable def bindOfDist {R : Type} [Fintype R] [DecidableEq R] (D : UDist (Bool × R)) :
    BindAttack R where
  Z := Bool × D.Z
  τ qz := if qz.1 then 0 else D.τ qz.2
  U a a' := ((1 : Matrix ((Bool × R) × D.Z) ((Bool × R) × D.Z) ℂ) - (2 : ℂ) • (D.Wᴴ * D.P * D.W))
      ((!a.2.1, a.1), a.2.2) ((a'.2.1, a'.1), a'.2.2)

/-- Fixed reduction (hiding of `S` ⇒ binding of `flip S`): the Hadamard test, with phase `ω`,
of a binding attack `A` on the reveal register `C` of `flip S`. It is the effect
`(1_C ⊗ ⟨τ|) (2 + ωU + ω̄U†)/4 (1_C ⊗ |τ⟩)` on `C`, i.e. the probability that a control
qubit prepared in `|+⟩`, used to apply `U` (with phase `ω`) to `C ⊗ Z`, is measured as `|+⟩`. -/
noncomputable def hadEffect {C : Type} [Fintype C] [DecidableEq C] (A : BindAttack C) (ω : ℂ) :
    Matrix C C ℂ :=
  fun x x' => ∑ z, ∑ z', star (A.τ z) *
    (((1 : ℂ) / 4) • ((2 : ℂ) • (1 : Matrix (C × A.Z) (C × A.Z) ℂ) + ω • A.U + star ω • A.Uᴴ))
      (x, z) (x', z') * A.τ z'

/-! ## Sum binding -/

/-- A sum-binding attack: prepare `ϕ` on `C ⊗ (R ⊗ Z)`, send `C`; to open `b`, apply `U b` to
`R ⊗ Z` and send `R`. -/
structure SumAttack (C R : Type) where
  Z : Type
  [fintypeZ : Fintype Z]
  [decEqZ : DecidableEq Z]
  ϕ : C × (R × Z) → ℂ
  U : Bool → Matrix (R × Z) (R × Z) ℂ

attribute [instance] SumAttack.fintypeZ SumAttack.decEqZ

/-- `ϕ` is a unit vector and both opening unitaries are unitary. -/
def SumAttack.IsValid {C R : Type} [Fintype C] [Fintype R] [DecidableEq R] (A : SumAttack C R) :
    Prop :=
  IsUnitVec A.ϕ ∧ ∀ b, IsUnitaryOp (A.U b)

/-- `(1_C ⊗ U)ϕ`. -/
noncomputable def applyR {C R Z : Type} [Fintype R] [Fintype Z] (U : Matrix (R × Z) (R × Z) ℂ)
    (ϕ : C × (R × Z) → ℂ) : C × (R × Z) → ℂ :=
  fun p => ∑ q : R × Z, U p.2 q * ϕ (p.1, q)

/-- `(⟨ψ| ⊗ 1_Z) v`, a vector on `Z`. -/
noncomputable def projAux {C R Z : Type} [Fintype C] [Fintype R] (ψ : C × R → ℂ)
    (v : C × (R × Z) → ℂ) : Z → ℂ :=
  fun z => ∑ c, ∑ r, star (ψ (c, r)) * v (c, (r, z))

/-- Probability that the attack's opening of `b` is accepted:
`‖(|ψ_b⟩⟨ψ_b| ⊗ 1_Z)(1_C ⊗ U_b)ϕ‖²`. -/
noncomputable def openProb {C R : Type} [Fintype C] [Fintype R] (S : Commitment C R)
    (A : SumAttack C R) (b : Bool) : ℝ :=
  ∑ z, Complex.normSq (projAux (S.ψ b) (applyR (A.U b) A.ϕ) z)

/-- Fixed reduction (honest binding ⇒ sum binding): auxiliary state
`τ̃ = (⟨ψ₀| ⊗ 1_Z)(1_C ⊗ U₀)ϕ`, normalised (left as `0` if it vanishes), and unitary
`U₁ U₀†`. -/
noncomputable def honestOfSum {C R : Type} [Fintype C] [Fintype R] (S : Commitment C R)
    (A : SumAttack C R) : BindAttack R where
  Z := A.Z
  τ z :=
    let v := projAux (S.ψ false) (applyR (A.U false) A.ϕ)
    (((Real.sqrt (∑ z', Complex.normSq (v z')))⁻¹ : ℝ) : ℂ) * v z
  U := A.U true * (A.U false)ᴴ

end CityQCom


