-- Prove2me | Definitions.hex_de.hex_1c.Def_QReverseShannon_Quantum
-- name    : QReverseShannon_Quantum
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:38:19.133588+00:00
-- url     : https://prove2.me/theorems/de1c396b-9987-5997-9f7b-748a266d0399
-- title:
--   Channels via isometric extensions, purifications, diamond norm, $I(R;B)_\rho$, $C_E$, $Q_E$ and $\Delta_{\mathrm{sim}}$ (Definition 4)
-- statement:
--   All systems are finite-dimensional. A channel $\mathcal N:A\to B$ is given by an isometric extension $U:A\to B\otimes E$ ($U^\dagger U=I$), $\mathcal N(X)=\mathrm{Tr}_E(UXU^\dagger)$, and the coherent feedback channel $\mathcal N_F$ is $U$ with $E$ kept by Alice (pp. 2-4). For an input $\rho$, $|\Psi\rangle^{RBE}=(I_R\otimes U)|\Phi_\rho\rangle^{RA}$ with the canonical purification $\Phi_\rho(r,a)=(\sqrt\rho)_{ar}$; $I(R;B)_\rho=H(R)+H(B)-H(RB)$, $I(E;B)_\rho=H(E)+H(B)-H(BE)$, $H(B|R)_\rho=H(RB)-H(R)$, entropies in bits.
--
--   $C_E(\mathcal N)=\max_\rho I(R;B)_\rho$ (Eqs. (2)-(3)), $Q_E=C_E/2$, and the spread deficit $\Delta_{\mathrm{sim}}(\mathcal N)=\max_\rho H(B)_\rho-\min_\sigma H(B|R)_\sigma-C_E(\mathcal N)$ (Definition 4, Eq. (31)), the two optimisations taken separately.
--
--   Diamond-norm closeness $\|\Phi-\Psi\|_\diamond\le\varepsilon$ means $\|(\mathrm{id}_R\otimes(\Phi-\Psi))(\Phi_\rho)\|_1\le\varepsilon$ for every input state $\rho$ (no factor $1/2$, Sec. I-B); relative closeness on a fixed input $\sigma$ evaluates the same norm on $\Phi_\sigma$ only.
--
--   **Formalization Note.** Systems are finite types, $X^{\otimes n}$ is indexed by `Fin n → X`, bipartite systems by products with the reference first. The suprema and infimum over density operators are over nonempty bounded sets when $A$ is nonempty, so they are the paper's maxima and minimum. `DiamondLE` and `RelLE` are bounds, so no supremum is taken.
-- source:
--   Bennett, Devetak, Harrow, Shor, Winter, The quantum reverse Shannon theorem and resource tradeoffs for simulating quantum channels, arXiv:0912.5537v5, Sec. I-A, Eqs. (2)-(3), p. 2; Sec. I-B, pp. 3-4; Definition 4, Eq. (31), p. 10

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap

/-!
# Finite-dimensional quantum states, channels, entropies, `C_E`, `Q_E` and `Δ_sim`

Bennett, Devetak, Harrow, Shor, Winter, *The quantum reverse Shannon theorem and resource
tradeoffs for simulating quantum channels*, arXiv:0912.5537v5:

* Sec. I-A, p. 2: "Mathematically [a quantum channel] can be viewed as an isometric embedding
  `N^{A→BE}` of Alice's Hilbert space (A) into the joint Hilbert space of Bob (B) and Eve (E).
  Tracing out Eve yields a completely positive, trace-preserving linear map on density operators
  from A to B." Eq. (2): `C_E(N) = max_ρ [H(ρ) + H(N(ρ)) − H((I ⊗ N)(Φ_ρ))]`, "`Φ_ρ^{RA}` is a
  purification of ρ by a reference system R"; Eq. (3): `max_ρ I(R;B)_ρ`, with
  `|Ψ⟩ = (I_R ⊗ N^{A→BE})(Φ_ρ^{RA})`, `I(R;B)_ρ = H(R)_Ψ + H(B)_Ψ − H(RB)_Ψ`; `Q_E = C_E/2`.
* Sec. I-B, p. 3: "error" is the trace distance for states; for channels the diamond norm
  `‖N^{⊗n} − N'(n)‖_⋄ = max_ρ ‖(id_R ⊗ (N^{⊗n} − N'(n)))(Φ_ρ)‖₁`, "the maximization is over states
  ρ on `A^n` and `Φ_ρ` is an arbitrary purification of it"; for the relative resource the error is
  `‖(id_R ⊗ (N^{⊗n} − N'(n)))(Φ_ρ^{⊗n})‖₁`.
* Sec. I-B, p. 4: "We take log and exp to be base 2." `N = Tr_E ∘ N_F`, `N̂ = Tr_B ∘ N_F`.
* Definition 4, p. 10: `Δ_sim(N) := max_ρ H(B)_ρ − min_σ H(B|R)_σ − C_E(N)` (Eq. (31)).

Conventions. Systems are finite types (`Type`), states are matrices over `ℂ`, a bipartite system
`X ⊗ Y` is indexed by `X × Y`, and `X^{⊗n}` by `Fin n → X`. A channel `N : A → B` is given by an
isometric extension (Stinespring isometry) `U : Matrix (B × E) A ℂ`, `Uᴴ U = 1`; this is the
paper's own description and covers every channel. The reference system of a purification is a
copy of the purified system and comes first. Entropies are the published von Neumann entropy in
bits.
-/

open Matrix
open scoped Kronecker MatrixOrder

namespace QReverseShannon

open WildeQIT

section Basic

variable {A B E R X Y : Type}

/-- An operator `V : Matrix m n ℂ` (a map `ℂⁿ → ℂᵐ`) is an **isometry** when `V† V = I`. -/
def IsIsometry {m n : Type} [Fintype m] [DecidableEq n] (V : Matrix m n ℂ) : Prop :=
  Vᴴ * V = 1

/-- The rank-one operator `|v⟩⟨v|`. -/
def ketbra {n : Type} (v : n → ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => v i * star (v j)

/-- `v` is a unit vector, `⟨v|v⟩ = 1` (a pure state). -/
def IsUnitVec {n : Type} [Fintype n] (v : n → ℂ) : Prop :=
  ∑ i, ‖v i‖ ^ 2 = 1

/-- The **canonical purification** `|Φ_ρ⟩^{RA} = (I_R ⊗ √ρ) ∑_a |a⟩_R|a⟩_A` of `ρ` on `A`, with the
reference `R` a copy of `A` (written first): `Φ_ρ(r, a) = (√ρ)_{a r}`. Its marginal on `A` is
`√ρ √ρ = ρ` for a density operator `ρ`. Every purification of `ρ` differs from it by an isometry on
the reference, which leaves all quantities below unchanged. -/
noncomputable def purif [Fintype A] [DecidableEq A] (ρ : Matrix A A ℂ) : A × A → ℂ :=
  fun p => (CFC.sqrt ρ) p.2 p.1

/-- Marginal on the first factor of a pure state `ψ` on `X × Y`: `Tr_Y |ψ⟩⟨ψ|`. -/
def margL [Fintype Y] (ψ : X × Y → ℂ) : Matrix X X ℂ :=
  Matrix.of fun x x' => ∑ y, ψ (x, y) * star (ψ (x', y))

/-- Marginal on the second factor of a pure state `ψ` on `X × Y`: `Tr_X |ψ⟩⟨ψ|`. -/
def margR [Fintype X] (ψ : X × Y → ℂ) : Matrix Y Y ℂ :=
  Matrix.of fun y y' => ∑ x, ψ (x, y) * star (ψ (x, y'))

/-- `n`-fold tensor power of a vector, indexed by `Fin n → X`: `(v^{⊗n})(x) = ∏ⱼ v(xⱼ)`. -/
def vecPow (v : X → ℂ) (n : ℕ) : (Fin n → X) → ℂ :=
  fun x => ∏ j, v (x j)

/-- `n`-fold tensor power of a matrix (operator), `(M^{⊗n})_{x y} = ∏ⱼ M_{xⱼ yⱼ}`. -/
def matPow {m k : Type} (M : Matrix m k ℂ) (n : ℕ) : Matrix (Fin n → m) (Fin n → k) ℂ :=
  Matrix.of fun x y => ∏ j, M (x j) (y j)

/-- The tensor power `|Φ_ρ⟩^{⊗n}` of the canonical purification, as a vector on `R^n × A^n`
(`R = A`): `(r, a) ↦ ∏ⱼ Φ_ρ(rⱼ, aⱼ)`. -/
noncomputable def purifPow [Fintype A] [DecidableEq A] (ρ : Matrix A A ℂ) (n : ℕ) :
    (Fin n → A) × (Fin n → A) → ℂ :=
  fun p => ∏ j, purif ρ (p.1 j, p.2 j)

/-- The `n`-fold tensor power `U^{⊗n} : A^n → B^n ⊗ E^n` of an isometry `U : A → B ⊗ E`, with the
output regrouped as `(B^n) × (E^n)`. -/
def isoPow (U : Matrix (B × E) A ℂ) (n : ℕ) : Matrix ((Fin n → B) × (Fin n → E)) (Fin n → A) ℂ :=
  Matrix.of fun be a => ∏ j, U (be.1 j, be.2 j) (a j)

/-- The channel `N = Tr_E ∘ N_F`, `N(X) = Tr_E(U X U†)`, of an isometric extension `U`. -/
def chanOf [Fintype A] [Fintype E] (U : Matrix (B × E) A ℂ) (X : Matrix A A ℂ) : Matrix B B ℂ :=
  partialTraceRight (U * X * Uᴴ)

/-- The coherent feedback channel `N_F` (Sec. I-B, p. 3-4): the isometry `U : A → B ⊗ E` itself,
with `E` retained by Alice; as a map on operators, `X ↦ U X U†` with the output regrouped as
`E × B` (Alice's part first). -/
def feedbackOf [Fintype A] [Fintype B] [Fintype E] (U : Matrix (B × E) A ℂ) (X : Matrix A A ℂ) :
    Matrix (E × B) (E × B) ℂ :=
  Matrix.of fun eb eb' => (U * X * Uᴴ) (eb.2, eb.1) (eb'.2, eb'.1)

/-- `id_R ⊗ Φ` for a map `Φ` on operators, as the published tensor product of maps. -/
noncomputable def idTensor (R : Type) [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X]
    (Φ : Matrix X X ℂ → Matrix Y Y ℂ) (M : Matrix (R × X) (R × X) ℂ) : Matrix (R × Y) (R × Y) ℂ :=
  QFairEx.kronMap (fun Z : Matrix R R ℂ => Z) Φ M

/-- **Diamond-norm closeness** (Sec. I-B, p. 3): `‖Φ − Ψ‖_⋄ ≤ ε`, i.e.
`‖(id_R ⊗ (Φ − Ψ))(Φ_ρ)‖₁ ≤ ε` for every state `ρ` on the input and its purification `Φ_ρ`.
This is the maximum over `ρ` of the paper's definition, written as a bound so that no supremum
is taken. No factor `1/2` (the paper's convention). -/
def DiamondLE [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Φ Ψ : Matrix X X ℂ → Matrix Y Y ℂ) (ε : ℝ) : Prop :=
  ∀ ρ : Matrix X X ℂ, IsDensityOperator ρ →
    traceNorm (idTensor X Φ (ketbra (purif ρ)) - idTensor X Ψ (ketbra (purif ρ))) ≤ ε

/-- **Relative closeness on a tensor-power input** (Sec. I-B, p. 3): the error of `Φ` against `Ψ`
evaluated only on the purification `Φ_σ` of a fixed input `σ`,
`‖(id_R ⊗ (Φ − Ψ))(Φ_σ)‖₁ ≤ ε`. -/
def RelLE [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Φ Ψ : Matrix X X ℂ → Matrix Y Y ℂ) (σ : Matrix X X ℂ) (ε : ℝ) : Prop :=
  traceNorm (idTensor X Φ (ketbra (purif σ)) - idTensor X Ψ (ketbra (purif σ))) ≤ ε

end Basic

section Entropic

variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E]

/-- von Neumann entropy in bits (the published `vnEntropy`). -/
noncomputable def H {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : ℝ :=
  ShadowTomography.QuantumLB.vnEntropy ρ

/-- The purified channel output `|Ψ⟩^{RBE} = (I_R ⊗ U)|Φ_ρ⟩^{RA}` (Theorem 3 preamble, p. 8),
indexed by `R × (B × E)` with `R = A`. -/
noncomputable def outVec (U : Matrix (B × E) A ℂ) (ρ : Matrix A A ℂ) : A × (B × E) → ℂ :=
  fun p => ∑ a, U p.2 a * purif ρ (p.1, a)

/-- `Ψ^{RB}`: trace out `E`. -/
noncomputable def stRB (U : Matrix (B × E) A ℂ) (ρ : Matrix A A ℂ) : Matrix (A × B) (A × B) ℂ :=
  margL (fun p : (A × B) × E => outVec U ρ (p.1.1, (p.1.2, p.2)))

/-- `Ψ^{R}`. -/
noncomputable def stR (U : Matrix (B × E) A ℂ) (ρ : Matrix A A ℂ) : Matrix A A ℂ :=
  margL (outVec U ρ)

/-- `Ψ^{BE}`. -/
noncomputable def stBE (U : Matrix (B × E) A ℂ) (ρ : Matrix A A ℂ) : Matrix (B × E) (B × E) ℂ :=
  margR (outVec U ρ)

/-- `Ψ^{B}`. -/
noncomputable def stB (U : Matrix (B × E) A ℂ) (ρ : Matrix A A ℂ) : Matrix B B ℂ :=
  partialTraceRight (stBE U ρ)

/-- `Ψ^{E}`. -/
noncomputable def stE (U : Matrix (B × E) A ℂ) (ρ : Matrix A A ℂ) : Matrix E E ℂ :=
  partialTraceLeft (stBE U ρ)

/-- `I(R;B)_ρ = H(R) + H(B) − H(RB)` on `Ψ = (I ⊗ U)Φ_ρ` (p. 2). -/
noncomputable def IRB (U : Matrix (B × E) A ℂ) (ρ : Matrix A A ℂ) : ℝ :=
  H (stR U ρ) + H (stB U ρ) - H (stRB U ρ)

/-- `I(E;B)_ρ = H(E) + H(B) − H(BE)` on `Ψ`. -/
noncomputable def IEB (U : Matrix (B × E) A ℂ) (ρ : Matrix A A ℂ) : ℝ :=
  H (stE U ρ) + H (stB U ρ) - H (stBE U ρ)

/-- `H(B)_ρ = H(N(ρ))`. -/
noncomputable def HB (U : Matrix (B × E) A ℂ) (ρ : Matrix A A ℂ) : ℝ :=
  H (stB U ρ)

/-- `H(B|R)_ρ = H(RB) − H(R)` on `Ψ`. -/
noncomputable def HBgR (U : Matrix (B × E) A ℂ) (ρ : Matrix A A ℂ) : ℝ :=
  H (stRB U ρ) - H (stR U ρ)

/-- **Entanglement-assisted classical capacity formula** (Eqs. (2)-(3), p. 2):
`C_E(N) = max_ρ I(R;B)_ρ` over density operators `ρ` on `A`. The set is nonempty for a nonempty
`A` and bounded (`I(R;B) ≤ 2 log|A|`), so the supremum is the paper's maximum (attained by
compactness). -/
noncomputable def CE (U : Matrix (B × E) A ℂ) : ℝ :=
  sSup {x : ℝ | ∃ ρ : Matrix A A ℂ, IsDensityOperator ρ ∧ x = IRB U ρ}

/-- `Q_E(N) = C_E(N)/2` (p. 2). -/
noncomputable def QE (U : Matrix (B × E) A ℂ) : ℝ := CE U / 2

/-- `max_ρ H(B)_ρ` over density operators on `A` (bounded by `log|B|`). -/
noncomputable def maxHB (U : Matrix (B × E) A ℂ) : ℝ :=
  sSup {x : ℝ | ∃ ρ : Matrix A A ℂ, IsDensityOperator ρ ∧ x = HB U ρ}

/-- `min_σ H(B|R)_σ` over density operators on `A` (bounded below by `−log|A|`). -/
noncomputable def minHBgR (U : Matrix (B × E) A ℂ) : ℝ :=
  sInf {x : ℝ | ∃ σ : Matrix A A ℂ, IsDensityOperator σ ∧ x = HBgR U σ}

/-- **Definition 4 (spread deficit)**, Eq. (31), p. 10:
`Δ_sim(N) := max_ρ H(B)_ρ − min_σ H(B|R)_σ − C_E(N)`, the two optimisations taken separately. -/
noncomputable def DeltaSim (U : Matrix (B × E) A ℂ) : ℝ :=
  maxHB U - minHBgR U - CE U

end Entropic

end QReverseShannon


