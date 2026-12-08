-- Prove2me | Definitions.hex_82.hex_85.Def_BrandaoWitnessEnt_Bipartite
-- name    : BrandaoWitnessEnt_Bipartite
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:50:30.813591+00:00
-- url     : https://prove2.me/theorems/828538c7-b30d-5164-94b4-810d05f72571
-- title:
--   Bipartite witnesses, $E_{n:m}$, $E^{PPT}_{n:m}$, $R^{PPT}_G$, the negativity, $R_G$, $R_r$ (Eq. (17)), separable channels, $\rho\otimes\tau$ and $LE_{n:1}$ (Eq. (69))
-- statement:
--   A bipartite system is $\mathbb C^a\otimes\mathbb C^b$ for finite index sets $a,b$.
--
--   * A **bipartite witness** is a Hermitian $W$ with $\operatorname{Re}\langle u\otimes v|W|u\otimes v\rangle\ge0$ for all $u,v$. The **separable states** are the convex hull of the pure product states.
--   * $W$ is **decomposable** if $W=P+Q^{T_A}$ with $P,Q\succeq0$. This is Eq. (6) for two parties, since $Q_B^{T_B}=(Q_B^T)^{T_A}$.
--   * $E_{n:m}$ (all witnesses with $-nI\preceq W\preceq mI$), $E^{PPT}_{n:m}$ (decomposable witnesses with $-nI\preceq W\preceq mI$), and $E^{PPT}_{\infty:1}=R^{PPT}_G$ (decomposable witnesses with $W\preceq I$, no lower bound) are the witnessed entanglement $\max\{0,-\inf_{W\in M}\operatorname{Re}\operatorname{Tr}(W\rho)\}$ over these sets.
--   * The **negativity** $N(\rho)$ is the sum of the absolute values of the negative eigenvalues of $\rho^{T_A}$.
--   * $R_G$ (Eq. (13)) and the **random robustness** $R_r(\rho)=\inf\{s\ge0:(\rho+s\,I/D)/(1+s)$ separable$\}$, $D=|a|\,|b|$ (Eq. (17)).
--   * $\lambda_{\max}$ is the largest eigenvalue of a Hermitian matrix. The projector onto the negative eigenspace of $\rho^{T_A}$ is $P=\sum_{\lambda_i<0}|v_i\rangle\langle v_i|$ (Eq. (34)).
--   * A **trace-preserving separable channel** $\mathbb C^a\otimes\mathbb C^b\to\mathbb C^{a'}\otimes\mathbb C^{b'}$ has Kraus operators $A_i\otimes B_i$ with $\sum_i(A_i\otimes B_i)^\dagger(A_i\otimes B_i)=I$.
--   * $\rho\otimes\tau$ is regrouped as a bipartite operator across $AA':BB'$.
--   * $LE_{n:1}(\rho)=\log_2(1+E_{n:1}(\rho))$ (Eq. (69)). The same expression with $E^{PPT}_{n:1}$ is also defined.
--
--   **Formalization Note** The partial transpose and the negativity are the published `LyuNegativity.ptA` and `LyuNegativity.negativity`. They are applied only to Hermitian matrices, where they agree with the paper. The paper's bipartite results use these definitions rather than the $k=2$ case of the $k$-partite module; the two are the same objects up to the regrouping $\mathbb C^{d_1}\otimes\mathbb C^{d_2}$. The value sets are bounded below for density operators: $-nI\preceq W$ gives $\operatorname{Tr}W\rho\ge-n$. For $W\preceq I$ a witness, $\operatorname{Tr}W\ge0$ (the maximally mixed state is separable), so $W\succeq-(D-1)I$. Hence `sInf` is the paper's minimum. `lambdaMax` and `negProj` return $0$ on non-Hermitian input, which is never used.
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, pp. 2-4 (Eqs. (6), (7), (13), (17)), p. 3 (negativity), p. 6 (Proposition 4), p. 7 (Eq. (34)), p. 12 (Eqs. (67), (69))

import Mathlib
import Definitions.hex_20.hex_af.Def_LyuNegativity_Defs
import Definitions.hex_34.hex_a5.Def_BrandaoWitnessEnt_Multipartite

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-!
# Bipartite witnesses, the bipartite family `E_{n:m}`, `E^{PPT}_{n:m}`, `R_G^{PPT}`, the
# negativity, separable channels and `LE_{n:1}`

Brandão, arXiv:quant-ph/0503152v10: Sec. II-III (pp. 2-4), Eq. (10) context (p. 3: the
negativity), Proposition 4 (p. 6: `E^{PPT}_{∞:1} = R^{PPT}_G`), Eq. (17) (p. 4: the random
robustness), Sec. XI (p. 12: separable operations, `ρ ⊗ ρ`, Eq. (69)).

A bipartite system is `ℂ^a ⊗ ℂ^b` for finite types `a, b`; operators are matrices indexed by
`a × b`.

* A **bipartite witness** is a Hermitian `W` with `Re⟨u⊗v|W|u⊗v⟩ ≥ 0` for all `u, v`.
* `BipSep` is the convex hull of the pure product states `|u⊗v⟩⟨u⊗v|`, `‖u⊗v‖ = 1`.
* The partial transpose on `A` is the published `LyuNegativity.ptA`,
  `⟨i,k|X^{T_A}|j,l⟩ = ⟨j,k|X|i,l⟩`; a **decomposable** witness is `P + Q^{T_A}` with
  `P, Q ⪰ 0` (Eq. (6) for two parties: `Q_B^{T_B} = (Q_B^T)^{T_A}`).
* `bipEnm n m`, `bipEPPTnm n m` are `E_{n:m}`, `E^{PPT}_{n:m}` of the split `A : B`;
  `bipEPPTinf1` is `E^{PPT}_{∞:1} = R^{PPT}_G` (decomposable witnesses with `W ⪯ I`, no lower
  bound).
* `bipNegativity ρ` is the sum of the absolute values of the negative eigenvalues of `ρ^{T_A}`
  (the published `LyuNegativity.negativity` of `ptA ρ`).
* `bipRG` (Eq. (13)) and `bipRr` (Eq. (17), noise `I/D`, `D = |a|·|b|`) are the bipartite
  generalized and random robustness.
* A **trace-preserving separable channel** has product Kraus operators `A_i ⊗ B_i` with
  `Σ_i (A_i ⊗ B_i)† (A_i ⊗ B_i) = I`.
* `bipTensor ρ τ` is `ρ ⊗ τ` regrouped as a bipartite operator across `AA′ : BB′`.
* `LE n ρ = log₂(1 + E_{n:1}(ρ))` (Eq. (69)), `LEPPT` the same with `E^{PPT}_{n:1}`.
-/

/-- The product vector `u ⊗ v` on `ℂ^a ⊗ ℂ^b`. -/
def prodVec {a b : Type*} (u : a → ℂ) (v : b → ℂ) : a × b → ℂ := fun x => u x.1 * v x.2

/-- A bipartite entanglement witness: Hermitian with `Re⟨u⊗v|W|u⊗v⟩ ≥ 0` for all `u, v`. -/
def IsBipWitness {a b : Type*} [Fintype a] [Fintype b] (W : Matrix (a × b) (a × b) ℂ) : Prop :=
  W.IsHermitian ∧ ∀ (u : a → ℂ) (v : b → ℂ), 0 ≤ (star (prodVec u v) ⬝ᵥ (W *ᵥ prodVec u v)).re

/-- The separable states of `ℂ^a ⊗ ℂ^b`: the convex hull of the pure product states. -/
def BipSep (a b : Type*) [Fintype a] [Fintype b] : Set (Matrix (a × b) (a × b) ℂ) :=
  convexHull ℝ {σ | ∃ (u : a → ℂ) (v : b → ℂ), star (prodVec u v) ⬝ᵥ prodVec u v = 1 ∧
    σ = vecMulVec (prodVec u v) (star (prodVec u v))}

/-- A decomposable bipartite operator `W = P + Q^{T_A}`, `P, Q ⪰ 0` (Eq. (6), two parties). -/
def IsBipDecomposable {a b : Type*} [Fintype a] [Fintype b] (W : Matrix (a × b) (a × b) ℂ) :
    Prop :=
  ∃ P Q : Matrix (a × b) (a × b) ℂ, P.PosSemidef ∧ Q.PosSemidef ∧ W = P + LyuNegativity.ptA Q

/-- Bipartite `E_{n:m}`: witnesses with `−n·I ⪯ W ⪯ m·I`. -/
noncomputable def bipEnm {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n m : ℝ) (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  witnessedEntOf ({W | IsBipWitness W} ∩ {W | InBounds n m W}) ρ

/-- Bipartite `E^{PPT}_{n:m}`: decomposable witnesses with `−n·I ⪯ W ⪯ m·I`. -/
noncomputable def bipEPPTnm {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (n m : ℝ) (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  witnessedEntOf ({W | IsBipWitness W} ∩ {W | IsBipDecomposable W} ∩ {W | InBounds n m W}) ρ

/-- `E^{PPT}_{∞:1} = R^{PPT}_G` (p. 6): decomposable witnesses with `W ⪯ I`, no lower bound. -/
noncomputable def bipEPPTinf1 {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  witnessedEntOf ({W | IsBipWitness W} ∩ {W | IsBipDecomposable W} ∩
    {W | ((1 : Matrix (a × b) (a × b) ℂ) - W).PosSemidef}) ρ

/-- The negativity `N(ρ)`: the sum of the absolute values of the negative eigenvalues of
`ρ^{T_A}` (p. 3), via the published `LyuNegativity.negativity` and `LyuNegativity.ptA`. -/
noncomputable def bipNegativity {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  LyuNegativity.negativity (LyuNegativity.ptA ρ)

/-- Eq. (13) for the split `A : B`: the bipartite generalized robustness. -/
noncomputable def bipRG {a b : Type*} [Fintype a] [Fintype b] (ρ : Matrix (a × b) (a × b) ℂ) :
    ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ ∃ π : Matrix (a × b) (a × b) ℂ, IsDensity π ∧
    (1 + s)⁻¹ • (ρ + s • π) ∈ BipSep a b}

/-- Eq. (17): the random robustness, the minimal `s ≥ 0` with `(ρ + s·I/D)/(1 + s)` separable,
`D = |a|·|b|` the total dimension. -/
noncomputable def bipRr {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧
    (1 + s)⁻¹ • (ρ + (s / (Fintype.card (a × b) : ℝ)) • (1 : Matrix (a × b) (a × b) ℂ)) ∈
      BipSep a b}

/-- The largest eigenvalue of a Hermitian matrix (`0` for a non-Hermitian one, never used). -/
noncomputable def lambdaMax {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : ℝ :=
  if h : X.IsHermitian then ⨆ i, h.eigenvalues i else 0

/-- The spectral projector of `ρ^{T_A}` onto its negative eigenspace (p. 7, Eq. (34)):
`P = Σ_{λ_i < 0} |v_i⟩⟨v_i|` (`0` when `ρ^{T_A}` is not Hermitian, never used). -/
noncomputable def negProj {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) : Matrix (a × b) (a × b) ℂ :=
  if h : (LyuNegativity.ptA ρ).IsHermitian then
    (h.eigenvectorUnitary : Matrix (a × b) (a × b) ℂ) *
      diagonal (fun i => if h.eigenvalues i < 0 then (1 : ℂ) else 0) *
      star (h.eigenvectorUnitary : Matrix (a × b) (a × b) ℂ)
  else 0

/-- A trace-preserving separable channel from `ℂ^a ⊗ ℂ^b` to `ℂ^{a'} ⊗ ℂ^{b'}` with Kraus
operators `A_i ⊗ B_i`: `Σ_i (A_i ⊗ B_i)† (A_i ⊗ B_i) = I`. -/
def IsSepChannel {a b a' b' : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [Fintype b'] {N : ℕ} (A : Fin N → Matrix a' a ℂ) (B : Fin N → Matrix b' b ℂ) :
    Prop :=
  ∑ i, (A i ⊗ₖ B i)ᴴ * (A i ⊗ₖ B i) = 1

/-- The output `Σ_i (A_i ⊗ B_i) ρ (A_i ⊗ B_i)†` of the separable map with Kraus operators
`A_i ⊗ B_i`. -/
def sepChannel {a b a' b' : Type*} [Fintype a] [Fintype b] {N : ℕ}
    (A : Fin N → Matrix a' a ℂ) (B : Fin N → Matrix b' b ℂ) (ρ : Matrix (a × b) (a × b) ℂ) :
    Matrix (a' × b') (a' × b') ℂ :=
  ∑ i, (A i ⊗ₖ B i) * ρ * (A i ⊗ₖ B i)ᴴ

/-- `ρ ⊗ τ` regrouped as a bipartite operator across `AA′ : BB′`:
`⟨(i,i'),(j,j')|ρ⊗τ|(k,k'),(l,l')⟩ = ⟨i,j|ρ|k,l⟩⟨i',j'|τ|k',l'⟩`. -/
def bipTensor {a b a' b' : Type*} (ρ : Matrix (a × b) (a × b) ℂ)
    (τ : Matrix (a' × b') (a' × b') ℂ) :
    Matrix ((a × a') × (b × b')) ((a × a') × (b × b')) ℂ :=
  fun x y => ρ (x.1.1, x.2.1) (y.1.1, y.2.1) * τ (x.1.2, x.2.2) (y.1.2, y.2.2)

/-- Eq. (69): `LE_{n:1}(ρ) = log₂(1 + E_{n:1}(ρ))`. -/
noncomputable def LE {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n : ℝ) (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  Real.logb 2 (1 + bipEnm n 1 ρ)

/-- `log₂(1 + E^{PPT}_{n:1}(ρ))`, the `E^{PPT}_{n:1}` analogue of Eq. (69) (p. 12). -/
noncomputable def LEPPT {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n : ℝ) (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  Real.logb 2 (1 + bipEPPTnm n 1 ρ)

end BrandaoWitnessEnt


