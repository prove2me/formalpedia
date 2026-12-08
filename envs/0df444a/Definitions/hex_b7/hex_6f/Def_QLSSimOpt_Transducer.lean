-- Prove2me | Definitions.hex_b7.hex_6f.Def_QLSSimOpt_Transducer
-- name    : QLSSimOpt_Transducer
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:32.686986+00:00
-- url     : https://prove2.me/theorems/b76f38ed-8062-5c0d-9bee-7a7af6af2f2f
-- title:
--   The auxiliary matrix H of (8), the reflections, the kernel-reflection transducer (16)–(17), B_r (19) and the preparation transducer (21)–(25)
-- statement:
--   Objects of §§3.1, 4.2–4.3 (pp. 10, 14–18), with the component register $G$ indexed by $\{0,1,2,3\}$ ($|3\rangle$ unused) and the data register by any finite type.
--
--   * (8): $H=(|0\rangle\langle1|+|1\rangle\langle0|)_G\otimes A-\kappa^{-1}(|0\rangle\langle2|+|2\rangle\langle0|)_G\otimes I$ (`auxH`), $|e\rangle=|1\rangle_G|b\rangle$ (`inputE`), $P=\Pi_{\ker H}$ (`kerP`), $u=Pe/\|Pe\|$ (`targetU`); $\alpha_H=1+\kappa^{-1}$ (14).
--   * $R_e=2|e\rangle\langle e|-I$ (`reflAbout`), $R_P=2P-I$ (`reflProj`); `IsHermBlockUnitary b₀ U_H M`: $U_H$ a Hermitian unitary on $B\otimes GD$ with $(\langle b_0|\otimes I)U_H(|b_0\rangle\otimes I)=M$.
--   * (16) in the shared-workspace encoding (labels $\mathcal H_0,\mathcal K_1,\mathcal K_2$; $B=|0\rangle$ on $\mathcal H_0$), $\mu=\alpha_H\tau$: `kernelWork`; the oracle part $I\oplus U_H\oplus U_H$: `kernelOracle`; the catalysts (17) $\omega_{1,\xi}=\sqrt{\alpha_H\tau}(|0\rangle_B\otimes P\xi)+\sqrt{\alpha_H/\tau}\,U_H(|0\rangle_B\otimes H^+\xi)$, $\omega_{2,\xi}=\sqrt{\alpha_H\tau}\,U_H(|0\rangle_B\otimes P\xi)-\sqrt{\alpha_H/\tau}(|0\rangle_B\otimes H^+\xi)$.
--   * $S^\circ_e$ (swap of public and private labels), $I\oplus V$, and (19) $B_r=\begin{pmatrix}-rI&\sqrt{1-r^2}I\\\sqrt{1-r^2}I&rI\end{pmatrix}$.
--   * (21) $r=(\kappa-16\hat s)/(\kappa+16\hat s)$; the label unitaries $\tilde B_{r,S}$, $X_S$, $Z_S$ on the three-qubit label register $S$; $\tilde S^\circ_P(\hat s)=I\oplus S^\circ_P(\hat s)\oplus I$ on labels $1,2,3$; (25) $S^\circ_{SB}=(\tilde B_{r,S}\otimes I_B)(Z_S\otimes I_B)(X_S\otimes I_B)\tilde S^\circ_P(\hat s)$, $S^\circ=S^\circ_{SB}\otimes I_{GD}$; (24) $\mathcal O=I\oplus I\oplus U_H\oplus U_H\oplus R_e$; $S=S^\circ\mathcal O$; the five active spaces of (23) (`embed8`); $U=-R_eR_P$, $q=\sqrt{1-r^2}(I-rU)^{-1}e$, $\psi=(U-rI)(I-rU)^{-1}e$ (p. 18); qubit forms `kernelWorkQ`, `prepWorkQ` of the work unitaries.
--
--   **Formalization Note** The paper specifies the work unitaries only on the active spaces ("all circuit operators act as the identity on their span" for labels 5, 6, 7, p. 18). On the remaining states (labels 0, 1, 4 with $B\neq|0\rangle$, kernel label 0 with $B\neq|0\rangle$, label 3 of the two kernel label qubits) the definitions act as the identity, which makes them unitaries of the whole register and changes no statement about the active spaces.
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, (8), (14), (16)-(17), (19), (21)-(25), p. 10-18

import Mathlib
import Definitions.hex_34.hex_dd.Def_QLSSimOpt_Basic

/-!
# The auxiliary matrix `H`, the reflections and the preparation transducer

Gao, Ji and Liu, arXiv:2609.33686v1: equation (8) (p. 10), §4.2.1 (p. 14) with (16)–(17)
(pp. 14–15), Proposition 4.5's `S°_e` (pp. 15–16), (19) (p. 16), (21) (p. 17) and (22)–(25) (p. 18).

Registers. `G` is the two-qubit component register with basis `|0⟩, …, |3⟩` (here `Fin 4`; `|3⟩` is
unused, p. 10); `D` is the data register with basis `ι` (any finite type; for the qubit-level
statements `ι = Fin d` embedded in `⌈log₂ d⌉` qubits). Vectors on `GD` are indexed by `Fin 4 × ι`,
`G` first. The signal register `B` of `U_H` has basis `β` with all-zero element `b₀`.

**Shared-workspace encodings** (p. 14 table, p. 18 table (23)). A canonical transducer's public and
private spaces share one `B ⊗ GD` workspace and are told apart by a label register: the kernel
reflection uses labels `Fin 3` (`0` = public `𝓗₀` with `B = |b₀⟩`, `1` = `𝒦₁`, `2` = `𝒦₂`, `B`
unrestricted in `𝒦₁, 𝒦₂`); the preparation transducer uses the three-qubit label register
`S = Fin 8` (`0` public, `1` non-query private, `2, 3` the two `U_H`-query parts, `4` the
`R_e`-query part, `5, 6, 7` unused; `B = |b₀⟩` for labels `0, 1, 4`). The paper's work unitaries are
specified only on these active spaces ("all circuit operators act as the identity on their span" for
labels `5, 6, 7`); on the remaining states (label `0`, `1` or `4` with `B ≠ b₀`) the definitions
below act as the identity, which makes them unitaries of the whole register.
-/

set_option autoImplicit false

namespace QLSSimOpt

open QAlgorithms Matrix
open scoped ComplexConjugate

variable {ι β γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

/-! ### Equation (8): `H`, `e`, `P`, `u` (p. 10) -/

/-- `X_{0j} = |0⟩⟨j| + |j⟩⟨0|` on the component register `G` (p. 14). -/
def gX (j : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun g g' => if (g = 0 ∧ g' = j) ∨ (g = j ∧ g' = 0) then 1 else 0

/-- (8): `H_GD = (|0⟩⟨1| + |1⟩⟨0|)_G ⊗ A_D − κ⁻¹ (|0⟩⟨2| + |2⟩⟨0|)_G ⊗ I_D`. -/
noncomputable def auxH (κ : ℝ) (A : Matrix ι ι ℂ) : Matrix (Fin 4 × ι) (Fin 4 × ι) ℂ :=
  Matrix.kronecker (gX 1) A - ((κ⁻¹ : ℝ) : ℂ) • Matrix.kronecker (gX 2) (1 : Matrix ι ι ℂ)

/-- The vector `(v₀, v₁, v₂, v₃)` of `GD` with `G`-component `g` equal to `v_g`. -/
noncomputable def vec4 (v0 v1 v2 v3 : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (Fin 4 × ι) :=
  WithLp.toLp 2 fun p => ![v0, v1, v2, v3] p.1 p.2

/-- (8): `|e⟩_GD = |1⟩_G |b⟩_D`. -/
noncomputable def inputE (b : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (Fin 4 × ι) :=
  vec4 0 b 0 0

/-- (8): `P = Π_{ker H}`. -/
noncomputable def kerP (κ : ℝ) (A : Matrix ι ι ℂ) : Matrix (Fin 4 × ι) (Fin 4 × ι) ℂ :=
  kerProj (auxH κ A)

/-- (8): `|u⟩ = P|e⟩ / ‖P|e⟩‖`. -/
noncomputable def targetU (κ : ℝ) (A : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (Fin 4 × ι) :=
  normalizedVec (act (kerP κ A) (inputE b))

/-- (14): `α_H = 1 + κ⁻¹`. -/
noncomputable def alphaH (κ : ℝ) : ℝ := 1 + κ⁻¹

/-- The reflection `2|v⟩⟨v| − I` about a vector `v` (`R_e` for `v = e`, p. 15). -/
noncomputable def reflAbout (v : EuclideanSpace ℂ γ) : Matrix γ γ ℂ :=
  Matrix.of (fun i j => 2 * v i * conj (v j)) - 1

/-- `R_P = 2P − I` (Proposition 4.4, p. 14). -/
noncomputable def reflProj (P : Matrix γ γ ℂ) : Matrix γ γ ℂ := (2 : ℂ) • P - 1

/-- `|b₀⟩_B ⊗ v` on `B ⊗ GD`. -/
noncomputable def sigZero (b₀ : β) (v : EuclideanSpace ℂ γ) : EuclideanSpace ℂ (β × γ) :=
  WithLp.toLp 2 fun p => if p.1 = b₀ then v p.2 else 0

/-- `U_H` is a Hermitian unitary on `B ⊗ GD` with `(⟨b₀|_B ⊗ I) U_H (|b₀⟩_B ⊗ I) = M`
(equation (14) with `M = H/α_H`). -/
def IsHermBlockUnitary (b₀ : β) (UH : Matrix (β × γ) (β × γ) ℂ) (M : Matrix γ γ ℂ) : Prop :=
  UH ∈ Matrix.unitaryGroup (β × γ) ℂ ∧ UH.IsHermitian ∧
    ∀ g g' : γ, UH (b₀, g) (b₀, g') = M g g'

/-! ### The kernel-reflection transducer (16)–(17), pp. 14–15 -/

/-- (16), on the label ⊗ signal registers (labels `0 = 𝓗₀`, `1 = 𝒦₁`, `2 = 𝒦₂`), with `μ = α_H τ`:
rows/columns `𝓗₀, 𝒦₁, 𝒦₂`,
`[[(1−μ)/(1+μ) I, 0, 2√μ/(1+μ) (⟨0|_B ⊗ I)], [2√μ/(1+μ) (|0⟩_B ⊗ I), 0, 2μ/(1+μ) Q − I], [0, I − 2Q, 0]]`
with `Q = |0⟩⟨0|_B ⊗ I`; identity on label `0` with `B ≠ b₀` (outside `𝓗₀`). It acts as the identity
on `GD`. -/
noncomputable def kernelWorkLB (μ : ℝ) (b₀ : β) : Matrix (Fin 3 × β) (Fin 3 × β) ℂ :=
  let x : ℝ := (1 - μ) / (1 + μ)
  let y : ℝ := 2 * Real.sqrt μ / (1 + μ)
  let z : ℝ := 2 * μ / (1 + μ)
  Matrix.of fun p q =>
    if p.1 = 0 ∧ q.1 = 0 then
      (if p.2 = b₀ ∧ q.2 = b₀ then (x : ℂ) else if p.2 = q.2 ∧ p.2 ≠ b₀ then 1 else 0)
    else if p.1 = 0 ∧ q.1 = 2 then (if p.2 = b₀ ∧ q.2 = b₀ then (y : ℂ) else 0)
    else if p.1 = 1 ∧ q.1 = 0 then (if p.2 = b₀ ∧ q.2 = b₀ then (y : ℂ) else 0)
    else if p.1 = 1 ∧ q.1 = 2 then
      (if p.2 = q.2 then (if p.2 = b₀ then ((z - 1 : ℝ) : ℂ) else -1) else 0)
    else if p.1 = 2 ∧ q.1 = 1 then (if p.2 = q.2 then (if p.2 = b₀ then -1 else 1) else 0)
    else 0

/-- `S°_P(τ)` of (16) on the shared workspace `(label ⊗ B) ⊗ GD`, with `μ = α_H τ`. -/
noncomputable def kernelWork (αH τ : ℝ) (b₀ : β) :
    Matrix ((Fin 3 × β) × γ) ((Fin 3 × β) × γ) ℂ :=
  Matrix.kronecker (kernelWorkLB (αH * τ) b₀) (1 : Matrix γ γ ℂ)

/-- The oracle part `I ⊕ U_H ⊕ U_H` of `S_P(τ)`: identity on label `0`, `U_H` on `B ⊗ GD` for
labels `1, 2`. -/
noncomputable def kernelOracle (UH : Matrix (β × γ) (β × γ) ℂ) :
    Matrix ((Fin 3 × β) × γ) ((Fin 3 × β) × γ) ℂ :=
  Matrix.of fun p q =>
    if p.1.1 = q.1.1 then
      (if p.1.1 = 0 then (1 : Matrix ((Fin 3 × β) × γ) ((Fin 3 × β) × γ) ℂ) p q
        else UH (p.1.2, p.2) (q.1.2, q.2))
    else 0

/-- The vector `ξ ⊕ ω₁ ⊕ ω₂ ∈ 𝓗₀ ⊕ 𝒦₁ ⊕ 𝒦₂` in the shared workspace: `|0⟩|b₀⟩ξ + |1⟩ω₁ + |2⟩ω₂`. -/
noncomputable def embed3 (b₀ : β) (ξ : EuclideanSpace ℂ γ) (ω1 ω2 : EuclideanSpace ℂ (β × γ)) :
    EuclideanSpace ℂ ((Fin 3 × β) × γ) :=
  WithLp.toLp 2 fun p =>
    if p.1.1 = 0 then (if p.1.2 = b₀ then ξ p.2 else 0)
    else if p.1.1 = 1 then ω1 (p.1.2, p.2) else ω2 (p.1.2, p.2)

/-- (17): `ω_{1,ξ} = √(α_H τ)(|0⟩_B ⊗ Pξ) + √(α_H/τ) U_H(|0⟩_B ⊗ H⁺ξ)`. -/
noncomputable def kernelCat1 (αH τ : ℝ) (b₀ : β) (H P : Matrix γ γ ℂ)
    (UH : Matrix (β × γ) (β × γ) ℂ) (ξ : EuclideanSpace ℂ γ) : EuclideanSpace ℂ (β × γ) :=
  ((Real.sqrt (αH * τ) : ℝ) : ℂ) • sigZero b₀ (act P ξ) +
    ((Real.sqrt (αH / τ) : ℝ) : ℂ) • act UH (sigZero b₀ (act (pinv H) ξ))

/-- (17): `ω_{2,ξ} = √(α_H τ) U_H(|0⟩_B ⊗ Pξ) − √(α_H/τ)(|0⟩_B ⊗ H⁺ξ)`. -/
noncomputable def kernelCat2 (αH τ : ℝ) (b₀ : β) (H P : Matrix γ γ ℂ)
    (UH : Matrix (β × γ) (β × γ) ℂ) (ξ : EuclideanSpace ℂ γ) : EuclideanSpace ℂ (β × γ) :=
  ((Real.sqrt (αH * τ) : ℝ) : ℂ) • act UH (sigZero b₀ (act P ξ)) -
    ((Real.sqrt (αH / τ) : ℝ) : ℂ) • sigZero b₀ (act (pinv H) ξ)

/-! ### Two-space transducers: `S°_e` (Proposition 4.5) and `B_r` (19) -/

/-- A vector `ξ ⊕ η` of `H ⊕ H` (label `0` public, label `1` private). -/
noncomputable def embed2 (ξ η : EuclideanSpace ℂ γ) : EuclideanSpace ℂ (Fin 2 × γ) :=
  WithLp.toLp 2 fun p => if p.1 = 0 then ξ p.2 else η p.2

/-- `I ⊕ V` on `H ⊕ H` (the oracle part of a canonical transducer with one private copy). -/
noncomputable def privOracle (V : Matrix γ γ ℂ) : Matrix (Fin 2 × γ) (Fin 2 × γ) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then (if p.1 = 0 then (1 : Matrix γ γ ℂ) p.2 q.2 else V p.2 q.2) else 0

/-- Proposition 4.5 (p. 16): `S°_e` exchanges the public and private labels. -/
noncomputable def swapWork : Matrix (Fin 2 × γ) (Fin 2 × γ) ℂ :=
  Matrix.of fun p q => if p.1 ≠ q.1 ∧ p.2 = q.2 then 1 else 0

/-- (19): `B_r = [[−rI, √(1−r²) I], [√(1−r²) I, rI]]` on `H ⊕ H`. -/
noncomputable def fracB (r : ℝ) : Matrix (Fin 2 × γ) (Fin 2 × γ) ℂ :=
  Matrix.of fun p q =>
    if p.2 = q.2 then
      ((![![-r, Real.sqrt (1 - r ^ 2)], ![Real.sqrt (1 - r ^ 2), r]] p.1 q.1 : ℝ) : ℂ)
    else 0

/-! ### The preparation transducer (21)–(25), pp. 17–18 -/

/-- (21): `r = (κ − 16ŝ)/(κ + 16ŝ)`. -/
noncomputable def rParam (κ ŝ : ℝ) : ℝ := (κ - 16 * ŝ) / (κ + 16 * ŝ)

/-- `B̃_{r,S} = −r|0⟩⟨0| + √(1−r²)(|0⟩⟨1| + |1⟩⟨0|) + r|1⟩⟨1| + Σ_{j=2}^{7}|j⟩⟨j|` (p. 18). -/
noncomputable def labelB (r : ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun s s' =>
    if s = 0 ∧ s' = 0 then ((-r : ℝ) : ℂ)
    else if (s = 0 ∧ s' = 1) ∨ (s = 1 ∧ s' = 0) then ((Real.sqrt (1 - r ^ 2) : ℝ) : ℂ)
    else if s = 1 ∧ s' = 1 then (r : ℂ)
    else if s = s' ∧ 2 ≤ (s : ℕ) then 1 else 0

/-- `X_S = (|1⟩⟨4| + |4⟩⟨1|)_S + Σ_{j ∈ {0,2,3,5,6,7}} |j⟩⟨j|_S` (p. 18). -/
def labelX : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun s s' =>
    if (s = 1 ∧ s' = 4) ∨ (s = 4 ∧ s' = 1) then 1
    else if s = s' ∧ s ≠ 1 ∧ s ≠ 4 then 1 else 0

/-- `Z_S = I − 2|1⟩⟨1|_S` (p. 18). -/
def labelZ : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.diagonal fun s => if s = 1 then -1 else 1

/-- The kernel label `0, 1, 2` of the preparation labels `1, 2, 3`. -/
def kernelLabel (s : Fin 8) : Fin 3 := ⟨((s : ℕ) - 1) % 3, Nat.mod_lt _ (by norm_num)⟩

/-- `S̃°_P(ŝ) = I ⊕ S°_P(ŝ) ⊕ I` in the order of (23): `S°_P` (signal-controlled, on `S ⊗ B`) on the
labels `1, 2, 3` (its spaces `𝓗₀, 𝒦₁, 𝒦₂`), identity on the other labels. -/
noncomputable def kernelWorkEmb (μ : ℝ) (b₀ : β) : Matrix (Fin 8 × β) (Fin 8 × β) ℂ :=
  Matrix.of fun p q =>
    if (1 ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) ≤ 3) ∧ (1 ≤ (q.1 : ℕ) ∧ (q.1 : ℕ) ≤ 3) then
      kernelWorkLB μ b₀ (kernelLabel p.1, p.2) (kernelLabel q.1, q.2)
    else if (1 ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) ≤ 3) ∨ (1 ≤ (q.1 : ℕ) ∧ (q.1 : ℕ) ≤ 3) then 0
    else (1 : Matrix (Fin 8 × β) (Fin 8 × β) ℂ) p q

/-- (25): `S°_{SB} = (B̃_{r,S} ⊗ I_B)(Z_S ⊗ I_B)(X_S ⊗ I_B) S̃°_P(ŝ)` with `τ = ŝ`, `r` of (21),
`μ = α_H ŝ`. -/
noncomputable def prepWorkSB (κ ŝ : ℝ) (b₀ : β) : Matrix (Fin 8 × β) (Fin 8 × β) ℂ :=
  Matrix.kronecker (labelB (rParam κ ŝ)) (1 : Matrix β β ℂ) *
    Matrix.kronecker labelZ (1 : Matrix β β ℂ) *
    Matrix.kronecker labelX (1 : Matrix β β ℂ) * kernelWorkEmb (alphaH κ * ŝ) b₀

/-- (25): `S° = S°_{SB} ⊗ I_GD`. -/
noncomputable def prepWork (κ ŝ : ℝ) (b₀ : β) :
    Matrix ((Fin 8 × β) × γ) ((Fin 8 × β) × γ) ℂ :=
  Matrix.kronecker (prepWorkSB κ ŝ b₀) (1 : Matrix γ γ ℂ)

/-- (24): `𝒪 = (I_S − Σ_{j=2}^4 |j⟩⟨j|_S) ⊗ I_BGD + (|2⟩⟨2| + |3⟩⟨3|)_S ⊗ U_H + |4⟩⟨4|_S ⊗ (I_B ⊗ R_e)`. -/
noncomputable def prepOracle (UH : Matrix (β × γ) (β × γ) ℂ) (Re : Matrix γ γ ℂ) :
    Matrix ((Fin 8 × β) × γ) ((Fin 8 × β) × γ) ℂ :=
  Matrix.of fun p q =>
    if p.1.1 = q.1.1 then
      (if p.1.1 = 2 ∨ p.1.1 = 3 then UH (p.1.2, p.2) (q.1.2, q.2)
        else if p.1.1 = 4 then (if p.1.2 = q.1.2 then Re p.2 q.2 else 0)
        else (1 : Matrix ((Fin 8 × β) × γ) ((Fin 8 × β) × γ) ℂ) p q)
    else 0

/-- (25): the preparation transducer `S = S° 𝒪`. -/
noncomputable def prepS (κ ŝ : ℝ) (b₀ : β) (UH : Matrix (β × γ) (β × γ) ℂ) (Re : Matrix γ γ ℂ) :
    Matrix ((Fin 8 × β) × γ) ((Fin 8 × β) × γ) ℂ :=
  prepWork κ ŝ b₀ * prepOracle UH Re

/-- A vector of the five active spaces of (23): label `0` (`B = b₀`) `v₀`, label `1` (`B = b₀`) `v₁`,
labels `2, 3` (any `B`) `w₂, w₃`, label `4` (`B = b₀`) `v₄`, zero on labels `5, 6, 7`. -/
noncomputable def embed8 (b₀ : β) (v0 v1 : EuclideanSpace ℂ γ) (w2 w3 : EuclideanSpace ℂ (β × γ))
    (v4 : EuclideanSpace ℂ γ) : EuclideanSpace ℂ ((Fin 8 × β) × γ) :=
  WithLp.toLp 2 fun p =>
    if p.1.1 = 0 then (if p.1.2 = b₀ then v0 p.2 else 0)
    else if p.1.1 = 1 then (if p.1.2 = b₀ then v1 p.2 else 0)
    else if p.1.1 = 2 then w2 (p.1.2, p.2)
    else if p.1.1 = 3 then w3 (p.1.2, p.2)
    else if p.1.1 = 4 then (if p.1.2 = b₀ then v4 p.2 else 0)
    else 0

/-- p. 18: `U = −R_e R_P`. -/
noncomputable def twoReflU (Re P : Matrix γ γ ℂ) : Matrix γ γ ℂ := -(Re * reflProj P)

/-- p. 18 (and Proposition 4.6): `q = √(1−r²)(I − rU)⁻¹ e`. -/
noncomputable def prepQ (r : ℝ) (U : Matrix γ γ ℂ) (e : EuclideanSpace ℂ γ) :
    EuclideanSpace ℂ γ :=
  ((Real.sqrt (1 - r ^ 2) : ℝ) : ℂ) • act (1 - (r : ℂ) • U)⁻¹ e

/-- p. 18 (and Proposition 4.6): `ψ = (U − rI)(I − rU)⁻¹ e`. -/
noncomputable def prepPsi (r : ℝ) (U : Matrix γ γ ℂ) (e : EuclideanSpace ℂ γ) :
    EuclideanSpace ℂ γ :=
  act ((U - (r : ℂ) • 1) * (1 - (r : ℂ) • U)⁻¹) e

/-! ### Qubit-level forms of the work unitaries (labels on qubits) -/

/-- `S°_P(τ)`'s label ⊗ signal part on qubits: two label qubits (label `3` unused: identity) and
`bq` signal qubits (`b₀ = 0^{bq}`), `μ = α_H τ`. -/
noncomputable def kernelWorkQ (μ : ℝ) (bq : ℕ) : Matrix (Qubits (2 + bq)) (Qubits (2 + bq)) ℂ :=
  toWires (Matrix.of fun (p q : Qubits 2 × Qubits bq) =>
    let l := bitsToNat p.1
    let l' := bitsToNat q.1
    if h : l < 3 ∧ l' < 3 then kernelWorkLB μ (zeroBits bq) (⟨l, h.1⟩, p.2) (⟨l', h.2⟩, q.2)
    else if p = q then 1 else 0)

/-- `S°_{SB}` of (25) on qubits: the three label qubits `S` and `bq` signal qubits. -/
noncomputable def prepWorkQ (κ ŝ : ℝ) (bq : ℕ) : Matrix (Qubits (3 + bq)) (Qubits (3 + bq)) ℂ :=
  toWires (Matrix.of fun (p q : Qubits 3 × Qubits bq) =>
    prepWorkSB κ ŝ (zeroBits bq) (Fin.cast (by norm_num) (bitsEquivFin 3 p.1), p.2)
      (Fin.cast (by norm_num) (bitsEquivFin 3 q.1), q.2))

/-! ### Sanity checks -/

example : gX 1 0 1 = 1 ∧ gX 1 1 0 = 1 ∧ gX 1 0 2 = 0 := by simp [gX]

example : labelZ 1 1 = -1 ∧ labelZ 0 0 = 1 := by simp [labelZ]

end QLSSimOpt


