-- Prove2me | Definitions.hex_07.hex_1a.Def_CoherentZThreshold_Channel
-- name    : CoherentZThreshold_Channel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:20:52.270362+00:00
-- url     : https://prove2.me/theorems/071a545c-afb1-5dc9-932e-881268633e65
-- title:
--   Pauli operators, syndrome bases and projectors, coherent rotation $U_\theta$, amplitudes $A_{s,u}$, recovery, logical channel, entanglement fidelity, diamond norm
-- statement:
--   On $(\mathbb C^2)^{\otimes n}$ with computational basis $|\mathbf b\rangle$, $\mathbf b\in\mathbb F_2^n$: $X(\mathbf a)|\mathbf y\rangle=|\mathbf y+\mathbf a\rangle$ and $Z(\mathbf b)|\mathbf x\rangle=(-1)^{\mathbf b\cdot\mathbf x}|\mathbf x\rangle$ (4). For a CSS code,
--   $$|\mathbf s,\alpha\rangle_Z=2^{-m_X/2}\sum_{\mathbf y}(-1)^{\mathbf s\cdot\mathbf y}|\alpha O_X+\mathbf yH_X\rangle\ (17),\qquad |\mathbf s,\mathbf p\rangle_X=2^{-k/2}\sum_\alpha(-1)^{\alpha\cdot\mathbf p}|\mathbf s,\alpha\rangle_Z\ (23),$$
--   with codewords $|\bar\alpha\rangle_Z=|\mathbf 0,\alpha\rangle_Z$ (11) and $|\bar{\mathbf p}\rangle_X=|\mathbf 0,\mathbf p\rangle_X$ (14); $\Pi_{\mathbf s}=\sum_\alpha|\mathbf s,\alpha\rangle_Z\langle\mathbf s,\alpha|$ (21), $\Pi_{\mathcal Q}=\Pi_{\mathbf 0}$, $\bar Z(\mathbf u)=Z(\mathbf uO_Z)$ (12).
--
--   The coherent error is $U_\theta=\bigotimes_je^{\mathrm i\theta_jZ_j}$ (47), $\delta=\max_j|\tan2\theta_j|$ (48), $A_{\mathbf s,\mathbf u}={}_X\langle\mathbf s,\mathbf u|U_\theta|\bar{\mathbf 0}\rangle_X$ (49), $Q_{\mathbf s,\mathbf u}=|A_{\mathbf s,\mathbf u}|^2$ (51). For a decision rule $f$, recovery vectors $\mathbf e(\mathbf s)$ are admissible if $\mathbf e(\mathbf s)H_X^\top=\mathbf s$, $\mathbf e(\mathbf s)O_X^\top=f(\mathbf s)$ (54); $\hat{\mathbf u}$ is a maximum-likelihood decoder if $\hat{\mathbf u}(\mathbf s)\in\arg\max_{\mathbf u}Q_{\mathbf s,\mathbf u}$ (57). The Kraus operators are $K_{\mathbf s}=Z(\mathbf e(\mathbf s))\Pi_{\mathbf s}U_\theta\Pi_{\mathcal Q}$ (71), and the logical channel on $(\mathbb C^2)^{\otimes k}$ is $\Lambda(\rho)=\sum_{\mathbf s}(V^\dagger K_{\mathbf s}V)\rho(V^\dagger K_{\mathbf s}V)^\dagger$ for the encoding isometry $V|\alpha\rangle=|\bar\alpha\rangle_Z$.
--
--   For a map $\Lambda$ on a $q$-dimensional space, $F_e(\Lambda)=\langle\Phi_q|(\mathrm{id}_R\otimes\Lambda)(|\Phi_q\rangle\langle\Phi_q|)|\Phi_q\rangle$ with $|\Phi_q\rangle=q^{-1/2}\sum_a|a\rangle_R|a\rangle_A$ (28)–(29), and $\|\Phi\|_\diamond=\max_{\|X\|_1=1}\|(\mathrm{id}_R\otimes\Phi)(X)\|_1$ with $\dim\mathcal H_R=q$ (31).
--
--   **Formalization Note** States are functions $\mathbb F_2^n\to\mathbb C$ and operators matrices indexed by $\mathbb F_2^n$. $\mathrm{id}_R\otimes\Phi$ applies $\Phi$ to every block of an operator on $\mathcal H_R\otimes\mathcal H_A$ (reference first). `entFidelity` takes the real part of (29). The diamond norm is the real supremum of the set in (31), with the published `WildeQIT.traceNorm`; for the linear maps $\Lambda-\mathrm{id}$ to which it is applied the set is nonempty and bounded and the supremum is attained. $\delta$ is the supremum over $j\in[n]$ (0 when $n=0$).
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, Sec. II A–D, III, V, Eqs. (3)–(4), (11)–(14), (17), (21), (23), (28)–(29), (31), (47)–(49), (51), (53)–(54), (57), (71), p. 3–8

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_5d.hex_09.Def_CoherentZThreshold_Code

open Matrix

namespace CoherentZThreshold

/-!
# Pauli operators, syndrome subspaces, the coherent error, recovery and the logical channel

Tamiya and Koashi, arXiv:2609.20708v1, Sec. II A–D and Secs. III, V, Eqs. (3)–(4), (11)–(14),
(17), (21), (23), (28)–(29), (31), (47)–(49), (51), (53)–(54), (57), (71), pp. 3–8.

The `n`-qubit space `(ℂ²)^{⊗n}` has the computational basis `{|b⟩ : b ∈ 𝔽₂ⁿ}` (3): vectors are
functions `𝔽₂ⁿ → ℂ` and operators are matrices indexed by `𝔽₂ⁿ`. The `k`-qubit logical space is
identified with `(ℂ²)^{⊗k}` through the logical Z basis, `|α⟩ ↦ |ᾱ⟩_Z` (the encoding isometry).
-/

noncomputable section

/-- `(−1)^t` for `t ∈ 𝔽₂`, as a complex number. -/
def sgn (t : ZMod 2) : ℂ := if t = 0 then 1 else -1

/-- Eq. (3): the computational-basis state `|b⟩`. -/
def ket {N : ℕ} (b : F2Vec N) : F2Vec N → ℂ := Pi.single b 1

/-- Eq. (4): `X(a) = ∏ⱼ Xⱼ^{aⱼ}`, which maps `|y⟩ ↦ |y + a⟩`. -/
def Xop {N : ℕ} (a : F2Vec N) : Matrix (F2Vec N) (F2Vec N) ℂ :=
  Matrix.of fun x y => if x = y + a then 1 else 0

/-- Eq. (4): `Z(b) = ∏ⱼ Zⱼ^{bⱼ}`, diagonal with `Z(b)|x⟩ = (−1)^{b·x}|x⟩`. -/
def Zop {N : ℕ} (b : F2Vec N) : Matrix (F2Vec N) (F2Vec N) ℂ :=
  Matrix.diagonal fun x => sgn (b ⬝ᵥ x)

variable {n mX mZ k : ℕ}

/-- Eq. (17): `|s, α⟩_Z = 2^{−m_X/2} Σ_y (−1)^{s·y} |α O_X + y H_X⟩`. For `s = 0` this is the
codeword `|ᾱ⟩_Z` of Eq. (11). -/
def ketSZ (C : CSSCode n mX mZ k) (s : F2Vec mX) (α : F2Vec k) : F2Vec n → ℂ :=
  ((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹ • ∑ y : F2Vec mX, sgn (s ⬝ᵥ y) • ket (α ᵥ* C.OX + y ᵥ* C.HX)

/-- Eq. (23): `|s, p⟩_X = 2^{−k/2} Σ_α (−1)^{α·p} |s, α⟩_Z`. For `s = 0` this is the logical
X basis state `|p̄⟩_X` of Eq. (14). -/
def ketSX (C : CSSCode n mX mZ k) (s : F2Vec mX) (p : F2Vec k) : F2Vec n → ℂ :=
  ((Real.sqrt 2 ^ k : ℝ) : ℂ)⁻¹ • ∑ α : F2Vec k, sgn (α ⬝ᵥ p) • ketSZ C s α

/-- Eq. (21): the syndrome projector `Π_s = Σ_α |s, α⟩_Z ⟨s, α|`. -/
def projS (C : CSSCode n mX mZ k) (s : F2Vec mX) : Matrix (F2Vec n) (F2Vec n) ℂ :=
  ∑ α : F2Vec k, vecMulVec (ketSZ C s α) (star (ketSZ C s α))

/-- `Π_Q = Π_0`, the projector onto the codespace (p. 4). -/
def projQ (C : CSSCode n mX mZ k) : Matrix (F2Vec n) (F2Vec n) ℂ := projS C 0

/-- Eq. (12): the logical Z operator `Z̄(u) = Z(u O_Z)`. -/
def Zbar (C : CSSCode n mX mZ k) (u : F2Vec k) : Matrix (F2Vec n) (F2Vec n) ℂ :=
  Zop (u ᵥ* C.OZ)

/-- Eq. (47): the coherent Z-rotation `U_θ = ⊗ⱼ e^{iθⱼZⱼ}`, diagonal in the computational basis
with `U_θ|b⟩ = ∏ⱼ e^{iθⱼ(−1)^{bⱼ}} |b⟩`. -/
def Utheta (θ : Fin n → ℝ) : Matrix (F2Vec n) (F2Vec n) ℂ :=
  Matrix.diagonal fun b => ∏ j, Complex.exp (Complex.I * (θ j : ℂ) * sgn (b j))

/-- Eq. (48): `δ = max_{j ∈ [n]} |tan(2θⱼ)|` (the supremum over the finite index set; `0` when
`n = 0`). -/
def deltaMax (θ : Fin n → ℝ) : ℝ := ⨆ j : Fin n, |Real.tan (2 * θ j)|

/-- Eq. (49): the transition amplitude `A_{s,u} = ⟨s, u|_X U_θ |0̄⟩_X`. -/
def amp (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (s : F2Vec mX) (u : F2Vec k) : ℂ :=
  star (ketSX C s u) ⬝ᵥ (Utheta θ *ᵥ ketSX C 0 0)

/-- Eq. (51): the transition probability `Q_{s,u} = |A_{s,u}|²`. -/
def Qprob (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (s : F2Vec mX) (u : F2Vec k) : ℝ :=
  Complex.normSq (amp C θ s u)

/-- Eqs. (53)–(54): `e : 𝔽₂^{m_X} → 𝔽₂ⁿ` is an admissible choice of recovery vectors for the
syndrome-dependent decision rule `f : 𝔽₂^{m_X} → 𝔽₂^k`: `e(s) H_Xᵀ = s` and `e(s) O_Xᵀ = f(s)` for
every syndrome `s`; the Pauli recovery is then `R^f_s = Z(e(s))`. -/
def IsRecoveryFor (C : CSSCode n mX mZ k) (f : F2Vec mX → F2Vec k) (e : F2Vec mX → F2Vec n) :
    Prop :=
  ∀ s, C.HX *ᵥ e s = s ∧ C.OX *ᵥ e s = f s

/-- Eq. (57): `û` is a maximum-likelihood decoder, i.e. `û(s) ∈ argmax_u Q_{s,u}` for every `s`
(any tie-breaking). -/
def IsMLDecoder (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (uhat : F2Vec mX → F2Vec k) : Prop :=
  ∀ s u, Qprob C θ s u ≤ Qprob C θ s (uhat s)

/-- Eq. (71): the Kraus operator `K_s = R_s Π_s U_θ Π_Q` on the `n`-qubit space, with recovery
`R_s = Z(e(s))`. -/
def krausOp (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (e : F2Vec mX → F2Vec n) (s : F2Vec mX) :
    Matrix (F2Vec n) (F2Vec n) ℂ :=
  Zop (e s) * projS C s * Utheta θ * projQ C

/-- The encoding isometry `V : (ℂ²)^{⊗k} → (ℂ²)^{⊗n}`, `V|α⟩ = |ᾱ⟩_Z` (identification of `Q` with
`(ℂ²)^{⊗k}`, p. 6). -/
def encoder (C : CSSCode n mX mZ k) : Matrix (F2Vec n) (F2Vec k) ℂ :=
  Matrix.of fun b α => ketSZ C 0 α b

/-- The Kraus operators of the logical channel on `(ℂ²)^{⊗k}`: `V† K_s V`. -/
def logicalKraus (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (e : F2Vec mX → F2Vec n)
    (s : F2Vec mX) : Matrix (F2Vec k) (F2Vec k) ℂ :=
  (encoder C)ᴴ * krausOp C θ e s * encoder C

/-- Sec. V, p. 8: the logical channel `Λ^f` (encode into the codespace, apply `U_θ`, measure the
syndrome, apply the recovery `Z(e(s))`), `Λ(ρ) = Σ_s (V†K_sV) ρ (V†K_sV)†`. With `e` admissible
for `f` (`IsRecoveryFor`) this is `Λ^f`; with `f = û` it is `Λ^{ML}`. -/
def logicalChannel (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (e : F2Vec mX → F2Vec n)
    (ρ : Matrix (F2Vec k) (F2Vec k) ℂ) : Matrix (F2Vec k) (F2Vec k) ℂ :=
  ∑ s : F2Vec mX, logicalKraus C θ e s * ρ * (logicalKraus C θ e s)ᴴ

/-- `id_R ⊗ Φ` for a map `Φ` on operators of `ℋ_A` (indexed by `ι`), acting on operators of
`ℋ_R ⊗ ℋ_A` (indexed by `ρ × ι`, reference first): `Φ` is applied to every block
`X_{r r'} = (⟨r| ⊗ I) X (|r'⟩ ⊗ I)`. -/
def idTensor {ι ρ : Type*} (Φ : Matrix ι ι ℂ → Matrix ι ι ℂ) (X : Matrix (ρ × ι) (ρ × ι) ℂ) :
    Matrix (ρ × ι) (ρ × ι) ℂ :=
  fun p p' => Φ (fun a a' => X (p.1, a) (p'.1, a')) p.2 p'.2

/-- Eq. (28): the maximally entangled vector `|Φ_q⟩ = q^{−1/2} Σ_a |a⟩_R |a⟩_A`, `q = |ι|`. -/
def maxEntVec (ι : Type*) [Fintype ι] [DecidableEq ι] : ι × ι → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ else 0

/-- Eq. (29): the entanglement fidelity
`F_e(Λ) = ⟨Φ_q| (id_R ⊗ Λ)(|Φ_q⟩⟨Φ_q|) |Φ_q⟩` (a real number for a channel; its real part). -/
def entFidelity {ι : Type*} [Fintype ι] [DecidableEq ι] (Λ : Matrix ι ι ℂ → Matrix ι ι ℂ) : ℝ :=
  (star (maxEntVec ι) ⬝ᵥ
    (idTensor Λ (vecMulVec (maxEntVec ι) (star (maxEntVec ι))) *ᵥ maxEntVec ι)).re

/-- Eq. (31): the diamond norm `‖Φ‖_⋄ = max_{‖X‖₁ = 1} ‖(id_R ⊗ Φ)(X)‖₁` over operators `X` on
`ℋ_R ⊗ ℋ_A` with `dim ℋ_R = dim ℋ_A`, `‖·‖₁` the trace norm (the published
`WildeQIT.traceNorm`). Written as a supremum; for a linear `Φ` on a nonzero space the set is
nonempty, bounded and its supremum is attained. -/
def diamondNorm {ι : Type} [Fintype ι] [DecidableEq ι] (Φ : Matrix ι ι ℂ → Matrix ι ι ℂ) : ℝ :=
  sSup {t : ℝ | ∃ X : Matrix (ι × ι) (ι × ι) ℂ,
    WildeQIT.traceNorm X = 1 ∧ t = WildeQIT.traceNorm (idTensor Φ X)}

end

end CoherentZThreshold


