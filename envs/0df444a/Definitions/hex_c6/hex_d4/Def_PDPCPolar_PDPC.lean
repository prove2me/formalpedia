-- Prove2me | Definitions.hex_c6.hex_d4.Def_PDPCPolar_PDPC
-- name    : PDPCPolar_PDPC
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:16:28.876815+00:00
-- url     : https://prove2.me/theorems/c6d4ea56-92c2-5c76-8135-9c5de270f9a1
-- title:
--   PDPC channels (7), their output on $\sum_k\sqrt{p_k}|k\rangle|k\rangle$, $U^\prime$, $q_y$, $\theta_y$, symmetric $d$-ary PSCs, heralded mixtures, degradability and coherent information
-- statement:
--   A **pure discrete phase covariant (PDPC) channel** $N_B$ on $\mathbb C^d$ has the Stinespring isometry (7) $U_{BE}:|x\rangle_B|0\rangle_E\mapsto\sum_{y\in\mathbb F_d}\alpha_{x,y}|x-y\rangle_B|y\rangle_E$ with $\sum_y|\alpha_{x,y}|^2=1$ for every $x$ (`IsPDPC`). Its Kraus operators are $K_y=\sum_x\alpha_{x,y}|x-y\rangle\langle x|$, so $N(\rho)=\sum_yK_y\rho K_y^\dagger$ and the complementary channel is $N^c(\rho)_{y,y'}=\operatorname{Tr}(K_y\rho K_{y'}^\dagger)$. $N$ is **degradable** if some quantum channel $D$ satisfies $D\circ N=N^c$.
--
--   * $N^{\otimes n}$ has Kraus operators $K_{y_1}\otimes\dots\otimes K_{y_n}$; for a pure input $\chi$ on $R\otimes A^n$ with $R\cong(\mathbb C^d)^{\otimes n}$ the coherent information is $-H(R|B^n)$ of $(\mathrm{id}_R\otimes N^{\otimes n})(|\chi\rangle\langle\chi|)$, and $Q^1(N^{\otimes n})$ is the supremum of these values. `cohInfo` is the single-copy version with $A\cong\mathbb C^d$.
--   * $|\chi_p\rangle=\sum_k\sqrt{p_k}|k\rangle_A|k\rangle_B$; $|\sigma\rangle_{ABE}=U_{BE}|\chi_p\rangle|0\rangle_E$, i.e. $\sigma(a,b,e)=\sqrt{p_a}\,\alpha_{a,e}[b=a-e]$; $\sigma_{AB}=\operatorname{Tr}_E|\sigma\rangle\langle\sigma|$.
--   * $\rho_B(k)=\langle k|_A\sigma_{AB}|k\rangle_A$; $Z^x_A\sigma_{AB}Z^{-x}_A$; $U'_{AB}:|x\rangle|y\rangle\mapsto|x\rangle|x-y\rangle$ (p. 5).
--   * $q_y=\sum_kp_k|\alpha_{k,y}|^2$, $|\theta_y\rangle=q_y^{-1/2}\sum_k\sqrt{p_k}\alpha_{k,y}|k\rangle$, and the operator $\sum_yq_y|\theta_y\rangle\langle\theta_y|\otimes|y\rangle\langle y|$ of (8).
--   * The symmetric $d$-ary PSC $x\mapsto|\psi_x\rangle\langle\psi_x|$, $\psi_x=Z^x\theta$ (p. 6), and the heralded mixture $W(u)=\sum_hq_h|\psi^h_u\rangle\langle\psi^h_u|\otimes|h\rangle\langle h|$, $\psi^h_u=Z^u\theta_h$ (p. 10).
--
--   **Formalization Note.** For $q_y=0$ the paper defines no $\theta_y$; Lean's $0^{-1}=0$ makes $\theta_y=0$, so the term $q_y|\theta_y\rangle\langle\theta_y|$ of (8) is $0$, which is the reading of the zero-weight terms. The coherent information is evaluated on a purification with reference system of the same dimension as the input; every input state has such a purification and the value depends only on the input state.
-- source:
--   Mandal, Piveteau, Pfister, Renes, Efficient capacity-achieving entanglement generation with application to pure-loss Bosonic channels, arXiv:2610.03674v1, Sec. 2.4, Eqs. (7)-(11), pp. 5-6; Sec. 4.3, p. 10; Sec. 4.8, p. 14

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace PDPCPolar

/-!
# Pure discrete phase covariant (PDPC) channels, their outputs on `|χ⟩ = ∑_k √p_k |k⟩|k⟩`,
# symmetric `d`-ary pure-state channels, heralded mixtures, degradability and coherent information

arXiv:2610.03674v1, Sec. 2.4 (Eqs. (7)–(10), p. 5–6), Sec. 2.4 (Eqs. (11)–(12), p. 6),
Sec. 4.3 (p. 10), Sec. 4.8 (p. 14).

A PDPC channel `N_B` on `ℂ^d` has the Stinespring isometry (7)
`U_BE : |x⟩_B|0⟩_E ↦ ∑_{y ∈ F_d} α_{x,y} |x − y⟩_B |y⟩_E` with `∑_y |α_{x,y}|² = 1` for every `x`
(subtraction in `F_d`); its environment is `E ≅ ℂ^d`.

* `IsPDPC α`: the normalization `∑_y |α_{x,y}|² = 1`.
* `kraus α y = K_y = ∑_x α_{x,y} |x − y⟩⟨x|` (one Kraus operator per environment value `y`), so
  `N(ρ) = Tr_E UρU† = ∑_y K_y ρ K_y†` (`channel`) and the complementary channel is
  `N^c(ρ)_{y,y'} = Tr_B[UρU†]_{y,y'} = Tr(K_y ρ K_{y'}†)` (`compl`).
* `IsDegradable α`: there is a channel `D` (Kraus form, the published `WildeQIT.QChannel`) with
  `D ∘ N = N^c`.
* `chanPow α n` is `N^{⊗n}` on `(ℂ^d)^{⊗n}` (Kraus operators `K_{y_1} ⊗ ⋯ ⊗ K_{y_n}`),
  `ampPow α n X = (id_R ⊗ N^{⊗n})(X)` on a reference system `R` (left factor).
* `cohInfoPow α n χ = −H(R|B^n)_σ` for `σ = (id_R ⊗ N^{⊗n})(|χ⟩⟨χ|)`, a pure input `χ` on
  `R × A^n` with `R ≅ (ℂ^d)^{⊗n}` (every input state has such a purification and the value depends
  only on the input state). `Q1Set α n` is the set of these values over unit vectors `χ`, and
  `Q1 α n = Q¹(N^{⊗n})` its supremum (the maximal coherent information).
* `sigmaVec α p` is `|σ⟩_ABE = U_BE |χ⟩_AB |0⟩_E` with `|χ⟩ = ∑_k √p_k |k⟩_A|k⟩_B`, i.e.
  `σ(a, b, e) = √p_a α_{a,e} [b = a − e]`; `sigmaAB α p = Tr_E |σ⟩⟨σ|` (`traceOutE`).
* `rhoB σ k = ⟨k|_A σ_AB |k⟩_A` (p. 5).
* `zConjA x σ = Z^x_A σ_AB Z^{−x}_A`; `uPrime` is `U′_AB : |x⟩_A|y⟩_B ↦ |x⟩_A|x − y⟩_B`.
* `qWeight α p y = q_y = ∑_k p_k |α_{k,y}|²`, `theta α p y = q_y^{−1/2} ∑_k √p_k α_{k,y} |k⟩`
  (a unit vector when `q_y ≠ 0`; for `q_y = 0` Lean's `0⁻¹ = 0` gives `θ_y = 0`, so the term
  `q_y |θ_y⟩⟨θ_y|` of (8) is `0`, the paper's reading of the zero-weight terms).
* `pscState θ x = |ψ_x⟩⟨ψ_x|` with `ψ_x = Z^x θ`: the symmetric `d`-ary PSC `x ↦ |ψ_x⟩⟨ψ_x|`.
* `heralded q θ u = ∑_h q_h |ψ^h_u⟩⟨ψ^h_u| ⊗ |h⟩⟨h|` with `ψ^h_u = Z^u θ_h` (output system
  `ℂ^d ⊗ ℂ^η`, herald `h ∈ η`).
-/

variable {d : ℕ} [NeZero d]

/-- Normalization of the PDPC coefficients (7): `∑_y |α_{x,y}|² = 1` for every `x`. -/
def IsPDPC (α : ZMod d → ZMod d → ℂ) : Prop := ∀ x, ∑ y, ‖α x y‖ ^ 2 = 1

/-- The Kraus operator `K_y = ∑_x α_{x,y} |x − y⟩⟨x|` of the PDPC channel (7). -/
def kraus (α : ZMod d → ZMod d → ℂ) (y : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  fun b x => if b = x - y then α x y else 0

/-- `N(ρ) = Tr_E U ρ U† = ∑_y K_y ρ K_y†`. -/
def channel (α : ZMod d → ZMod d → ℂ) (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    Matrix (ZMod d) (ZMod d) ℂ :=
  ∑ y, kraus α y * ρ * (kraus α y)ᴴ

/-- The complementary channel `N^c(ρ) = Tr_B U ρ U†`, `N^c(ρ)_{y,y'} = Tr(K_y ρ K_{y'}†)`
(environment basis `|y⟩_E` of (7)). -/
def compl (α : ZMod d → ZMod d → ℂ) (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    Matrix (ZMod d) (ZMod d) ℂ :=
  fun y y' => (kraus α y * ρ * (kraus α y')ᴴ).trace

/-- Degradability: some channel `D : L(ℂ^d_B) → L(ℂ^d_E)` satisfies `D ∘ N = N^c`. -/
def IsDegradable (α : ZMod d → ZMod d → ℂ) : Prop :=
  ∃ D : WildeQIT.QChannel (ZMod d) (ZMod d), ∀ ρ, D.apply (channel α ρ) = compl α ρ

/-- Kraus operator `K_{y^n} = K_{y_1} ⊗ ⋯ ⊗ K_{y_n}` of `N^{⊗n}`. -/
def krausPow (α : ZMod d → ZMod d → ℂ) (n : ℕ) (y : Fin n → ZMod d) :
    Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ :=
  fun b a => ∏ t, kraus α (y t) (b t) (a t)

/-- `(id_R ⊗ N^{⊗n})(X)` for an operator `X` on `R × A^n` (reference `R` on the left). -/
def ampPow (α : ZMod d → ZMod d → ℂ) (n : ℕ) {R : Type} (X : Matrix (R × (Fin n → ZMod d))
    (R × (Fin n → ZMod d)) ℂ) : Matrix (R × (Fin n → ZMod d)) (R × (Fin n → ZMod d)) ℂ :=
  fun rb rb' => ∑ y : Fin n → ZMod d, ∑ a : Fin n → ZMod d, ∑ a' : Fin n → ZMod d,
    krausPow α n y rb.2 a * X (rb.1, a) (rb'.1, a') * star (krausPow α n y rb'.2 a')

/-- Coherent information `−H(R|B^n)_σ`, `σ = (id_R ⊗ N^{⊗n})(|χ⟩⟨χ|)`, of a pure input `χ` on
`R × A^n` with `R ≅ (ℂ^d)^{⊗n}`. -/
def cohInfoPow (α : ZMod d → ZMod d → ℂ) (n : ℕ)
    (χ : (Fin n → ZMod d) × (Fin n → ZMod d) → ℂ) : ℝ :=
  negCondEnt (ampPow α n (pureDens χ))

/-- The coherent informations of `N^{⊗n}` over all pure inputs. -/
def Q1Set (α : ZMod d → ZMod d → ℂ) (n : ℕ) : Set ℝ :=
  {I | ∃ χ : (Fin n → ZMod d) × (Fin n → ZMod d) → ℂ, IsUnitVec χ ∧ I = cohInfoPow α n χ}

/-- `Q¹(N^{⊗n}) = max_χ −H(R|B^n)`: the supremum of `Q1Set α n` (nonempty and bounded above). -/
def Q1 (α : ZMod d → ZMod d → ℂ) (n : ℕ) : ℝ := sSup (Q1Set α n)

/-- The single-copy coherent information `−H(A|B)_σ`, `σ = (id_A ⊗ N_B)(|χ⟩⟨χ|)`, of a pure input
`|χ⟩_AB` with `A ≅ ℂ^d`. -/
def cohInfo (α : ZMod d → ZMod d → ℂ) (χ : ZMod d × ZMod d → ℂ) : ℝ :=
  negCondEnt (fun ab ab' => ∑ y, ∑ x, ∑ x',
    kraus α y ab.2 x * pureDens χ (ab.1, x) (ab'.1, x') * star (kraus α y ab'.2 x'))

/-- The input `|χ_p⟩_AB = ∑_k √p_k |k⟩_A |k⟩_B`. -/
def chiP (p : ZMod d → ℝ) : ZMod d × ZMod d → ℂ :=
  fun ab => if ab.1 = ab.2 then (Real.sqrt (p ab.1) : ℂ) else 0

/-- `|σ⟩_ABE = U_BE |χ_p⟩_AB |0⟩_E`: `σ(a, b, e) = √p_a α_{a,e} [b = a − e]`. -/
def sigmaVec (α : ZMod d → ZMod d → ℂ) (p : ZMod d → ℝ) : ZMod d × ZMod d × ZMod d → ℂ :=
  fun abe => if abe.2.1 = abe.1 - abe.2.2 then (Real.sqrt (p abe.1) : ℂ) * α abe.1 abe.2.2 else 0

/-- `σ_AB = Tr_E |σ⟩⟨σ|` for a vector `σ` on `A × B × E`. -/
def traceOutE {α β ε : Type} [Fintype ε] (σ : α × β × ε → ℂ) : Matrix (α × β) (α × β) ℂ :=
  fun ab ab' => ∑ e, σ (ab.1, ab.2, e) * star (σ (ab'.1, ab'.2, e))

/-- `σ_AB = N_B[χ_AB]` for the PDPC channel with coefficients `α` and `|χ⟩ = ∑_k √p_k |k⟩|k⟩`. -/
def sigmaAB (α : ZMod d → ZMod d → ℂ) (p : ZMod d → ℝ) :
    Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ :=
  traceOutE (sigmaVec α p)

/-- `ρ_B(k) = ⟨k|_A σ_AB |k⟩_A` (unnormalized, p. 5). -/
def rhoB {β : Type} (σ : Matrix (ZMod d × β) (ZMod d × β) ℂ) (k : ZMod d) : Matrix β β ℂ :=
  fun b b' => σ (k, b) (k, b')

/-- `Z^x_A σ_AB Z^{−x}_A`. -/
def zConjA {β : Type} (x : ZMod d) (σ : Matrix (ZMod d × β) (ZMod d × β) ℂ) :
    Matrix (ZMod d × β) (ZMod d × β) ℂ :=
  fun ab ab' => omegaPow (x * ab.1) * σ ab ab' * omegaPow (-(x * ab'.1))

/-- `U′_AB : |x⟩_A |y⟩_B ↦ |x⟩_A |x − y⟩_B`. -/
def uPrime : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ :=
  fun ab xy => if ab.1 = xy.1 ∧ ab.2 = xy.1 - xy.2 then 1 else 0

/-- `q_y = ∑_k p_k |α_{k,y}|²`. -/
def qWeight (α : ZMod d → ZMod d → ℂ) (p : ZMod d → ℝ) (y : ZMod d) : ℝ :=
  ∑ k, p k * ‖α k y‖ ^ 2

/-- `|θ_y⟩ = q_y^{−1/2} ∑_k √p_k α_{k,y} |k⟩` (p. 5). -/
def theta (α : ZMod d → ZMod d → ℂ) (p : ZMod d → ℝ) (y : ZMod d) : ZMod d → ℂ :=
  fun k => ((Real.sqrt (qWeight α p y))⁻¹ : ℂ) * ((Real.sqrt (p k) : ℂ) * α k y)

/-- `|θ⟩⟨θ| ⊗ |y⟩⟨y|` summed with weights: `∑_y q_y |θ_y⟩⟨θ_y|_A ⊗ |y⟩⟨y|_B`, the middle factor of
(8). -/
def heraldedCore (α : ZMod d → ZMod d → ℂ) (p : ZMod d → ℝ) :
    Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ :=
  ∑ y, (qWeight α p y : ℂ) • (pureDens (theta α p y) ⊗ₖ pureDens (Pi.single y (1 : ℂ)))

/-- The output `|ψ_x⟩⟨ψ_x|`, `ψ_x = Z^x θ`, of the symmetric `d`-ary PSC with state `θ` (p. 6). -/
def pscState (θ : ZMod d → ℂ) (x : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  pureDens (zPow x *ᵥ θ)

/-- Heralded mixture of symmetric `d`-ary PSCs (p. 10):
`W(u) = ∑_h q_h |ψ^h_u⟩⟨ψ^h_u| ⊗ |h⟩⟨h|`, `ψ^h_u = Z^u θ_h`, on `ℂ^d ⊗ ℂ^η`. -/
def heralded {η : Type} [Fintype η] [DecidableEq η] (q : η → ℝ) (θ : η → ZMod d → ℂ)
    (u : ZMod d) : Matrix (ZMod d × η) (ZMod d × η) ℂ :=
  ∑ h, (q h : ℂ) • (pscState (θ h) u ⊗ₖ pureDens (Pi.single h (1 : ℂ)))

end PDPCPolar


