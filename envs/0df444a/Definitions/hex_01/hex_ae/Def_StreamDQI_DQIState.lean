-- Prove2me | Definitions.hex_01.hex_ae.Def_StreamDQI_DQIState
-- name    : StreamDQI_DQIState
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:41.520086+00:00
-- url     : https://prove2.me/theorems/01ae0ab6-5e0f-5ff5-9040-b0a77e352c87
-- title:
--   The DQI states and maps of Sections 4.1 and 5.1: Fourier transform, h_i, Ψ, Φ = Π_d Ψ, V, p_u, B_t, E_t(s), d = ⌊τn⌋, isolated errors G_R, Π_R, V_R
-- statement:
--   Vectors in $(\mathbb C^\Sigma)^{\otimes n}$ are amplitude functions on $\Sigma^n$ (the error basis), vectors in $(\mathbb C^{\mathbb F_q})^{\otimes K}$ amplitude functions on $\mathbb F_q^K$; $\omega=e^{2\pi i/q}$.
--
--   - $F_q|c\rangle=q^{-1/2}\sum_e\omega^{-ec}|e\rangle$ (negative sign, p. 14), $F_\Sigma=F_q^{\otimes\ell}$.
--   - $g_i(z)=(1[z\in S_i]-\rho)/\sqrt{\rho(1-\rho)}$, $|h_i\rangle=|\Sigma|^{-1/2}\sum_zg_i(z)|z\rangle$, $|\hat h_i\rangle=F_\Sigma|h_i\rangle$ (4.3); $\theta=\lambda(1-|\Sigma|^{-2})$, $\beta=\tfrac12+\sqrt{\lambda(1-\lambda)}$.
--   - $|\Psi\rangle=\bigotimes_i(\sqrt{1-\theta}|0\rangle+\sqrt\theta|\hat h_i\rangle)$ (4.4), (5.1); $d=\lfloor n/4\rfloor-1$ (an integer, $-1$ at $q=3$) and $|\Phi\rangle=\Pi_d|\Psi\rangle$, $\Pi_d=\sum_{\mathrm{wt}(e)\le d}|e\rangle\langle e|$ (4.8).
--   - $V|e\rangle=(F_q^{-1})^{\otimes K}|G_He\rangle$ extended linearly to all $e$, i.e. $(V\psi)(u)=q^{-K/2}\sum_e\omega^{\langle u,G_He\rangle}\psi(e)$; $p_u=|\langle u|V|\Phi\rangle|^2$.
--   - $B_t=\{e:\mathrm{wt}(e)\le t\}$, $E_t(s)=\{e\in B_t:G_He=s\}$, $d=\lfloor\tau n\rfloor$ in Section 5; $H_Re=(G_He,e_R)$; isolated errors $G_R=\{e\in B_d:\text{no }e'\in B_{d+2}\setminus\{e\}\text{ with }H_Re'=H_Re\}$, $\Pi_R=\sum_{e\in G_R}|e\rangle\langle e|$; $V_R|e\rangle=q^{-(K+\ell r)/2}\sum_y\omega^{\langle y,H_Re\rangle}|y\rangle$ (5.7) with labels $y=(u,v)\in\mathbb F_q^K\times\Sigma^R$, extended linearly.
--   - `avgSubset n r f` is the average of $f(R)$ over the $r$-subsets $R\subseteq[n]$ (the expectation over a uniform $r$-subset).
--
--   **Formalization Note** The flattened $\mathbb F_q^{\ell r}$ of $e_R$ is indexed as $\Sigma^R$; the inner product is the same.
-- source:
--   arXiv:2610.01902v2, Section 3 (Fourier transform), p. 14; Section 4.1, (4.3)-(4.8), pp. 16-18; Section 5.1, (5.1), (5.7), pp. 20-23

import Mathlib
import Definitions.hex_80.hex_88.Def_StreamDQI_Hermite

set_option autoImplicit false

namespace StreamDQI

/-! The DQI states and maps of Sections 4.1 and 5.1 (arXiv:2610.01902v2, pp. 14, 16-18, 20-23).
Vectors in `(ℂ^Σ)^{⊗n}` are amplitude functions on `Σ^n` (the error basis `|e⟩`); vectors in
`(ℂ^{𝔽_q})^{⊗K}` are amplitude functions on `𝔽_q^K`. -/

/-- `ω^x` with `ω = e^{2πi/q}`, for `x ∈ 𝔽_q = ℤ/qℤ` (p. 14). -/
noncomputable def omegaPow (q : ℕ) (x : ZMod q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (q : ℂ))

/-- `⟨x, y⟩ = ∑_j x_j y_j ∈ 𝔽_q` on one block `Σ = 𝔽_q^ℓ` (p. 14). -/
def dotSym {q ℓ : ℕ} (x y : Sym q ℓ) : ZMod q := ∑ j : Fin ℓ, x j * y j

/-- The `ℓ²` norm of an amplitude vector. -/
noncomputable def l2norm {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ :=
  Real.sqrt (∑ x, ‖v x‖ ^ 2)

/-- `g_i(z) = (1[z ∈ S_i] − ρ)/√(ρ(1 − ρ))` ((4.3), p. 17). -/
noncomputable def gFun {q ℓ : ℕ} (S : Fin (q - 1) → Finset (Sym q ℓ)) (i : Fin (q - 1))
    (z : Sym q ℓ) : ℝ := by
  classical
  exact ((if z ∈ S i then 1 else 0) - rhoL q ℓ) / Real.sqrt (rhoL q ℓ * (1 - rhoL q ℓ))

/-- `|h_i⟩ = |Σ|^{−1/2} ∑_z g_i(z) |z⟩` ((4.3), p. 17). -/
noncomputable def hVec {q ℓ : ℕ} (S : Fin (q - 1) → Finset (Sym q ℓ)) (i : Fin (q - 1)) :
    Sym q ℓ → ℂ :=
  fun z => (((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ * gFun S i z : ℝ) : ℂ)

/-- The Fourier transform `F_Σ = F_q^{⊗ℓ}` with the negative-sign convention
`F_q |c⟩ = q^{−1/2} ∑_e ω^{−e c} |e⟩` (p. 14): `(F_Σ v)(e) = |Σ|^{−1/2} ∑_c ω^{−⟨e,c⟩} v(c)`. -/
noncomputable def fourierSym {q ℓ : ℕ} [Fact q.Prime] (v : Sym q ℓ → ℂ) : Sym q ℓ → ℂ :=
  fun e => (((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ : ℝ) : ℂ) * ∑ c : Sym q ℓ, omegaPow q (-(dotSym e c)) * v c

/-- `|ĥ_i⟩ = F_Σ |h_i⟩` (p. 17). -/
noncomputable def hHat {q ℓ : ℕ} [Fact q.Prime] (S : Fin (q - 1) → Finset (Sym q ℓ))
    (i : Fin (q - 1)) : Sym q ℓ → ℂ :=
  fourierSym (hVec S i)

/-- `θ = 4λρ(1 − ρ) = λ(1 − |Σ|^{−2})` (p. 18 and (5.1), p. 21). -/
noncomputable def thetaOf (q ℓ : ℕ) (lam : ℝ) : ℝ := lam * (1 - (((q : ℝ) ^ ℓ)⁻¹) ^ 2)

/-- `β = 1/2 + √(λ(1 − λ))` (pp. 18, 21). -/
noncomputable def betaOf (lam : ℝ) : ℝ := 1 / 2 + Real.sqrt (lam * (1 - lam))

/-- The product state `|Ψ⟩ = ⊗_i (√(1−θ) |0⟩ + √θ |ĥ_i⟩)` ((4.4), p. 17, and (5.1), p. 21), with
`θ = λ(1 − |Σ|^{−2})`: its amplitude on the error `e ∈ Σ^n`. -/
noncomputable def PsiState {q ℓ : ℕ} [Fact q.Prime] (lam : ℝ) (S : Fin (q - 1) → Finset (Sym q ℓ)) :
    (Fin (q - 1) → Sym q ℓ) → ℂ := by
  classical
  exact fun e => ∏ i : Fin (q - 1),
    (((Real.sqrt (1 - thetaOf q ℓ lam) : ℝ) : ℂ) * (if e i = 0 then 1 else 0) +
      ((Real.sqrt (thetaOf q ℓ lam) : ℝ) : ℂ) * hHat S i (e i))

/-- `d = ⌊n/4⌋ − 1 = ⌊(q − 1)/4⌋ − 1` ((4.8), p. 18), as an integer (it is `−1` for `q = 3`). -/
def dUnique (q : ℕ) : ℤ := ((q : ℤ) - 1) / 4 - 1

/-- The block-weight ball `B_t = {e ∈ Σ^n : wt(e) ≤ t}` (p. 21), for an integer radius `t`. -/
noncomputable def ball {q ℓ : ℕ} [Fact q.Prime] (t : ℤ) : Finset (Fin (q - 1) → Sym q ℓ) := by
  classical
  exact Finset.univ.filter fun e => (blockWt e : ℤ) ≤ t

/-- `|Φ⟩ = Π_d |Ψ⟩` with `Π_d = ∑_{wt(e) ≤ d} |e⟩⟨e|` and `d = ⌊n/4⌋ − 1` ((4.8), p. 18). -/
noncomputable def PhiState {q ℓ : ℕ} [Fact q.Prime] (lam : ℝ) (S : Fin (q - 1) → Finset (Sym q ℓ)) :
    (Fin (q - 1) → Sym q ℓ) → ℂ := by
  classical
  exact fun e => if (blockWt e : ℤ) ≤ dUnique q then PsiState lam S e else 0

/-- The linear map `V` extended to all errors, `V |e⟩ = (F_q^{−1})^{⊗K} |G_H e⟩`
((4.5), p. 17, and p. 18): `(V ψ)(u) = q^{−K/2} ∑_e ω^{⟨u, G_H e⟩} ψ(e)`, with `a_i = i` and
`K = ℓn/2`. -/
noncomputable def Vmap {q ℓ : ℕ} [Fact q.Prime] (ψ : (Fin (q - 1) → Sym q ℓ) → ℂ) :
    (Fin (Kdim q ℓ) → ZMod q) → ℂ :=
  fun u => (((Real.sqrt ((q : ℝ) ^ Kdim q ℓ))⁻¹ : ℝ) : ℂ) *
    ∑ e : Fin (q - 1) → Sym q ℓ,
      omegaPow q (∑ r, u r * GH (ℓ := ℓ) (Kdim q ℓ) (evalPt q) e r) * ψ e

/-- `p_u = |⟨u|V|Φ⟩|²` (Claim 4.2, p. 18). -/
noncomputable def pOut {q ℓ : ℕ} [Fact q.Prime] (lam : ℝ) (S : Fin (q - 1) → Finset (Sym q ℓ))
    (u : Fin (Kdim q ℓ) → ZMod q) : ℝ :=
  ‖Vmap (PhiState lam S) u‖ ^ 2

/-! ### Section 5.1: augmented syndromes and isolated errors -/

/-- `E_t(s) = {e ∈ B_t : G_H e = s}` (p. 21), for `a_i = i` and `K = ℓn/2`. -/
noncomputable def synList {q ℓ : ℕ} [Fact q.Prime] (t : ℤ) (s : Fin (Kdim q ℓ) → ZMod q) :
    Finset (Fin (q - 1) → Sym q ℓ) := by
  classical
  exact (ball t).filter fun e => GH (Kdim q ℓ) (evalPt q) e = s

/-- `d = ⌊τ n⌋` (p. 21). -/
noncomputable def dTau (τ : ℝ) (q : ℕ) : ℕ := ⌊τ * ((q : ℝ) - 1)⌋₊

/-- `H_R e = H_R e'`: the augmented syndromes `(G_H e, e_R)` agree (p. 21). -/
def augEq {q ℓ : ℕ} (R : Finset (Fin (q - 1))) (e e' : Fin (q - 1) → Sym q ℓ) : Prop :=
  GH (Kdim q ℓ) (evalPt q) e = GH (Kdim q ℓ) (evalPt q) e' ∧ ∀ i ∈ R, e i = e' i

/-- The isolated errors `G_R = {e ∈ B_d : no e' ∈ B_{d+2} ∖ {e} with H_R e' = H_R e}` (p. 21),
`d = ⌊τ n⌋`. -/
noncomputable def isoSet {q ℓ : ℕ} [Fact q.Prime] (τ : ℝ) (R : Finset (Fin (q - 1))) :
    Finset (Fin (q - 1) → Sym q ℓ) := by
  classical
  exact (ball (dTau τ q : ℤ)).filter fun e =>
    ∀ e' ∈ ball ((dTau τ q : ℤ) + 2), e' ≠ e → ¬ augEq R e' e

/-- `Π_R ψ` with `Π_R = ∑_{e ∈ G_R} |e⟩⟨e|` (p. 21). -/
noncomputable def projR {q ℓ : ℕ} [Fact q.Prime] (τ : ℝ) (R : Finset (Fin (q - 1)))
    (ψ : (Fin (q - 1) → Sym q ℓ) → ℂ) : (Fin (q - 1) → Sym q ℓ) → ℂ := by
  classical
  exact fun e => if e ∈ isoSet τ R then ψ e else 0

/-- The map `V_R` of (5.7), p. 23, extended linearly to all errors:
`V_R |e⟩ = q^{−(K+ℓr)/2} ∑_y ω^{⟨y, H_R e⟩} |y⟩`, `r = |R|`, with labels
`y = (u, v) ∈ 𝔽_q^K × (Σ^R ≅ 𝔽_q^{ℓr})` and `⟨y, H_R e⟩ = ⟨u, G_H e⟩ + ∑_{i∈R} ⟨v_i, e_i⟩`. -/
noncomputable def VRmap {q ℓ : ℕ} [Fact q.Prime] (R : Finset (Fin (q - 1)))
    (ψ : (Fin (q - 1) → Sym q ℓ) → ℂ) :
    (Fin (Kdim q ℓ) → ZMod q) × ({i // i ∈ R} → Sym q ℓ) → ℂ :=
  fun y => (((Real.sqrt ((q : ℝ) ^ (Kdim q ℓ + ℓ * R.card)))⁻¹ : ℝ) : ℂ) *
    ∑ e : Fin (q - 1) → Sym q ℓ,
      omegaPow q (∑ r, y.1 r * GH (ℓ := ℓ) (Kdim q ℓ) (evalPt q) e r +
        ∑ i : {i // i ∈ R}, dotSym (y.2 i) (e i)) * ψ e

/-- The average `E_R f(R)` over a uniform `r`-subset `R ⊆ [n]`. -/
noncomputable def avgSubset (n r : ℕ) (f : Finset (Fin n) → ℝ) : ℝ :=
  (∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard r, f R) / (n.choose r : ℝ)

end StreamDQI


