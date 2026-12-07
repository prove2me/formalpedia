-- Prove2me | Definitions.hex_0f.hex_8e.Def_OpCharQT_Qudit
-- name    : OpCharQT_Qudit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:22.253166+00:00
-- url     : https://prove2.me/theorems/0f8e914b-924e-5394-97bd-f5a95b51a1d6
-- title:
--   The qudit group generator experiment and its Condition 1
-- statement:
--   1. Generalized Paulis $Z|q\rangle=\omega^q|q\rangle$, $X|q\rangle=|q\oplus_d1\rangle$, $\omega=e^{2\pi i/d}$, and Weyl operators $w_{p,q}=Z^pX^q$ (Eq. (19), $n=1$), indexed by $\mathbb Z_d^2$; $w_{0,0}=\mathbb 1$.
--   2. The quantum realization (Sec. VI C 1): $|\Phi^+_d\rangle=d^{-1/2}\sum_k|kk\rangle$; Alice's and Bob's observables $w_{p,q}$; Erwin's bases $\{(w_{p,q}\xi_r^\dagger\otimes\mathbb 1)|\Phi^+_d\rangle\}$ with $\xi_0=\mathbb 1$ and unitaries $\xi_1,\xi_2$; expectation values of the non-Hermitian $w_{p,q}$ by Eq. (20). Its conditional correlation matrices are $(C^{(r)}_\mu)_{st}=d^2\langle\Phi^+_d\Phi^+_d|w_s\otimes\Pi_{r,\mu}\otimes w_t|\Phi^+_d\Phi^+_d\rangle$.
--   3. Correction matrices, the adjoint action of the Weyl operators on the Weyl basis (regular representations of $\mathbb Z_d\times\mathbb Z_d$): $K^L_\mu=\mathrm{diag}_s(\omega^{pq'+qp'})$ on Alice's side and $K^R_\mu=\mathrm{diag}_s(\omega^{pq'-qp'})$ on Bob's side, for $\mu=(p,q)$, $s=(p',q')$.
--   4. The qudit data model in a GPT: for each setting $s\ne(0,0)$ Alice has effects $e^{(s)}_a$ ($a\in\mathbb Z_d$) and complex weights $\alpha^{(s)}_a$, Bob likewise; correlations $L(A_s\otimes B_t)=\sum_{a,b}\alpha^{(s)}_a\beta^{(t)}_bL(e^{(s)}_a)(f^{(t)}_b)$ (Eq. (20)), the index $(0,0)$ standing for the unit; teleportation chains and probabilities as in the qubit case.
--   5. The qudit Condition 1 (form Eq. (8)): $\hat\rho(A_s)(B_t)=(C^{(0)}_{00})_{st}$ and $\Lambda^{(\vec\zeta)}_{\vec\mu}\hat\rho(A_s)(B_t)=p(\vec\mu|\vec\zeta)(K^L_{\vartheta(\vec m_1)}C^{(r)}_\mu K^R_{\vartheta(\vec m_2)})_{st}$, $\vartheta$ the sum in $\mathbb Z_d^2$.
--
--   These objects make precise the qudit hierarchy that the paper describes as "structurally identical to the qubit case" (Sec. VI C 2).
--
--   **Formalization Note** The correction matrices are those produced by the qudit realization (checked numerically for $d=3$ with up to three Erwins and random unitaries $\xi_1,\xi_2$); for $d=2$ both reduce to the $\pm1$ diagonal matrices $K_\mu$.
-- source:
--   Dmello, Xu, Renou, Gross, An operational characterization of finite-dimensional quantum theory, arXiv:2610.03694v2, Sec. VI A (Eqs. (19)-(20)), p. 13; Sec. VI C, pp. 14-15

import Mathlib

set_option autoImplicit false

/-!
# The qudit group generator experiment and its teleportation hierarchy

arXiv:2610.03694v2, Sec. VI A (p. 13) and Sec. VI C (pp. 14–15).

* Generalized Paulis `Z|q⟩ = ωᵠ|q⟩`, `X|q⟩ = |q ⊕_d 1⟩`, `ω = e^{2πi/d}`, and Weyl operators
  `w_{p,q} = Zᵖ Xᵠ` (Eq. (19), `n = 1`), indexed by `ℤ_d²`; `w_{0,0} = 1`.
* Quantum realization (Sec. VI C 1): `|Φ⁺_d⟩ = d^{-1/2} ∑_k |kk⟩`, Alice's and Bob's observables
  `w_{p,q}`, Erwin's bases `{(w_{p,q} ξ_r† ⊗ 1)|Φ⁺_d⟩}` with `ξ₀ = 1` and unitaries `ξ₁, ξ₂`;
  expectation values of non-Hermitian observables are computed by Eq. (20).
* The conditional correlation matrices `C⁽ʳ⁾_μ` of that realization (indices `s, t ∈ ℤ_d²`,
  `(0,0)` the unit) and the correction matrices of the qudit teleportation protocol, the adjoint
  action of the Weyl operators on the Weyl basis (a regular representation of `ℤ_d × ℤ_d`):
  on Alice's side `K^L_μ = diag(ω^{pq'+qp'})`, on Bob's side `K^R_μ = diag(ω^{pq'−qp'})` for
  `μ = (p, q)`, `s = (p', q')` (both reduce to the qubit `K_μ` for `d = 2`).
* The qudit data model: in a GPT, setting `s ≠ (0,0)` of Alice is a `d`-outcome measurement
  `{e⁽ˢ⁾_a}` whose expectation is taken with complex weights `α⁽ˢ⁾_a` as in Eq. (20).
-/

noncomputable section

namespace OpCharQT

open Matrix Complex

/-- The qudit index set `ℤ_d²`. -/
abbrev Qd (d : ℕ) := ZMod d × ZMod d

variable (d : ℕ) [NeZero d]

/-- `ω = e^{2πi/d}`. -/
def omegaD : ℂ := Complex.exp (2 * Real.pi * I / d)

/-- The clock operator `Z|q⟩ = ωᵠ|q⟩`. -/
def clockZ : Matrix (ZMod d) (ZMod d) ℂ := Matrix.diagonal fun q => omegaD d ^ q.val

/-- The shift operator `X|q⟩ = |q ⊕_d 1⟩`. -/
def shiftX : Matrix (ZMod d) (ZMod d) ℂ := fun i j => if i = j + 1 then 1 else 0

/-- The Weyl operator `w_{p,q} = Zᵖ Xᵠ` (Eq. (19), `n = 1`). -/
def weyl (s : Qd d) : Matrix (ZMod d) (ZMod d) ℂ := clockZ d ^ s.1.val * shiftX d ^ s.2.val

/-- `|Φ⁺_d⟩ = d^{-1/2} ∑_k |kk⟩`. -/
def bellD (i j : ZMod d) : ℂ := if i = j then ((Real.sqrt d)⁻¹ : ℝ) else 0

/-- `ξ₀ = 1, ξ₁, ξ₂`. -/
def xiD (ξ₁ ξ₂ : Matrix (ZMod d) (ZMod d) ℂ) (r : Fin 3) : Matrix (ZMod d) (ZMod d) ℂ :=
  ![1, ξ₁, ξ₂] r

/-- Erwin's measurement vector `(w_μ ξ_r† ⊗ 1)|Φ⁺_d⟩`. -/
def quditErwinVec (ξ₁ ξ₂ : Matrix (ZMod d) (ZMod d) ℂ) (r : Fin 3) (μ : Qd d) (b c : ZMod d) :
    ℂ :=
  ∑ b' : ZMod d, (weyl d μ * (xiD d ξ₁ ξ₂ r)ᴴ) b b' * bellD d b' c

/-- `⟨Φ⁺_d Φ⁺_d| X ⊗ |χ⟩⟨χ| ⊗ Y |Φ⁺_d Φ⁺_d⟩` for Erwin's vector `χ` of setting `r`, outcome `μ`;
by Eq. (20) this is the probability of `μ` times the conditional value `⟨X ⊗ Y⟩`. -/
def quditExpect (ξ₁ ξ₂ : Matrix (ZMod d) (ZMod d) ℂ) (r : Fin 3) (μ : Qd d)
    (X Y : Matrix (ZMod d) (ZMod d) ℂ) : ℂ :=
  ∑ a : ZMod d, ∑ b : ZMod d, ∑ c : ZMod d, ∑ e : ZMod d,
  ∑ a' : ZMod d, ∑ b' : ZMod d, ∑ c' : ZMod d, ∑ e' : ZMod d,
    star (bellD d a b * bellD d c e) * X a a' *
      (quditErwinVec d ξ₁ ξ₂ r μ b c * star (quditErwinVec d ξ₁ ξ₂ r μ b' c')) * Y e e' *
      (bellD d a' b' * bellD d c' e')

/-- The conditional correlation matrix `(C⁽ʳ⁾_μ)_{st} = ⟨w_s ⊗ w_t⟩_{r,μ}` of the qudit
realization (Sec. VI C 1), conditioned on Erwin's outcome `μ`, whose probability in quantum
mechanics is `1/d²` (Eq. (58) of [13], quoted in App. IX A). -/
def Cq (ξ₁ ξ₂ : Matrix (ZMod d) (ZMod d) ℂ) (r : Fin 3) (μ : Qd d) : Matrix (Qd d) (Qd d) ℂ :=
  fun s t => (d : ℂ) ^ 2 * quditExpect d ξ₁ ξ₂ r μ (weyl d s) (weyl d t)

/-- The correction matrix on Alice's side, `K^L_μ = diag_s(ω^{pq'+qp'})`, `μ = (p,q)`,
`s = (p',q')`. -/
def KL (μ : Qd d) : Matrix (Qd d) (Qd d) ℂ :=
  Matrix.diagonal fun s => omegaD d ^ (μ.1 * s.2 + μ.2 * s.1).val

/-- The correction matrix on Bob's side, `K^R_μ = diag_s(ω^{pq'−qp'})`. -/
def KR (μ : Qd d) : Matrix (Qd d) (Qd d) ℂ :=
  Matrix.diagonal fun s => omegaD d ^ (μ.1 * s.2 - μ.2 * s.1).val

/-- The data of an instance of the qudit group generator experiment in a GPT (Sec. VI C). -/
structure QInstance (VA W : Type*) [NormedAddCommGroup VA] [NormedSpace ℝ VA]
    [NormedAddCommGroup W] [NormedSpace ℝ W] where
  /-- Alice's unit. -/
  oneA : VA
  /-- Bob's unit. -/
  oneB : W →L[ℝ] ℝ
  /-- Alice's effects `e⁽ˢ⁾_a` for setting `s` and outcome `a ∈ ℤ_d`. -/
  eA : Qd d → ZMod d → VA
  /-- Alice's outcome weights `α⁽ˢ⁾_a` (Eq. (20)). -/
  αA : Qd d → ZMod d → ℂ
  /-- Bob's effects `f⁽ᵗ⁾_b`. -/
  fB : Qd d → ZMod d → (W →L[ℝ] ℝ)
  /-- Bob's outcome weights `β⁽ᵗ⁾_b`. -/
  βB : Qd d → ZMod d → ℂ
  /-- The bipartite preparation `ρ̂ : VA → W`. -/
  ρ : VA →L[ℝ] W
  /-- Erwin's effects `ϕ̂⁽ʳ⁾_μ : W → VA`, `μ ∈ ℤ_d²`. -/
  φ : Fin 3 → Qd d → (W →L[ℝ] VA)

namespace QInstance

variable {d}
variable {VA W : Type*} [NormedAddCommGroup VA] [NormedSpace ℝ VA] [NormedAddCommGroup W]
  [NormedSpace ℝ W] (I : QInstance d VA W)

/-- The chain of teleportation maps `Λ^{(r_N)}_{μ_N} ⋯ Λ^{(r_1)}_{μ_1}`, `Λ = ρ̂ ϕ̂`. -/
def chain : List (Fin 3 × Qd d) → (W →L[ℝ] W)
  | [] => 1
  | x :: l => chain l * I.ρ.comp (I.φ x.1 x.2)

/-- `p(μ⃗|r⃗) := Λ^{(r⃗)}_{μ⃗} ρ̂(1)(1)`. -/
def prob (l : List (Fin 3 × Qd d)) : ℝ := I.oneB (I.chain l (I.ρ I.oneA))

/-- Zero-padded settings `0_{n₁} ∘ r ∘ 0_{n₂}` with outcomes `m₁ ∘ μ ∘ m₂`. -/
def zp (m₁ : List (Qd d)) (r : Fin 3) (μ : Qd d) (m₂ : List (Qd d)) : List (Fin 3 × Qd d) :=
  m₁.map (fun a => ((0 : Fin 3), a)) ++ (r, μ) :: m₂.map (fun a => ((0 : Fin 3), a))

/-- The complex correlation `L(A_s ⊗ B_t) = ∑_{a,b} α⁽ˢ⁾_a β⁽ᵗ⁾_b L(e⁽ˢ⁾_a)(f⁽ᵗ⁾_b)` of a
bipartite map `L : VA → W` (Eq. (20)); the index `(0,0)` stands for the unit. -/
def corr (L : VA →L[ℝ] W) (s t : Qd d) : ℂ :=
  let bPart : VA → ℂ := fun x =>
    if t = 0 then ((I.oneB (L x) : ℝ) : ℂ)
    else ∑ b : ZMod d, I.βB t b * ((I.fB t b (L x) : ℝ) : ℂ)
  if s = 0 then bPart I.oneA else ∑ a : ZMod d, I.αA s a * bPart (I.eA s a)

/-- Erwin's effects form a measurement for each setting: `∑_μ ϕ⁽ʳ⁾_μ = 1 ⊗ 1`. -/
def MeasCond : Prop := ∀ r : Fin 3, ∑ μ : Qd d, I.φ r μ = I.oneB.smulRight I.oneA

/-- The qudit Condition 1 in the unconditional form Eq. (8): `T₀` reproduces `C⁽⁰⁾₀₀`, and for
every zero-padded setting the loop reproduces `p(μ⃗|ζ) K^L_{ϑ(m₁)} C⁽ʳ⁾_μ K^R_{ϑ(m₂)}`, with
`ϑ` the sum in `ℤ_d²`. -/
def Condition1 (ξ₁ ξ₂ : Matrix (ZMod d) (ZMod d) ℂ) : Prop :=
  (∀ s t : Qd d, I.corr I.ρ s t = Cq d ξ₁ ξ₂ 0 0 s t) ∧
  ∀ (m₁ : List (Qd d)) (r : Fin 3) (μ : Qd d) (m₂ : List (Qd d)) (s t : Qd d),
    I.corr ((I.chain (zp m₁ r μ m₂)).comp I.ρ) s t =
      (I.prob (zp m₁ r μ m₂) : ℂ) * (KL d m₁.sum * Cq d ξ₁ ξ₂ r μ * KR d m₂.sum) s t

end QInstance

end OpCharQT


