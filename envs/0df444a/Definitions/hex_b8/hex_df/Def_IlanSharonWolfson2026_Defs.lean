-- Prove2me | Definitions.hex_b8.hex_df.Def_IlanSharonWolfson2026_Defs
-- name    : IlanSharonWolfson2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:30:59.095162+00:00
-- url     : https://prove2.me/theorems/b8df9c2c-8e79-5ad5-890d-607da96a9c9a
-- title:
--   GHZ phase carriers, phase keys reused on $t$ copies, the eavesdropper's state $\sigma_t(\varphi)$, $d_0$, survival factor, key moments, entropy, trace distance
-- statement:
--   A carrier of $g$ qubits holds the message phase $\varphi$ as $|\psi_{g,\varphi}\rangle=(|0\cdots0\rangle+e^{i\varphi}|1\cdots1\rangle)/\sqrt2$; Config $t\,g$ indexes the computational basis of $t$ carriers, copies $t\,g\,\varphi$ is the amplitude vector of $|\psi_{g,\varphi}\rangle^{\otimes t}$. Key $k$ (weight $p_k$, angle $\alpha_k$) applies $\mathrm{diag}(1,e^{i\alpha_k})$ to every qubit (keyOp). sigmaKey $p\,\alpha\,t\,g\,\varphi=\sum_kp_k\,V_k^{\otimes tg}\,|\psi_{g,\varphi}\rangle\langle\psi_{g,\varphi}|^{\otimes t}\,V_k^{\dagger\otimes tg}$ is the eavesdropper's state when one key encrypts all $t$ copies; sigma $K\,t\,g\,\varphi$ is the cyclic key $p_a=1/K$, $\alpha_a=2\pi a/K$, $a<K$. $d_0=K/\gcd(K,g)$. survival $K\,\mu=\frac1K\sum_{a<K}\zeta^{a\mu}$, $\zeta=e^{2\pi i/K}$. moment $p\,\alpha\,g\,q=\hat\mu(q)=\sum_kp_kz_k^q$ with $z_k=e^{ig\alpha_k}$. Hides $p\,\alpha\,t\,g$: $\sigma_t(\varphi)$ is the same matrix for all real $\varphi$. entropy $p=-\sum_kp_k\log_2p_k$. traceDist $\rho\,\sigma=\frac12\sum_i|\lambda_i(\rho-\sigma)|$ for Hermitian $\rho-\sigma$.
-- source:
--   M. Ilan, N. Sharon, I. Wolfson, Perfect Secrecy under Quantum Key Reuse: Copy Thresholds, Onset, and Noise, arXiv:2612.05730v1 (2026), Definitions 2.0.6 to 2.0.8 and 2.0.11, Lemma 3.0.2, Theorem 5.1.4

import Mathlib

/-!
# Definitions for Ilan, Sharon and Wolfson (2026), perfect secrecy under quantum key reuse

Source: Michael Ilan, Nir Sharon, Ira Wolfson, *Perfect Secrecy under Quantum Key Reuse: Copy
Thresholds, Onset, and Noise*, arXiv:2612.05730v1 (2026), Sections 2 to 5.2. Only the mathematical
statements are formalized.

The `t` copies of a `g`-qubit carrier live on `t g` qubits. A computational basis string is
`x : Fin t → Fin g → Bool` (`x c i` is qubit `i` of carrier `c`, `true` meaning `|1⟩`); states are
vectors and operators are matrices indexed by these strings. A phase key with labels `Fin M`,
weights `p k` and angles `α k` applies `diag(1, e^{i α_k})` to every one of the `t g` qubits; the
cyclic key of Definition 2.0.3 is the uniform key on `K` labels with `α_a = 2π a / K`.
-/

open Complex Matrix

namespace IlanSharonWolfson2026

/-- Basis strings of `t` carriers of `g` qubits each. -/
abbrev Config (t g : ℕ) := Fin t → Fin g → Bool

/-- The carrier `|ψ_{g,φ}⟩ = (|0…0⟩ + e^{iφ} |1…1⟩)/√2` on `g` qubits (Definition 2.0.1). -/
noncomputable def carrier (g : ℕ) (φ : ℝ) (y : Fin g → Bool) : ℂ :=
  if y = fun _ => false then 1 / Real.sqrt 2
  else if y = fun _ => true then exp (φ * I) / Real.sqrt 2 else 0

/-- `|ψ_{g,φ}⟩^{⊗t}`: the amplitude of a string is the product of its carriers' amplitudes. -/
noncomputable def copies (t g : ℕ) (φ : ℝ) (x : Config t g) : ℂ :=
  ∏ c, carrier g φ (x c)

/-- The rank-one projector `|v⟩⟨v|`. -/
def pureState {X : Type*} (v : X → ℂ) : Matrix X X ℂ := Matrix.vecMulVec v (star v)

/-- `diag(1, e^{iα})^{⊗ t g}`: every qubit in state `|1⟩` picks up the phase `e^{iα}`. -/
noncomputable def keyOp (t g : ℕ) (α : ℝ) : Matrix (Config t g) (Config t g) ℂ :=
  Matrix.diagonal fun x => ∏ c, ∏ i, if x c i then exp (α * I) else 1

/-- The state held by the eavesdropper for a phase key with weights `p` and angles `α`:
`∑_k p_k V_k^{⊗tg} |ψ_{g,φ}⟩⟨ψ_{g,φ}|^{⊗t} V_k^{†⊗tg}` (Definitions 2.0.6, 2.0.7; Theorem 5.1.4). -/
noncomputable def sigmaKey {M : ℕ} (p : Fin M → ℝ) (α : Fin M → ℝ) (t g : ℕ) (φ : ℝ) :
    Matrix (Config t g) (Config t g) ℂ :=
  ∑ k, (p k : ℂ) • (keyOp t g (α k) * pureState (copies t g φ) * (keyOp t g (α k))ᴴ)

/-- The cyclic key: `K` labels, uniform weights, `V_a = diag(1, ζ^a)` with `ζ = e^{2πi/K}`. -/
noncomputable def sigma (K t g : ℕ) (φ : ℝ) : Matrix (Config t g) (Config t g) ℂ :=
  sigmaKey (fun _ : Fin K => 1 / (K : ℝ)) (fun a => 2 * Real.pi * a / K) t g φ

/-- The threshold integer `d₀ = K / gcd(K, g)` (Definition 2.0.11). -/
def d0 (K g : ℕ) : ℕ := K / Nat.gcd K g

/-- The survival factor `S(μ) = (1/K) ∑_{a<K} ζ^{aμ}`, `ζ = e^{2πi/K}` (Lemma 3.0.2). -/
noncomputable def survival (K : ℕ) (μ : ℤ) : ℂ :=
  (1 / (K : ℂ)) * ∑ a ∈ Finset.range K, exp (2 * Real.pi * I * (a * μ) / K)

/-- The key moment `μ̂(q) = ∑_k p_k z_k^q` with carrier factor `z_k = e^{i g α_k}`
(Theorem 5.1.4). -/
noncomputable def moment {M : ℕ} (p : Fin M → ℝ) (α : Fin M → ℝ) (g : ℕ) (q : ℕ) : ℂ :=
  ∑ k, (p k : ℂ) * exp (g * α k * I) ^ q

/-- The key hides `t` copies: the eavesdropper's state is the same for every message phase. -/
def Hides {M : ℕ} (p : Fin M → ℝ) (α : Fin M → ℝ) (t g : ℕ) : Prop :=
  ∀ φ θ : ℝ, sigmaKey p α t g φ = sigmaKey p α t g θ

/-- Shannon entropy in bits, `H(J) = -∑_k p_k log₂ p_k` (with `0 log 0 = 0`). -/
noncomputable def entropy {M : ℕ} (p : Fin M → ℝ) : ℝ := ∑ k, -(p k * Real.logb 2 (p k))

/-- The trace distance `Δ(ρ, σ) = ½ ‖ρ - σ‖₁`, for `ρ - σ` Hermitian, as half the sum of the
absolute values of its eigenvalues (Definition 2.0.8). -/
noncomputable def traceDist {X : Type*} [Fintype X] [DecidableEq X] (ρ σ : Matrix X X ℂ)
    (h : (ρ - σ).IsHermitian) : ℝ :=
  (1 / 2) * ∑ i, |h.eigenvalues i|

end IlanSharonWolfson2026


