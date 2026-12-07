-- Prove2me | Definitions.hex_60.hex_33.Def_HiddenCodeSampling_StructuredOracles
-- name    : HiddenCodeSampling_StructuredOracles
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:32.044177+00:00
-- url     : https://prove2.me/theorems/60331d1e-5feb-5178-9035-2ec124909173
-- title:
--   The hidden-shift oracle $f(v)=g(u+Hb)$ and the public-decoder model
-- statement:
--   Keep $n=k+m$ and the labelling $T_Xx=(\ell,s)$. For a matrix $H\in\mathbb F_2^{m\times k}$ and a function $g:\mathbb F_2^m\to\{\pm1\}$ the **structured oracle** (Eq. (69)) is
--
--   $$
--   f(v)=g(u+Hb),\qquad (b,u)=(T_X^{-1})^{\mathsf T}v,\ b\in\mathbb F_2^k,\ u\in\mathbb F_2^m ,
--   $$
--
--   and the **linear decoder** is $D(s)=H^{\mathsf T}s$ (Eq. (70)).
--
--   1. In the **Section 6.3 model** $T_X$ is fixed (and may be public), while $H$ and $g$ are uniformly random and private. The acceptance probability of a classical prover is over $H$, $g$ and its coins; that of honest Bob is over $H$, $g$ and $M$ independent runs of the honest circuit with oracle $f$.
--   2. In the **Section 6.4 model** $H$ is fixed and public, while $T_X$ is uniformly random among invertible matrices and $g$ is uniformly random, both private. The acceptance probabilities are over $T_X$, $g$ and the coins (resp. the honest samples).
--
--   In both models Alice runs the MeanTest and PeakVerification of Section 6.1 with the decoder $D(s)=H^{\mathsf T}s$. Her **per-sample work** in Section 6.4 consists of the parities $z\cdot x$ of the $n(n+1)/2$ checks with $1\le|z|\le2$ and the $k$ bits $\ell+H^{\mathsf T}s$, which all vanish exactly when the sample agrees with the decoder.
--
--   **Formalization Note** $(b,u)$ are the first $k$ and the last $m$ coordinates of $(T_X^{-1})^{\mathsf T}v$.
-- source:
--   Deshpande, Fefferman, Ghosh, Gullans, Hangleiter, Efficiently verifiable quantum advantage using error correction, arXiv:2510.05262v2, Section 6.3, p. 32 (PDF 32), Eq. (69)-(70); Section 6.4, pp. 32-33, Eq. (72); Appendix D.4, p. 48

import Mathlib
import Definitions.hex_50.hex_c3.Def_HiddenCodeSampling_FourierFishing

namespace HiddenCodeSampling

/-!
# The hidden-shift oracle (Section 6.3) and the public-decoder model (Section 6.4)

arXiv:2510.05262v2, Section 6.3, p. 32 (PDF 32), Eq. (69)–(70): "Alice chooses a uniformly random
matrix H ∈ 𝔽₂^{(n−k)×k} and keeps it private. She also chooses an independent uniformly random
function g : 𝔽₂^{n−k} → {+1, −1}. For an input v ∈ 𝔽₂ⁿ, define (b, u) = (T_X^{−1})^T v,
f(v) = g(u + Hb), b ∈ 𝔽₂^k, u ∈ 𝔽₂^{n−k}. (69)" … "D(s) = H^T s. (70)". Section 6.4, pp. 32–33,
Eq. (72): "Fix a public matrix H ∈ 𝔽₂^{(n−k)×k} … Alice chooses T_X uniformly from the invertible
binary n×n matrices and sets a_i = T_X^{−1} e_i, C_X = Span{a_1, …, a_k}, C_Z = 𝔽₂ⁿ … Independently,
she chooses a uniformly random function g … and defines f by (69)." "Bob receives C_Z, H, and oracle
access to f." Appendix D.4, p. 48: "Alice computes T_X x in O(n²) time and the public decoder H^T s
in O(kn) time per sample. The MeanTest checks are also computable in polynomial time."

**Formalization Note.** As in the Section 6.1 model, `n = k + m`, `T_X ∈ GL (Fin (k+m)) (ZMod 2)`,
`ℓ` = the first `k` and `s` = the last `m` coordinates of `T_X x`. `(b, u)` are the first `k` and
the last `m` coordinates of `(T_X^{−1})^T v`. MeanTest and PeakVerification are the Section 6.1
tests (`Accepts`) with the decoder `D(s) = H^T s`. In Section 6.3 the probability is over `H`, `g`
and the prover's coins for a fixed `T_X`, which the prover may know (p. 32: "Here the code and T_X
can be public"); in Section 6.4 it is over `T_X`, `g` and the coins for a fixed public `H`, which
the prover may know.
-/

/-- The structured oracle (69): `f(v) = g(u + Hb)` with `(b, u) = (T_X^{−1})^T v`, `b ∈ 𝔽₂^k`,
`u ∈ 𝔽₂^m`. -/
def structOracle {k m : ℕ} (T : GL (Fin (k + m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2))
    (g : (Fin m → ZMod 2) → ℤˣ) : BoolOracle k m :=
  fun v =>
    let w := Matrix.mulVec
      ((T⁻¹ : GL (Fin (k + m)) (ZMod 2)) : Matrix (Fin (k + m)) (Fin (k + m)) (ZMod 2)).transpose v
    let b : Fin k → ZMod 2 := fun i => w (Fin.castAdd m i)
    let u : Fin m → ZMod 2 := fun j => w (Fin.natAdd k j)
    g (u + Matrix.mulVec H b)

/-- The linear decoder `D(s) = H^T s` (Eq. (70)). -/
def linDecoder {k m : ℕ} (H : Matrix (Fin m) (Fin k) (ZMod 2)) (s : Fin m → ZMod 2) :
    Fin k → ZMod 2 :=
  Matrix.mulVec H.transpose s

/-- `Pr[accept]` for a classical prover in the Section 6.3 model, for a fixed `T_X`: over the
uniformly random private `H`, the uniformly random `g`, and the prover's coins. -/
noncomputable def classicalAcceptProbHS {k m M : ℕ} {Ω : Type} [Fintype Ω] (τ : ℝ)
    (T : GL (Fin (k + m)) (ZMod 2)) (P : ClassicalProver Ω k m M) : ℝ :=
  unifAvg fun H : Matrix (Fin m) (Fin k) (ZMod 2) =>
    unifAvg fun g : (Fin m → ZMod 2) → ℤˣ =>
      P.successProb (structOracle T H g) (Accepts τ T (linDecoder H))

/-- `Pr[accept]` for honest Bob in the Section 6.3 model, for a fixed `T_X`: over `H`, `g`, and `M`
independent runs of the honest circuit with oracle `f = f_{H,g}`. -/
noncomputable def honestAcceptProbHS {k m : ℕ} (M : ℕ) (τ : ℝ) (T : GL (Fin (k + m)) (ZMod 2)) :
    ℝ :=
  unifAvg fun H : Matrix (Fin m) (Fin k) (ZMod 2) =>
    unifAvg fun g : (Fin m → ZMod 2) → ℤˣ =>
      ∑ xs : Fin M → RawVec k m,
        honestBatchProb (structOracle T H g) xs * ind (Accepts τ T (linDecoder H) xs)

/-- `Pr[accept]` for a classical prover in the Section 6.4 model, for a fixed public `H`: over the
uniformly random private invertible `T_X`, the uniformly random `g`, and the prover's coins. -/
noncomputable def classicalAcceptProbPD {k m M : ℕ} {Ω : Type} [Fintype Ω] (τ : ℝ)
    (H : Matrix (Fin m) (Fin k) (ZMod 2)) (P : ClassicalProver Ω k m M) : ℝ :=
  unifAvg fun T : GL (Fin (k + m)) (ZMod 2) =>
    unifAvg fun g : (Fin m → ZMod 2) → ℤˣ =>
      P.successProb (structOracle T H g) (Accepts τ T (linDecoder H))

/-- `Pr[accept]` for honest Bob in the Section 6.4 model, for a fixed public `H`: over `T_X`, `g`,
and `M` independent runs of the honest circuit with oracle `f = f_{H,g}`. -/
noncomputable def honestAcceptProbPD {k m : ℕ} (M : ℕ) (τ : ℝ) (H : Matrix (Fin m) (Fin k) (ZMod 2)) :
    ℝ :=
  unifAvg fun T : GL (Fin (k + m)) (ZMod 2) =>
    unifAvg fun g : (Fin m → ZMod 2) → ℤˣ =>
      ∑ xs : Fin M → RawVec k m,
        honestBatchProb (structOracle T H g) xs * ind (Accepts τ T (linDecoder H) xs)

/-- The checks of MeanTest in Section 6: the vectors `z ∈ 𝔽₂ⁿ` with `1 ≤ |z| ≤ 2`. -/
def LowChecks (n : ℕ) : Type := {z : Fin n → ZMod 2 // 1 ≤ wt z ∧ wt z ≤ 2}

/-- Alice's per-sample work in Section 6.4 (Appendix D.4, p. 48): from a raw string `x`, the
parities `z · x` of all MeanTest checks, and the `k` bits `ℓ + H^T s` (all zero exactly when the
sample agrees with the decoder), where `T_X x = (ℓ, s)`. -/
def aliceFeatures {k m : ℕ} (T : GL (Fin (k + m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2))
    (x : RawVec k m) : LowChecks (k + m) ⊕ Fin k → ZMod 2
  | .inl z => dot z.1 x
  | .inr i => labelOf T x i + linDecoder H (syndOf T x) i

end HiddenCodeSampling


