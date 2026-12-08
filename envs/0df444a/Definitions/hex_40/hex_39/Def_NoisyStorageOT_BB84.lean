-- Prove2me | Definitions.hex_40.hex_39.Def_NoisyStorageOT_BB84
-- name    : NoisyStorageOT_BB84
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:16.627559+00:00
-- url     : https://prove2.me/theorems/4039c239-65b9-5a23-86ec-c73c7187ac8a
-- title:
--   BB84 states, $P_g(X|S(\sigma_b))$, the uncertainty quantity $\Delta(S)$ (Eq. (4)), the Breidbart basis and $G=\{I,X,Z,XZ\}$
-- statement:
--   A qubit is $\mathbb C^2$, and the bases are $b\in\{+,\times\}$, with $\bar b$ the other basis.
--
--   1. **BB84 states.** $\sigma_{0,+}=|0\rangle\langle0|$, $\sigma_{1,+}=|1\rangle\langle1|$, $\sigma_{0,\times}=|+\rangle\langle+|$, $\sigma_{1,\times}=|-\rangle\langle-|$.
--   2. For a super-operator $S$ (a map from qubit operators to operators on a finite system), $P_g(X|S(\sigma_b))$ is the maximal probability of guessing a uniform bit $z$ from $S(\sigma_{z,b})$. It is the guessing probability of the cq-state with blocks $\tfrac12S(\sigma_{z,b})$.
--   3. **Eq. (4).** $\Delta(S)=\sqrt{P_g(X|S(\sigma_+))\,P_g(X|S(\sigma_\times))}$, the tight constant in $P_g(X|S(\sigma_+))\cdot P_g(X|S(\sigma_\times))\le\Delta(S)^2$. For a quantum channel $S:\mathbb C^2\to\mathbb C^k$ in Kraus form, $\Delta(S)$ is this quantity for its action.
--   4. **Breidbart basis.** $|0\rangle_B=\cos(\pi/8)|0\rangle+\sin(\pi/8)|1\rangle$ and $|1\rangle_B=\sin(\pi/8)|0\rangle-\cos(\pi/8)|1\rangle$. The Breidbart measurement is $\{|0\rangle_B\langle0|_B,|1\rangle_B\langle1|_B\}$.
--   5. A measurement $\{M_k\}$ "mapping the state onto purely classical information" acts as $\rho\mapsto\sum_k\mathrm{Tr}(M_k\rho)|k\rangle\langle k|$.
--   6. The Pauli matrices are $X,Y,Z$, and $G=\{I,X,Z,XZ\}$ (Appendix B).
--
--   **Formalization Note.** Eq. (4) introduces $\Delta$ only as a function satisfying an inequality. Throughout, $\Delta$ is the tight value: Theorem 2's "$\max\Delta$", Lemma 3 and the values on pp. 3, 5 and 7 are statements about it.
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Sec. I, p. 3

import Mathlib
import Definitions.hex_2c.hex_c5.Def_NoisyStorageOT_CQ
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel

/-!
# BB84 states, basis guessing probabilities, the uncertainty quantity `Δ(S)` and the Breidbart basis

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3, Sec. I, p. 3:

"Let `σ_{0,+} = |0⟩⟨0|`, `σ_{1,+} = |1⟩⟨1|`, `σ_{0,×} = |+⟩⟨+|` and `σ_{1,×} = |−⟩⟨−|` denote the
BB84-states corresponding to the encoding of a bit `z ∈ {0,1}` into basis `b ∈ {+,×}`
(computational resp. Hadamard basis). Let `σ_+ = (σ_{0,+} + σ_{1,+})/2` and
`σ_× = (σ_{0,×} + σ_{1,×})/2`. Consider the state `S(σ_{z,b})` for some super-operator `S`. Note that
`P_g(X|S(σ_b))` denotes the maximal average success probability for guessing a uniformly
distributed `X` when `b = +` or `b = ×`. An uncertainty relation for such success probabilities
can be stated as `P_g(X|S(σ_+)) · P_g(X|S(σ_×)) ≤ Δ(S)²` (4) … the Breidbart basis is given by
`{|0⟩_B, |1⟩_B}` with `|0⟩_B = cos(π/8)|0⟩ + sin(π/8)|1⟩` and `|1⟩_B = sin(π/8)|0⟩ − cos(π/8)|1⟩`."

`Δ` is fixed by (4) only as an upper bound; we use the tight value
`Δ(S) := √(P_g(X|S(σ_+)) · P_g(X|S(σ_×)))` throughout (the only reading under which Theorem 2's
"`max Δ`", Lemma 3 and the explicit values on pp. 3, 5, 7 are meaningful). `P_g(X|S(σ_b))` is the
guessing probability (`guessProb`) of a uniform bit `z` from `S(σ_{z,b})`. Super-operators are
arbitrary maps on `2 × 2` matrices here (`DeltaMap`), so that channels with classical output
(measurements, instruments followed by noise) are covered; `Delta` is the case of a Kraus-form
channel `ℂ² → ℂ^k`.
-/

open Matrix
open scoped ComplexOrder

namespace NoisyStorageOT

/-- The two BB84 bases `{+, ×}` (computational, Hadamard). -/
inductive Basis
  | plus
  | cross
  deriving DecidableEq

instance : Fintype Basis :=
  ⟨{.plus, .cross}, fun b => by cases b <;> simp⟩

/-- The other basis `b̄` (written `C̄` for `C` in the paper). -/
def Basis.other : Basis → Basis
  | .plus => .cross
  | .cross => .plus

/-- The BB84 states `σ_{z,b}`: `σ_{0,+} = |0⟩⟨0|`, `σ_{1,+} = |1⟩⟨1|`, `σ_{0,×} = |+⟩⟨+|`,
`σ_{1,×} = |−⟩⟨−|` (bit `z : Bool`, `false` = 0). -/
noncomputable def bb84 : Bool → Basis → Matrix (Fin 2) (Fin 2) ℂ
  | false, .plus => !![1, 0; 0, 0]
  | true, .plus => !![0, 0; 0, 1]
  | false, .cross => !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
  | true, .cross => !![1 / 2, -1 / 2; -1 / 2, 1 / 2]

/-- `P_g(X|S(σ_b))`: the maximal average success probability of guessing a uniform bit `z`
from `S(σ_{z,b})` (the cq-state with blocks `½ S(σ_{z,b})`). -/
noncomputable def PgBasis {E : Type} [Fintype E] [DecidableEq E]
    (S : Matrix (Fin 2) (Fin 2) ℂ → Matrix E E ℂ) (b : Basis) : ℝ :=
  guessProb (fun z : Bool => (1 / 2 : ℂ) • S (bb84 z b))

/-- The tight uncertainty quantity of Eq. (4), `Δ(S) = √(P_g(X|S(σ_+)) · P_g(X|S(σ_×)))`, for a
super-operator given as a map on qubit operators. -/
noncomputable def DeltaMap {E : Type} [Fintype E] [DecidableEq E]
    (S : Matrix (Fin 2) (Fin 2) ℂ → Matrix E E ℂ) : ℝ :=
  Real.sqrt (PgBasis S .plus * PgBasis S .cross)

/-- `Δ(S)` for a quantum channel `S : ℂ² → ℂ^k` in Kraus form. -/
noncomputable def Delta {k : ℕ} (S : WildeQIT.QChannel (Fin 2) (Fin k)) : ℝ :=
  DeltaMap S.apply

/-- The rank-one operator `|v⟩⟨v|`. -/
def ketbra (v : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => v i * star (v j)

/-- The Breidbart vector `|0⟩_B = cos(π/8)|0⟩ + sin(π/8)|1⟩`. -/
noncomputable def breidbart0 : Fin 2 → ℂ :=
  ![(Real.cos (Real.pi / 8) : ℂ), (Real.sin (Real.pi / 8) : ℂ)]

/-- The Breidbart vector `|1⟩_B = sin(π/8)|0⟩ − cos(π/8)|1⟩`. -/
noncomputable def breidbart1 : Fin 2 → ℂ :=
  ![(Real.sin (Real.pi / 8) : ℂ), -(Real.cos (Real.pi / 8) : ℂ)]

/-- The measurement in the Breidbart basis, `{|0⟩_B⟨0|_B, |1⟩_B⟨1|_B}`. -/
noncomputable def breidbartPOVM : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![ketbra breidbart0, ketbra breidbart1]

/-- A quantum measurement `M` "mapping the state onto purely classical information" (p. 3):
`M(ρ) = ∑_k Tr(M_k ρ) |k⟩⟨k|` for a POVM `{M_k}`. -/
def measMap {K : Type} [Fintype K] [DecidableEq K] (M : K → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix K K ℂ :=
  Matrix.diagonal fun k => (M k * ρ).trace

/-- Pauli `X`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli `Y`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Pauli `Z`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The four elements of `G = {I, X, Z, XZ}` (Appendix B, Claim 2). -/
def pauliG : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, pauliX, pauliZ, pauliX * pauliZ]

end NoisyStorageOT


