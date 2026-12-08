-- Prove2me | Definitions.hex_79.hex_ec.Def_SpecBeyondKW_Tomography
-- name    : SpecBeyondKW_Tomography
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:28:12.818153+00:00
-- url     : https://prove2.me/theorems/79eca16a-269e-5d67-963a-365aee37e659
-- title:
--   Hayashi's measurement, the GPS estimator and Mix(A_GPS) (Figures 1–4)
-- statement:
--   The uniform measure $dv$ on unit vectors (law of $Ue_0$, $U$ Haar), the law of Hayashi's outcome on $n$ copies of $|\psi\rangle$ (density $\dim(\vee^n\mathbb C^D)|\langle v|\psi\rangle|^{2n}$), the GPS estimator $\hat\sigma=\frac{D+n}{n}|v\rangle\langle v|-\frac1nI_D$, and $\mathrm{Mix}(\mathcal A_{GPS})$: the joint law of a Haar $U\in U(r)$ (random purification $(I\otimes U)|\psi_0\rangle$, Lemma 3.2) and Hayashi's outcome $|v\rangle\in\mathbb C^d\otimes\mathbb C^r$, with output $\hat\rho=\mathrm{tr}_2\hat\sigma$.
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Figures 1–4 and Lemma 3.2, p. 17 (PDF 17)

import Mathlib
import Definitions.hex_0a.hex_5c.Def_SpecBeyondKW_Basic

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

open MixedCloning.Optimal

/-!
# Hayashi's measurement, the Grier–Pashayan–Schaeffer estimator and `Mix(A_GPS)`

Pelecanos, Spilecki, Tang, Wright, arXiv:2607.27117v1, Figures 1–4 (pp. 16–18), Section 3.2
(p. 16) and Lemma 3.2 (p. 17, quoted from [TWZ25]).

`haar D` is the published normalized Haar probability measure on `U(D)`
(`MixedCloning.Optimal.haar`); `symDimension D n = binom(n+D−1, n) = dim ∨ⁿℂ^D` is the published
`MixedCloning.Optimal.symDimension`.
-/

/-- `dv`: the unitarily invariant probability measure on unit vectors of `ℂ^a`, the law of `U e₀`
for `U` Haar-distributed on `U(|a|)` and a fixed basis vector `e₀` (coordinates transported to `a`
by `Fintype.equivFin a`). For an empty index type, which has no unit vector, it is `0`. -/
def unifPure (a : Type) [Fintype a] : Measure (a → ℂ) :=
  if h : 0 < Fintype.card a then
    (haar (Fintype.card a)).map fun U : Matrix.unitaryGroup (Fin (Fintype.card a)) ℂ =>
      fun x : a => ((U : Matrix (Fin (Fintype.card a)) (Fin (Fintype.card a)) ℂ) *ᵥ
        Pi.single (⟨0, h⟩ : Fin (Fintype.card a)) 1) (Fintype.equivFin a x)
  else 0

instance unifPure_isFinite (a : Type) [Fintype a] : IsFiniteMeasure (unifPure a) := by
  unfold unifPure; split_ifs <;> infer_instance

/-- The Born weight `dim(∨ⁿℂ^D) · |⟨v|ψ⟩|^{2n}` of the outcome `|v⟩` of Hayashi's POVM
`{dim(∨ⁿℂ^D) |v⟩⟨v|^{⊗n} dv}` on `n` copies of the pure state `|ψ⟩` (Figure 1, p. 16), `D = |a|`. -/
def hayashiWeight {a : Type} [Fintype a] (n : ℕ) (ψ v : a → ℂ) : ℝ :=
  (symDimension (Fintype.card a) n : ℝ) * ‖star v ⬝ᵥ ψ‖ ^ (2 * n)

/-- **Outcome law of Hayashi's measurement** on `n` copies of the pure state `|ψ⟩ ∈ ℂ^a`
(Figure 1, p. 16): density `dim(∨ⁿℂ^D) · |⟨v|ψ⟩|^{2n}` with respect to `dv`. -/
def hayashiLaw {a : Type} [Fintype a] (n : ℕ) (ψ : a → ℂ) : Measure (a → ℂ) :=
  (unifPure a).withDensity fun v => ENNReal.ofReal (hayashiWeight n ψ v)

/-- **The Grier–Pashayan–Schaeffer estimator** `σ̂ = ((D+n)/n) |v⟩⟨v| − (1/n) I_D` computed from
Hayashi's outcome `|v⟩` (Figure 2, p. 17), `D = |a|`. -/
def gpsEst {a : Type} [Fintype a] [DecidableEq a] (n : ℕ) (v : a → ℂ) : Matrix a a ℂ :=
  (((Fintype.card a : ℂ) + n) / n) • pure v - ((n : ℂ)⁻¹) • (1 : Matrix a a ℂ)

/-- `(I_d ⊗ U) |ψ⟩` for `U ∈ U(r)` acting on the second register of `ℂ^d ⊗ ℂ^r`. -/
def rotPurif {d r : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ) (ψ : Fin d × Fin r → ℂ) :
    Fin d × Fin r → ℂ :=
  fun p => ∑ k, (U : Matrix (Fin r) (Fin r) ℂ) p.2 k * ψ (p.1, k)

/-- **Joint law of the randomness of `Mix(A_GPS)`** (Figures 3–4, pp. 17–18) on `n` copies of a
state `ρ` with purification `|ψ₀⟩ ∈ ℂ^d ⊗ ℂ^r`: the Haar-random `U ∈ U(r)` of the random
purification channel (Lemma 3.2: `Φ_Purify(ρ^{⊗n}) = E_U |ψ_U⟩⟨ψ_U|^{⊗n}`, `|ψ_U⟩ = (I ⊗ U)|ψ₀⟩`)
and, given `U`, Hayashi's outcome `|v⟩ ∈ ℂ^d ⊗ ℂ^r` on `n` copies of `|ψ_U⟩`. The output
`ρ̂ = mixEst n v` is a function of `v`; the probability that `ρ̂` has a property `Q` is
`mixJoint d r n ψ₀ {p | Q (mixEst n p.2)}`. This is the output law of `Mix(A_GPS)` guaranteed by
the quoted Lemma 3.2, and it is how the paper analyses `Mix(A_GPS)` (proof of Proposition 4.7,
pp. 29–30). -/
def mixJoint (d r n : ℕ) (ψ₀ : Fin d × Fin r → ℂ) :
    Measure (Matrix.unitaryGroup (Fin r) ℂ × (Fin d × Fin r → ℂ)) :=
  ((haar r).prod (unifPure (Fin d × Fin r))).withDensity fun p =>
    ENNReal.ofReal (hayashiWeight n (rotPurif p.1 ψ₀) p.2)

/-- **The output of `Mix(A_GPS)`** (Figure 4, p. 18): from Hayashi's outcome `|v⟩ ∈ ℂ^d ⊗ ℂ^r`,
`σ̂ = ((dr+n)/n)|v⟩⟨v| − (1/n) I_{dr}` and `ρ̂ = tr₂(σ̂)`. -/
def mixEst {d r : ℕ} (n : ℕ) (v : Fin d × Fin r → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ptrace2 (gpsEst n v)

end SpecBeyondKW


