-- Prove2me | Definitions.hex_e7.hex_2b.Def_QuantileDisclosure_Fixed
-- name    : QuantileDisclosure_Fixed
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:53:48.464761+00:00
-- url     : https://prove2.me/theorems/e72bd271-3dd3-506d-82c6-52ec6bdc2234
-- title:
--   The fixed-point map, its iterates, and optimal threshold profiles
-- statement:
--   Defines $\lambda_\Gamma(z)=z+(\Gamma-1)(1+\sqrt z)^2$, $\Lambda_K(\Gamma)=\lambda_\Gamma^{\circ K}(0)$, the predicate selecting $\Gamma^*_K$, the backward threshold recursion, and uniform thresholds.
-- source:
--   Agrawal, Feng, Tang, arXiv:2602.01066v1, Theorem 3.1, pp. 10-11

import Definitions.hex_98.hex_5d.Def_QuantileDisclosure_Rdd

noncomputable section

namespace QuantileDisclosure

/-- The repaired domain is all `z ≥ 0` (indeed the formula is total on `ℝ`); iterates in
Lemma D.1 may exceed one. -/
def lambda (Γ z : ℝ) : ℝ := z + (Γ - 1) * (1 + Real.sqrt z) ^ 2

/-- `Λ_K(Γ) = λ_Γ^[K](0)`. -/
def Lambda (K : ℕ) (Γ : ℝ) : ℝ := (lambda Γ)^[K] 0

def IsGammaStar (K : ℕ) (Γ : ℝ) : Prop := 1 < Γ ∧ Lambda K Γ = 1

/-- The backward recursion (1), together with validity of the threshold profile. -/
def IsOptimalProfile (K : ℕ) (Γ : ℝ) (Q : Fin (K + 1) → ℝ) : Prop :=
  IsQuantileProfile K Q ∧
    ∀ r : Fin K,
      Q ⟨r.1, Nat.lt_trans r.2 (Nat.lt_succ_self K)⟩ =
        1 - lambda Γ (1 - Q ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩)

/-- Uniform quantile thresholds `Q_r=r/K`. -/
def uniformProfile (K : ℕ) : Fin (K + 1) → ℝ :=
  fun r => (r.1 : ℝ) / (K : ℝ)

end QuantileDisclosure


