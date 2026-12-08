-- Prove2me | Definitions.hex_33.hex_b3.Def_Prove2MeWeightedComplement
-- name    : Prove2MeWeightedComplement
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:55:24.872028+00:00
-- url     : https://prove2.me/theorems/33b3e55f-ac3a-5af0-9dc0-e7a0f65eb960
-- title:
--   Barrett–Evans–Hall–Kempton weighted spectral complement bound — definitions
-- statement:
--   The complement subtracts each off-diagonal weight from one. Algebraic connectivity is the Rayleigh minimum of the weighted Laplacian on the unit sphere perpendicular to constants. Spectrally extreme means a distinguished pair with mutual weight in (0,1) and the indicated zero and one arms.
-- source:
--   Barrett–Evans–Hall–Kempton, arXiv:2201.04225, Conjecture 6 and its equality remark, https://arxiv.org/pdf/2201.04225#page=24

import Mathlib

namespace Prove2MeWeightedComplement

noncomputable def complement {n : ℕ} (w : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => if i = j then 0 else 1-w i j

noncomputable def algebraicConnectivity {n : ℕ} (w : Fin n → Fin n → ℝ) : ℝ :=
  sInf {r | ∃ u : Fin n → ℝ, (∑ i, u i) = 0 ∧ (∑ i, (u i)^2) = 1 ∧
    r = (∑ i, ∑ j, w i j * (u i-u j)^2) / 2}

def SpectrallyExtreme {n : ℕ} (w : Fin n → Fin n → ℝ) : Prop :=
  ∃ i j, i ≠ j ∧ 0 < w i j ∧ w i j < 1 ∧
    ∀ k, k ≠ i → k ≠ j → w i k = 0 ∧ w j k = 1

end Prove2MeWeightedComplement


