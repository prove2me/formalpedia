-- Prove2me | Definitions.hex_f8.hex_a4.Def_EH_SmoothedSums
-- name    : EH_SmoothedSums
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:26:04.586714+00:00
-- url     : https://prove2.me/theorems/f8a4d43e-f785-5a02-840e-dc33764225e2
-- title:
--   The weight χ(n)Λ(n)(log n)^k
-- statement:
--   For $k \in \mathbb{N}$ and a Dirichlet character $\chi$ modulo $q$ defines
--   $$n \mapsto \chi(n)\Lambda(n)(\log n)^k$$
--   (`vmLog`).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SmoothedSums.lean

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds
import Definitions.hex_b1.hex_b6.Def_EH_PerronKernel

open Finset MeasureTheory

open scoped ArithmeticFunction.vonMangoldt

namespace ElliottHalberstam

/-- The coefficients `χ(n) Λ(n) (log n)^k`. -/
noncomputable def vmLog (k : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * (Λ n : ℂ) * ((Real.log n : ℝ) : ℂ) ^ k

end ElliottHalberstam


