-- Prove2me | Definitions.hex_89.hex_bb.Def_EH_DirichletSeriesBounds
-- name    : EH_DirichletSeriesBounds
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:10:37.475014+00:00
-- url     : https://prove2.me/theorems/89bbcace-4ecb-5462-a7ad-cdb9a60771a3
-- title:
--   Weights for Dirichlet-series bounds
-- statement:
--   Defines the weight $u \mapsto (\log u)^j u^{-s}$ (`logPowCpow`) and the antiderivative $u \mapsto u^{1-s}/(1-s)$ of $u^{-s}$ (`cpowPrim`), for $j \in \mathbb{N}$ and $s \in \mathbb{C}$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/DirichletSeriesBounds.lean

import Mathlib
import Definitions.hex_c3.hex_af.Def_EH_ThetaForm

open Finset

namespace ElliottHalberstam

section Periodic

variable {q : ℕ} [NeZero q]

end Periodic

/-- The weight `(log u)^j u^{-s}`. -/
noncomputable def logPowCpow (j : ℕ) (s : ℂ) (u : ℝ) : ℂ :=
  ((Real.log u : ℝ) : ℂ) ^ j * (u : ℂ) ^ (-s)

section Main

variable {q : ℕ} [NeZero q]

/-- The antiderivative `u^{1-s}/(1-s)` of `u^{-s}`. -/
noncomputable def cpowPrim (s : ℂ) (u : ℝ) : ℂ := (u : ℂ) ^ (1 - s) / (1 - s)

end Main

end ElliottHalberstam


