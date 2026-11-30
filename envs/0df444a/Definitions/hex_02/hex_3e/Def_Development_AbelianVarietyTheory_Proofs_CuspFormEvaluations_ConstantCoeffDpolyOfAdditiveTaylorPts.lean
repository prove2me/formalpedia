-- Prove2me | Definitions.hex_02.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConstantCoeffDpolyOfAdditiveTaylorPts
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConstantCoeffDpolyOfAdditiveTaylorPts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T08:10:19.316748+00:00
-- url     : https://prove2.me/theorems/023e9a08-bf83-44f0-91c5-f2f87014b2e5
-- title:
--   Constant Coeff Dpoly Of Additive Taylor Pts
-- statement:
--   Definitions and structural lemmas for Constant Coeff Dpoly Of Additive Taylor Pts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ConstantCoeffDpolyOfAdditiveTaylorPts.lean

import Mathlib
import Definitions.hex_21.hex_f5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasSubstEv
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalExpMulFormalExpNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace GlobalTheory
section Comp
variable {σ τ W : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [NormedAddCommGroup W]
  [NormedSpace ℂ W]
end Comp
section Points
variable {n d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
variable (e : Fin 1 × Fin d → W) {f : W → ℂ}
variable {ι : Type} [Fintype ι]
end Points
section Curried
variable {m n d d' : ℕ}
noncomputable def taylorPts (n : ℕ) (F : (Fin n → Fin d → ℂ) → ℂ) : PS ℂ n d :=
  taylor fun z : Fin n × Fin d → ℂ => F fun j i => z (j, i)
noncomputable def curryPts (n d : ℕ) : (Fin n × Fin d → ℂ) →L[ℂ] (Fin n → Fin d → ℂ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (j, i)
section Algebra
variable {F G : (Fin n → Fin d → ℂ) → ℂ}
end Algebra
end Curried
end GlobalTheory


