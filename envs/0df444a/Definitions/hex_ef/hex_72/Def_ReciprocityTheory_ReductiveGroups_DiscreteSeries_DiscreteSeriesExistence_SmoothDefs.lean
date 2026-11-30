-- Prove2me | Definitions.hex_ef.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothDefs
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothDefs
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:18:33.701877+00:00
-- url     : https://prove2.me/theorems/ef7275e2-3ad9-430e-97e1-59b0ed278787
-- title:
--   Smooth Defs
-- statement:
--   Definitions and structural lemmas for Smooth Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SmoothDefs.lean

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_ConjTransposeEqOfInG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
section Defs
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def IsSmoothVecU (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (v : H) : Prop :=
  S7.SmoothOnGV ε (fun g => σ g v)
def dS (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (X : Matrix (Fin n) (Fin n) ℂ) (v : H) : H :=
  deriv (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • X)) v) 0
def casSg (ε : Fin n → Bool) (p : Fin n × Fin n) : ℂ := if ε p.1 = ε p.2 then 1 else -1
def casWt (p : Fin n × Fin n) : ℂ := if p.1 = p.2 then 1 else 1 / 2
def casGen (ε : Fin n → Bool) (p : Fin n × Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  if p.1 = p.2 then Complex.I • Matrix.single p.1 p.1 1
  else if p.1 < p.2 then Matrix.single p.1 p.2 1 - casSg ε p • Matrix.single p.2 p.1 1
  else Complex.I • (Matrix.single p.2 p.1 1 + casSg ε p • Matrix.single p.1 p.2 1)
def casU (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (v : H) : H :=
  -∑ p : Fin n × Fin n, (casWt p * casSg ε p) • dS σ (casGen ε p) (dS σ (casGen ε p) v)
def CasOnSmooth (ε : Fin n → Bool) (lam : Fin n → ℝ) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) : Prop :=
  ∀ v : H, IsSmoothVecU ε σ v → casU ε σ v = ((casVal lam : ℝ) : ℂ) • v
end Defs
section Exists
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
section Helpers
open scoped ContDiff
variable {ε : Fin n → Bool}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def smdRmul (k : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun g := g * k
  map_add' a b := Matrix.add_mul a b k
  map_smul' c a := Matrix.smul_mul c a k
end Helpers
section Steps
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
end Steps
end Exists
end ReciprocityTheory.ChartRestriction.DS


