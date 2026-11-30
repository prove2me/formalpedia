-- Prove2me | Definitions.hex_f2.hex_19.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_MeanLogS
-- name    : Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_MeanLogS
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:51:24.139827+00:00
-- url     : https://prove2.me/theorems/f2193913-7bcb-43de-8a88-cb346cae8d9c
-- title:
--   Mean Log S
-- statement:
--   Definitions and structural lemmas for Mean Log S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LogMeanShares/LogMeanStatements/MeanLogS.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
namespace Formalism.NormVectorIdentities.Items
section abelian₂
variable {K V ι : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
def vecS (b : Module.Basis ι K V) (v : InfinitePlace K) (x : V) : ι → ℂ :=
  fun i => v.embedding (b.repr x i)
def fcoordS (b : Module.Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ) (v : InfinitePlace K) (x : V) : ι → ℂ :=
  Matrix.mulVec (X v)⁻¹ (vecS b v x)
def cnormS (u : ι → ℂ) : ℝ := Real.sqrt (∑ i, ‖u i‖ ^ 2)
def normS (b : Module.Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ) (v : InfinitePlace K) (x : V) : ℝ :=
  cnormS (fcoordS b X v x)
variable (K) in

def nPlS : ℕ := Fintype.card (InfinitePlace K)
end abelian₂
variable {K : Type} [Field K] [NumberField K] [StarRing K] {n : ℕ}
def meanLogS (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ) (x : Fin n → K) : ℝ :=
  (1 / (nPlS K : ℝ)) * ∑ v, Real.log (normS (Pi.basisFun K (Fin n)) X v x ^ 2)
def LamS (M : Submodule (𝓞 K) (Fin n → K)) (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ) (La : ℝ) : Prop :=
  ∀ x ∈ M, x ≠ 0 → -(2 * La) ≤ meanLogS X x
end Formalism.NormVectorIdentities.Items


