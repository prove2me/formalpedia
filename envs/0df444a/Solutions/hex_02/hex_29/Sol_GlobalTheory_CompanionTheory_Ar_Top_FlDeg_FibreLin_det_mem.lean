-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin.det_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:16:59.746499+00:00
-- url     : https://prove2.me/submissions/99409e29-5b7b-43ec-9e5c-84ad1bacc0d6

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_2c.hex_52.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsBlockMapDrop
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_AlgebraicIndependentLinearForms
import Definitions.hex_25.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenericFibreLinearEquations

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Top.FlDeg
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (K : Type)
variable {Ψ N K}
namespace GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
theorem _root_.solution {R E S : Type} [CommRing R] [Field E] [SetLike S E] [SubringClass S E] (A : S) (θ : R →+* E) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (h : ∀ a b, θ (M a b) ∈ A) : θ M.det ∈ A := by
  rw [Matrix.det_apply', map_sum]
  refine sum_mem fun σ _ => ?_
  rw [map_mul, map_prod]
  refine mul_mem ?_ (prod_mem fun i _ => h _ _)
  simpa using intCast_mem A _
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
