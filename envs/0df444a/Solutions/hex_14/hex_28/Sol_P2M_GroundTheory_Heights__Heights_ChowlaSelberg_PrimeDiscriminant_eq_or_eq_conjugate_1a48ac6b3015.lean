-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PrimeDiscriminant_eq_or_eq_conjugate_1a48ac6b3015
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:14:37.016136+00:00
-- url     : https://prove2.me/submissions/95fa51fc-ed29-4852-9ea5-7a762b378ff0

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_38.hex_91.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityHom
import Definitions.hex_df.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PeriodLatticeIdeal
import Theorems.hex_be.hex_46.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PrimeDiscriminant_nrComplexPlaces_eq_one_0dfd212ed187
import Theorems.hex_c2.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PrimeDiscriminant_isTotallyComplex_9795ac84bba5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField Module GroundTheory.Global GroundTheory.Global.Elliptic GroundTheory.Arith.Abelian WeierstrassCurve
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
namespace PrimeDiscriminant
theorem _root_.solution (S : PrimeDiscriminant K) (σ τ : K →+* ℂ) :
    τ = σ ∨ τ = ComplexEmbedding.conjugate σ := by
  have hreal : InfinitePlace.nrRealPlaces K = 0 :=
    nrRealPlaces_eq_zero_iff.2 S.isTotallyComplex
  have hcard : Fintype.card (InfinitePlace K) ≤ 1 := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hreal, S.nrComplexPlaces_eq_one]
  have hsub := Fintype.card_le_one_iff_subsingleton.1 hcard
  rcases InfinitePlace.mk_eq_iff.1 (Subsingleton.elim (InfinitePlace.mk σ) (InfinitePlace.mk τ))
    with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm
end PrimeDiscriminant
end GroundTheory.Heights₂.Heights.ChowlaSelberg
