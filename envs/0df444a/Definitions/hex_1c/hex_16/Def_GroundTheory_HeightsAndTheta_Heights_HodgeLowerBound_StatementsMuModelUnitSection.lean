-- Prove2me | Definitions.hex_1c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuModelUnitSection
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuModelUnitSection
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:12:24.257158+00:00
-- url     : https://prove2.me/theorems/1c16cdf8-1748-55d0-bafc-3b7d830abf3a
-- title:
--   Statements Mu Model Unit Section
-- statement:
--   Definitions and structural lemmas for Statements Mu Model Unit Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsMuModelUnitSection.lean

import Mathlib
import Definitions.hex_8f.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuModelTrivialSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open Classical in

def MuModelUnitSection.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentDataHodge II Ψ K ι Ω E) (P : PlueckerData D)
    (H : HodgeData D.toComponentData), (∀ τ, H.F τ = D.F τ) →
    ∃ (bf bg : MuBlocks D → ℕ) (f g : MvPolynomial (Σ k : MuBlocks D, ιMu P k) ℚ),
      GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog f bf ∧
      GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog g bg ∧
      f ∉ (PXmu P).map (MvPolynomial.map (Int.castRingHom ℚ)) ∧
      g ∉ (PXmu P).map (MvPolynomial.map (Int.castRingHom ℚ)) ∧
      (∀ k, (bf k : ℤ) - bg k = muDeg D k - Sum.elim H.aMu (0 : Ψ ⊕ Ψ → ℤ) k) ∧
      ∀ W : Ideal (MvPolynomial (Σ k : MuBlocks D, ιMu P k) ℚ), W.IsPrime →
        (PXmu P).map (MvPolynomial.map (Int.castRingHom ℚ)) ≤ W →
        GroundTheory.Heights₂.Heights.NumbersDVR.IsRelevant W →
        ∃ u v : MvPolynomial (Σ k : MuBlocks D, ιMu P k) ℚ, u ∉ W ∧ v ∉ W ∧
          u * f - v * g ∈ (PXmu P).map (MvPolynomial.map (Int.castRingHom ℚ))
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree


