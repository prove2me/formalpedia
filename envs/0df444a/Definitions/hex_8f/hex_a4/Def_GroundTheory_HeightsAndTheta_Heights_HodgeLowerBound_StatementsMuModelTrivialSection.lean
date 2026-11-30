-- Prove2me | Definitions.hex_8f.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuModelTrivialSection
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuModelTrivialSection
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T11:04:31.293709+00:00
-- url     : https://prove2.me/theorems/8fa477c4-9445-5f8c-a5e1-ffb97f9bcc54
-- title:
--   Statements Mu Model Trivial Section
-- statement:
--   Definitions and structural lemmas for Statements Mu Model Trivial Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsMuModelTrivialSection.lean

import Mathlib
import Definitions.hex_a3.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuModelLineIso
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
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

def MuModelTrivialSection.Statement : Prop :=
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
      GroundTheory.Heights₂.Heights.NumbersDVR.ratDiv ((PXmu P).map (MvPolynomial.map (Int.castRingHom ℚ))) f g = 0
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree


