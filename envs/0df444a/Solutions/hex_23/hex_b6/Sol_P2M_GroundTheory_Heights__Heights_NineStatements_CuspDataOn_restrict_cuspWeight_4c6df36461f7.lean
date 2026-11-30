-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_CuspDataOn_restrict_cuspWeight_4c6df36461f7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:43:22.450234+00:00
-- url     : https://prove2.me/submissions/9c6f1298-e80c-4ecd-a604-4a52a0d96925

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c8.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CuspData
import Definitions.hex_c1.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CuspFamily

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
open GroundTheory.Heights₂.Heights.NineStatements.CuspDataOn
variable {D : ComponentData II Ψ K ι Ω E} {S T : Set ((Σ k, ι k) → ℂ)} {O abelian₂ : Type} [CommRing O]
  [AddCommGroup abelian₂] [Module O abelian₂] (C : CuspDataOn D S O abelian₂)
namespace GroundTheory.Heights₂.Heights.NineStatements.CuspDataOn
theorem _root_.solution (hT : T ⊆ S) : (C.restrict hT).cuspWeight = C.cuspWeight := rfl
end GroundTheory.Heights₂.Heights.NineStatements.CuspDataOn
