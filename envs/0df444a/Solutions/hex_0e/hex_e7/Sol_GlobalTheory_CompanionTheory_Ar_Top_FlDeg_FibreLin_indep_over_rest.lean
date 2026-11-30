-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin.indep_over_rest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:17:04.354479+00:00
-- url     : https://prove2.me/submissions/be962886-8580-4244-b24d-585aedcb3d88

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
namespace GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
theorem _root_.solution {F E I C : Type} [Field F] [Field E] [Algebra F E] (e : I → E)
    (he : AlgebraicIndependent F e) (r : Option C → I) (hr : Function.Injective r) :
    AlgebraicIndependent (IntermediateField.adjoin F (e '' (Set.range r)ᶜ)) (e ∘ r) := by
  have h1 := ((AlgebraicIndependent.iff_adjoin_image_compl (Set.range r)).1 he).2
  have h2 := IntermediateField.algebraicIndependent_adjoin_iff.2 h1
  exact h2.comp (Set.rangeFactorization r) (Set.rangeFactorization_injective.2 hr)
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
