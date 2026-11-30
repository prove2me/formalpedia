-- Prove2me | solution 1 for GlobalTheory.EigenLieCompare.tauExt_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:31:01.095314+00:00
-- url     : https://prove2.me/submissions/7d42c846-64ac-4fbe-9002-670e2e47fc27

import Mathlib
import Definitions.hex_c2.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StAvDefs
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_2a.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ConjugatePlaceEigen
import Definitions.hex_fc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CotangentBidualToTangentFunctionInjective
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_91.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeometricallyConnectedOfIsPullbackOfSurjective
import Definitions.hex_85.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyPadicIntRingHomOfIsAdicComplete
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_dd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialLocal
import Definitions.hex_ad.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulEqZeroOfToCompletion
import Theorems.hex_b5.hex_62.Thm_GlobalTheory_EigenLieCompare_comap_tauExt
import Theorems.hex_d1.hex_1f.Thm_GlobalTheory_EigenLieCompare_not_mem_of_isPlaceIdem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open GlobalTheory GlobalTheory.EigenLieCompare
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugatePlaceEigen GlobalTheory.HodgeTateCompare
variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.EigenLieCompare
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] [Algebra ℤ_[p] O]
    {w : HeightOneSpectrum (𝓞 E)} (hw : IsOver p w) {e : PadicOrder p E} (he : IsPlaceIdem p w e)
    (τ : 𝓞 E →+* O) (hτ : ∀ a, a ∈ w.asIdeal ↔ τ a ∈ IsLocalRing.maximalIdeal O) :
    tauExt τ e = 1 := by
  refine (IsIdempotentElem.iff_eq_zero_or_one.1 (he.1.map (tauExt τ))).resolve_left fun h => ?_
  refine not_mem_of_isPlaceIdem hw he ?_
  rw [← comap_tauExt hw τ hτ, Ideal.mem_comap, h]
  exact zero_mem _
end GlobalTheory.EigenLieCompare
