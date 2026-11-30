-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.AlgOv.coord_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:26:56.81647+00:00
-- url     : https://prove2.me/submissions/a3b94490-6e0c-4a0b-9bdc-9e188aa160c1

import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_b3.hex_04.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_OAlgoverAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ)
open scoped TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.AlgOv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace PositivityTheory.UnitarySelfGeneration.AlgOv
theorem _root_.solution {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal y)) {p : Σ k, ι k}
    (hp : z p ≠ 0) : y p ≠ 0 := fun h => hp (by
  have : (X p : MRing ι) ∈ mCoordIdeal y := by
    show mConeMap y (X p) = 0
    simp [mConeMap, h]
  simpa using hz.2 _ this)
end PositivityTheory.UnitarySelfGeneration.AlgOv
