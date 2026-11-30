-- Prove2me | solution 1 for CoverDenseAlt.Dense0.height_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:02:58.811201+00:00
-- url     : https://prove2.me/submissions/2a231e27-3f67-47f1-8893-733e9c778cb3

import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_89.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveIsOrbit
import Definitions.hex_db.hex_2e.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsPointsBoundedLineHeights

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open CoverDenseAlt CoverDenseAlt.Dense0
open GroundTheory.Heights₂.Heights (Coord Cone blockIdx ArithVariety BlockNonzero coordField coordVec evalCone coordDeg)
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {n : K → ℕ}
  (e : ∀ k, ι k ≃ Fin (n k + 1))
omit [DecidableEq K]
namespace CoverDenseAlt.Dense0
theorem _root_.solution (A : HermLine ι) (hA : IsSmoothHerm A) (x : Cone n (AlgebraicClosure ℚ)) :
    lineHt A (coordField x) (back e (coordVec x)) = GroundTheory.Heights₂.Heights.height (line e A hA) x := by
  unfold lineHt ptHt GroundTheory.Heights₂.Heights.height
  have h1 : ∀ (v : FinitePlace (coordField x)) (k : K),
      (⨆ i, v (back e (coordVec x) ⟨k, i⟩)) = ⨆ i, v (coordVec x k i) := fun v k =>
    (e k).iSup_comp (g := fun i => v (coordVec x k i))
  simp only [h1]
  congr 1
end CoverDenseAlt.Dense0
