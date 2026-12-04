-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_isGoodProj_comp__5975579433e5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:06:16.717149+00:00
-- url     : https://prove2.me/submissions/8d7305b8-9485-4bad-95cc-1f7d2e5d465b

import Mathlib
import Definitions.hex_40.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordArInt
import Definitions.hex_db.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopBasisChange
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_73.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordArInt
import Theorems.hex_56.hex_35.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_segre_pt_05248e61a9e1
import Theorems.hex_e5.hex_92.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_mem_mcPts_7da2f4be74da

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.IntegralCoordArithIntersection
set_option linter.unusedSectionVars false
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {e : ℕ}
variable {A : Matrix X Y ℤ} {B : Matrix Y X ℤ}
namespace GroundTheory.Heights₂.Heights.IntegralCoordArithIntersection
theorem _root_.solution (hAB : A * B = 1) (hBA : B * A = 1) {Q : Ideal (MRing (dualBlocks X))}
    {Ψ : (((k : Unit) → dualBlocks X k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)}
    (h : IsGoodProj Q Ψ) : IsGoodProj (Q.comap (intCoordSubst A)) (Ψ ∘ₗ segreMap B) := by
  intro z₂ hz₂
  rw [LinearMap.comp_apply, ← segre_pt]
  exact h _ ((mem_mcPts hAB hBA Q z₂).1 hz₂)
end GroundTheory.Heights₂.Heights.IntegralCoordArithIntersection
