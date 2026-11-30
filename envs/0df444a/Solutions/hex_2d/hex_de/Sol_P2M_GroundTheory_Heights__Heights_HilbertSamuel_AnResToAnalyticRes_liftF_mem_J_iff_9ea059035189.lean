-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_liftF_mem_J_iff_9ea059035189
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:28:53.769347+00:00
-- url     : https://prove2.me/submissions/79d48f50-a4cb-4be4-bfa3-185881ff8ff7

import Mathlib
import Definitions.hex_99.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAnResToAnalyticRes
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_01.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EvalEqZeroOfAevalEqZero
import Definitions.hex_06.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiSymMeasure
import Definitions.hex_ad.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MemCoordIdealOfIsHomogeneous
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_0d.hex_45.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeIntB
import Definitions.hex_c2.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAnResToAnalyticRes
import Theorems.hex_36.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_sameOrbit_symm_9194be8d135d
import Theorems.hex_4b.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_mem_pts_iff_c141d76b276e
import Theorems.hex_56.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_mem_mcPts_iff_gens_8365827ba6a6
import Theorems.hex_f9.hex_39.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_mem_U_idx_7bce474f1bea
import Theorems.hex_21.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mem_mcPts_of_sameOrbit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AnResToAnalyticRes
set_option linter.unusedSectionVars false
variable {κ : Type} [Fintype κ]
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] (d : HSMDatum D Ω κ)
attribute [local instance] cs
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.AnResToAnalyticRes
theorem _root_.solution {r : ℕ} {g : Fin r → MRing (GlobalTheory κ)} (hg : d.J = Ideal.span (Set.range g))
    (x q : d.R.X) (hq : q ∈ d.R.U x) :
    liftF d q ∈ mcPts (ι := GlobalTheory κ) d.J ↔
      ∀ j, eval (d.R.lift x q) (map (Int.castRingHom ℂ) (g j)) = 0 := by
  have ho : SameOrbit (ι := GlobalTheory κ) (liftF d q) (d.R.lift x q) :=
    d.R.compat _ _ q ⟨mem_U_idx d q, hq⟩
  have hne : d.R.lift x q ≠ 0 := (mem_pts_iff.2 (d.R.mem x q hq)).1
  rw [← mem_mcPts_iff_gens hg hne]
  exact ⟨mem_mcPts_of_sameOrbit d.R.homog (sameOrbit_symm ho), mem_mcPts_of_sameOrbit d.R.homog ho⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.AnResToAnalyticRes
