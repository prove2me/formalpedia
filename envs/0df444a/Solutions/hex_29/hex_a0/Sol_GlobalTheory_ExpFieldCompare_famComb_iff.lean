-- Prove2me | solution 1 for GlobalTheory.ExpFieldCompare.famComb_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:36:24.515712+00:00
-- url     : https://prove2.me/submissions/b8151b7f-6a1d-4eb3-8136-ed86a16e849d

import Mathlib
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_75.hex_47.Def_Development_AbelianVarietyTheory_BlockTheory_UniformisationCharts_BaseChangeCharts
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_8f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsExpandsFScale
import Theorems.hex_7f.hex_3f.Thm_GlobalTheory_ExpFieldCompare_bcB_eq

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ExpFieldCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange
variable {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) (F : Type) [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.ExpFieldCompare
theorem _root_.solution (k : ℕ) {n : ℕ} (c : Fin n → F) (f : Fin n → Fam D (FractionRing R) k) (s : Fam D F k) :
    IndefiniteRowSideFullHecke.BaseChangeCharts.FamComb D F k c f s ↔ ∀ α, famProj D F k α s =
      ∑ i, c i • termPull D (FractionRing R) F k α (famProj D _ k α (f i)) := by
  refine forall_congr' fun α => ?_
  have key : ∀ j : Fin 4 → D.P.L.ι,
      chartLin (famBase D F) (LB.LinComb D.P.L (DegPre.famφ D F α) (DegPre.famε k)) j
        (∑ i, c i • termPull D (FractionRing R) F k α (famProj D _ k α (f i))) =
      ∑ i, DegPre.constBF D F (c i) (LB.wchart D.P.L (DegPre.famφ D F α) j) *
        ((DegPre.BF D F).left.presheaf.map (homOfLE (IndefiniteRowSideFullHecke.BaseChangeCharts.chart_le_bcB D F α j)).op).hom
          (((IndefiniteRowSideFullHecke.BaseChangeCharts.bcB D F).left.app (LB.wchart D.P.L (DegPre.famφ D (FractionRing R) α) j)).hom
            (((f i).s α).f j)) := fun j => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    refine congrArg (DegPre.constBF D F (c i) (LB.wchart D.P.L (DegPre.famφ D F α) j) * ·)
      (fn_ext fun y hy => ?_)
    have hy' : y ∈ LB.wchart D.P.L (DegPre.famφ D F α) j := hy
    refine (gs_pullFn (isPullback_famMap D (FractionRing R) F).w
      (wchart_eq (famφ_famMap D (FractionRing R) F α) j).le _ (𝟙 _) y hy').trans (Eq.trans ?_
      ((gs_res (𝟙 _) y (IndefiniteRowSideFullHecke.BaseChangeCharts.chart_le_bcB D F α j) hy' _).trans
        (gs_pull (𝟙 _) (IndefiniteRowSideFullHecke.BaseChangeCharts.bcB D F).left y _ (IndefiniteRowSideFullHecke.BaseChangeCharts.chart_le_bcB D F α j hy') _)).symm)
    rw [bcB_eq]; rfl
  exact ⟨fun H => SecOver.ext _ _ fun j => (H j).trans (key j).symm,
    fun H j => (congrArg (chartLin (famBase D F) (LB.LinComb D.P.L (DegPre.famφ D F α) (DegPre.famε k)) j)
      H).trans (key j)⟩
end GlobalTheory.ExpFieldCompare
