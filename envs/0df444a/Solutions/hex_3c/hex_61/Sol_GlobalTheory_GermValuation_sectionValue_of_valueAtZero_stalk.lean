-- Prove2me | solution 1 for GlobalTheory.GermValuation.sectionValue_of_valueAtZero_stalk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:32:55.51165+00:00
-- url     : https://prove2.me/submissions/258ce1c0-a9b5-44c4-9fa0-2c3b0f671490

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_75.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralExpansionsOfValuationGe
import Definitions.hex_79.hex_05.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionValueZero
import Definitions.hex_c9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsNilpotentOfMemKerJetTruncR
import Definitions.hex_ca.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ValSerGermFnVal
import Definitions.hex_40.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_TopLePreimageWchart
import Definitions.hex_2b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValueAtZeroOfSectionValue
import Definitions.hex_d2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValueAtZeroLinearCombinationIntegralSections
import Theorems.hex_3c.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_pow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open GlobalTheory GlobalTheory.FamGerm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GermValuation
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {D : DegData V (maximalIdeal V)} {F : Type} [Field F] [Algebra (FractionRing V) F]
namespace GlobalTheory.GermValuation
theorem _root_.solution {k : ℕ} {α : D.toPre.X}
    {s : LB.Sec (LB.LinComb D.toPre.P.L (DegPre.famφ D.toPre F α) (DegPre.famε k))} {x : F} (h : Val0 D F k α s x)
    (z : (TF (R := V) F).left) {J} (hJ : Good D.toPre.P.L z J) :
    sval s (DegPre.zF D.toPre F).left z J = cst (V := F) (Z := (TF (R := V) F).left) (𝟙 _) z x *
      (val (Z := (TF (R := V) F).left) D.toPre.rigK (jFK (R := V) F) z J ^ k).val := by
  obtain ⟨τ, -, hc, he⟩ := h
  have T := val_corr hJ hc (𝟙 _)
  rw [val_pull hJ, val_pow, Category.id_comp,
    val_of τ (𝟙 _) z J (fun i => J ((DegPre.zF D.toPre F).left ≫ DegPre.famφ D.toPre F α i))
      (fun i => by rw [Category.id_comp])] at T
  rw [← T]
  have hy' := hJ.mem (DegPre.famφ D.toPre F α) (DegPre.zF D.toPre F).left
  have hy : z ∈ LB.wchart D.toPre.P.L (fun i => (DegPre.zF D.toPre F).left ≫ DegPre.famφ D.toPre F α i)
      (fun i => J ((DegPre.zF D.toPre F).left ≫ DegPre.famφ D.toPre F α i)) :=
    Set.mem_iInter.2 fun i => Set.mem_iInter.1 hy' i
  have e := congrArg (gs (𝟙 _) z _) (he (fun i => J ((DegPre.zF D.toPre F).left ≫ DegPre.famφ D.toPre F α i)))
  have l := (gs_res (𝟙 _) z _ hy _).symm.trans e
  refine Eq.trans ?_ (l.trans ((gs_mul (𝟙 _) z _ hy _ _).trans (congrArg₂ (· * ·) (gs_res (𝟙 _) z le_top hy _)
    (gs_unit (𝟙 _) z _ hy _))))
  refine Eq.trans ?_ (gs_pull (𝟙 _) (DegPre.zF D.toPre F).left z _ hy' _).symm
  rw [Category.id_comp]
  rfl
end GlobalTheory.GermValuation
