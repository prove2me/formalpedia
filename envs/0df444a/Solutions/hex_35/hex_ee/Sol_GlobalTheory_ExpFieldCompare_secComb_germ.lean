-- Prove2me | solution 1 for GlobalTheory.ExpFieldCompare.secComb_germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:26:06.232889+00:00
-- url     : https://prove2.me/submissions/1638d989-8fbb-42fd-8e94-6b85a48385e9

import Mathlib
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_75.hex_47.Def_Development_AbelianVarietyTheory_BlockTheory_UniformisationCharts_BaseChangeCharts
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_8f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsExpandsFScale
import Theorems.hex_ae.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_fsum
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull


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
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
  (F : Type) [Field F] [Algebra (FractionRing R) F]
variable {k : ℕ}
namespace GlobalTheory.ExpFieldCompare
theorem _root_.solution (w : IndefiniteRowSideFullHecke.BaseChangeCharts.Ident U) {n : ℕ} (c : Fin n → F) (σ : Fin n → U.SecK k)
    (t : IndefiniteRowSideFullHecke.BaseChangeCharts.SecF F A k) {Z : Scheme.{0}} (r : Z ⟶ IndefiniteRowSideFullHecke.BaseChangeCharts.AF F A) (z : Z) (a : U.LG.L.ι) (b : A.L.ι)
    (hz : r z ∈ IndefiniteRowSideFullHecke.BaseChangeCharts.cmpW F U a b) :
    gs r z (IndefiniteRowSideFullHecke.BaseChangeCharts.cmpW F U a b) (@id Γ(IndefiniteRowSideFullHecke.BaseChangeCharts.AF F A, IndefiniteRowSideFullHecke.BaseChangeCharts.cmpW F U a b)
        (pullU (IndefiniteRowSideFullHecke.BaseChangeCharts.toGK F U) _ (w.1.s (fun _ => a, fun _ => b))).val ^ k *
      ((IndefiniteRowSideFullHecke.BaseChangeCharts.AF F A).presheaf.map (homOfLE (IndefiniteRowSideFullHecke.BaseChangeCharts.cmpW_le_L F U k a b)).op).hom (t.f (fun _ => b))) =
      (isoVal w.1 (r ≫ IndefiniteRowSideFullHecke.BaseChangeCharts.toGK F U) z a b ^ (k : ℤ)).val * powVal t r z b ∧
    gs r z (IndefiniteRowSideFullHecke.BaseChangeCharts.cmpW F U a b) (∑ i, @id Γ(IndefiniteRowSideFullHecke.BaseChangeCharts.AF F A, IndefiniteRowSideFullHecke.BaseChangeCharts.cmpW F U a b)
        (liftFun A.A (T := TFK (R := R) F) (IndefiniteRowSideFullHecke.BaseChangeCharts.cmpW F U a b)
        ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom (c i))) *
      ((IndefiniteRowSideFullHecke.BaseChangeCharts.AF F A).presheaf.map (homOfLE (IndefiniteRowSideFullHecke.BaseChangeCharts.cmpW_le_LG F U a b)).op).hom
        (((IndefiniteRowSideFullHecke.BaseChangeCharts.toGK F U).app _).hom ((σ i).f (fun _ => a)))) =
      ∑ i, constVal (r ≫ abelianBase A F) z (c i) * powVal (σ i) (r ≫ IndefiniteRowSideFullHecke.BaseChangeCharts.toGK F U) z a := by
  refine ⟨(gs_mul r z _ hz _ _).trans (congrArg₂ (· * ·) ?_ (gs_res r z _ hz _)),
    (gs_fsum r z _ hz _ _).trans (Finset.sum_congr rfl fun i _ => (gs_mul r z _ hz _ _).trans
      (congrArg₂ (· * ·) (gs_const (abelianBase A F) r z _ hz (c i)) ((gs_res r z
        (IndefiniteRowSideFullHecke.BaseChangeCharts.cmpW_le_LG F U a b) hz _).trans (gs_pull r (IndefiniteRowSideFullHecke.BaseChangeCharts.toGK F U) z
        (LB.wchart U.LG.L (fun _ : Fin 1 => pullback.fst G.hom (jK R)) (fun _ => a))
        (IndefiniteRowSideFullHecke.BaseChangeCharts.cmpW_le_LG F U a b hz) _))))⟩
  refine (gs_unit r z _ hz (@id Γ(IndefiniteRowSideFullHecke.BaseChangeCharts.AF F A, IndefiniteRowSideFullHecke.BaseChangeCharts.cmpW F U a b)ˣ
    (pullU (IndefiniteRowSideFullHecke.BaseChangeCharts.toGK F U) _ (w.1.s (fun _ => a, fun _ => b))) ^ k)).trans (congrArg Units.val ?_)
  rw [map_pow, zpow_natCast]
  exact congrArg (· ^ k) (gm_pull r _ z _ hz _)
end GlobalTheory.ExpFieldCompare
