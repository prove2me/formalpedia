-- Prove2me | solution 1 for GlobalTheory.GenRatio.exists_val_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:05:09.464114+00:00
-- url     : https://prove2.me/submissions/0da13a25-2686-4b77-b569-f11b5198d48f

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_59.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecValuesComplexFibreAbelianScheme
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_02.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumThetaGeneratorChartRatio
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_65.hex_4f.Thm_GlobalTheory_PushInv_exists_lift
import Theorems.hex_5d.hex_8a.Thm_GlobalTheory_Reg_ChartInhab_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4b.hex_35.Thm_GlobalTheory_ThetaUnit_mem_basicOpen_iff_gs
import Theorems.hex_16.hex_b8.Thm_GlobalTheory_TorusExt_exists_lift
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.GenRatio
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory.Reg.ChartInhab GlobalTheory.Reg.LiftUnique
open scoped LaurentSeries
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable (Y : Model Xo c β) (V : Y.X.Opens) (s₀ : ∀ j, Γ(Y.t.G.left, Y.t.G.hom ⁻¹ᵁ V ⊓ Y.t.PP.L.U j))
  (w₀ : LB.Iso Y.oF.t.PP.L (Xo.univ.t.PP.L.pull Y.m0.toSABMap.φ)) (w₁ : LB.Iso Y.oF.t.PP.L (Y.t.PP.L.pull Y.m.φ))
variable {Y V s₀ w₀ w₁}
namespace GlobalTheory.GenRatio
theorem _root_.solution [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] {D₀ : Out.DegPre ℂ}
    {th : D₀.P.L.Sec} (h : ThNZ th) : ∃ (u : Out.GtPtF D₀ ℂ) (j : D₀.P.L.ι),
      valAt' (show Sp ℂ ⟶ _ from u.b.left) (D₀.P.L.U j) (th.f j) ≠ 0 := by
  obtain ⟨x, -, hx⟩ := h (IsLocalRing.closedPoint ℂ)
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  haveI := D₀.P.isAb.proper
  have : JacobsonSpace D₀.P.A.left := LocallyOfFiniteType.jacobsonSpace D₀.P.A.hom
  obtain ⟨y, hy, hc⟩ := nonempty_inter_closedPoints (Z := (D₀.P.A.left.basicOpen (th.f j) : Set _)) ⟨x, hj⟩
    (D₀.P.A.left.basicOpen (th.f j)).isOpen.isLocallyClosed
  have hb : pointOfClosedPoint (K := ℂ) D₀.P.A.hom y hc ≫ D₀.P.A.hom = (Out.TF (R := ℂ) ℂ).hom := by
    refine (pointOfClosedPoint_comp (K := ℂ) D₀.P.A.hom y hc).trans ?_
    show _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    exact (Spec.map_id _).symm
  obtain ⟨u, hu⟩ := TorusExt.exists_lift (D := D₀) (F := ℂ) (Over.homMk _ hb)
  refine ⟨u, j, ?_⟩
  rw [hu]
  show valAt' (pointOfClosedPoint (K := ℂ) D₀.P.A.hom y hc) _ _ ≠ 0
  have hq : ∀ q, pointOfClosedPoint (K := ℂ) D₀.P.A.hom y hc q = y := pointOfClosedPoint_apply (K := ℂ) _ y hc
  generalize pointOfClosedPoint (K := ℂ) D₀.P.A.hom y hc = b at hq
  let p : Sp ℂ := IsLocalRing.closedPoint ℂ
  have hm : b p ∈ D₀.P.A.left.basicOpen (th.f j) := (hq p).symm ▸ hy
  have hU : ⊤ ≤ b ⁻¹ᵁ D₀.P.L.U j := fun q _ => D₀.P.A.left.basicOpen_le _ (show b q ∈ _ from (hq q).symm ▸ hy)
  have hun := ((GlobalTheory.ThetaUnit.mem_basicOpen_iff_gs (th.f j) (x := b p) (hU (x := p) trivial)).1 hm).map (b.stalkMap p).hom
  rw [← gs_stalkMap b p _ (hU (x := p) trivial), TorusExt.gs_eq_stalkConst b p hU] at hun
  intro h0
  rw [show valF b _ (th.f j) = 0 from h0, map_zero] at hun
  exact not_isUnit_zero hun
end GlobalTheory.GenRatio
