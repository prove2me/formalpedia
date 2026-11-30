-- Prove2me | solution 1 for GlobalTheory.NablaPinCompare.isGaugedChart_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:19:49.687459+00:00
-- url     : https://prove2.me/submissions/02626980-da96-4a4e-a079-62e45a41a587

import Mathlib
import Definitions.hex_da.hex_d2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HarmonicChartValues
import Definitions.hex_68.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifBijectiveOfParam
import Definitions.hex_de.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecondCubicalLawIffClause
import Definitions.hex_9d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsGermGIffExistsFrame
import Definitions.hex_7b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NilpotentSubOrigin
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_8d.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTie
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_25.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GEWick
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsNabNotIsNablaPin
import Theorems.hex_ca.hex_0a.Thm_GlobalTheory_NablaPinCompare_frameEquiv_eq
import Theorems.hex_cc.hex_bf.Thm_GlobalTheory_NablaPinCompare_isRigAtZero_iff
import Theorems.hex_f3.hex_89.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_val_eL_trunc
import Theorems.hex_9b.hex_94.Thm_GlobalTheory_ChartCompare_isChartOf_iff_framed
import Theorems.hex_27.hex_88.Thm_GlobalTheory_FrameCompare_realises_iff
import Theorems.hex_ef.hex_62.Thm_GlobalTheory_GermSectionCompare_isFrameLVia_iff
import Theorems.hex_36.hex_d7.Thm_GlobalTheory_GermSectionCompare_isPrim_iff_isPrimG
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr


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
open GlobalTheory GlobalTheory.NablaPinCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws GlobalTheory.IndefiniteRowSideFullHecke.PrimitiveGermFrames GlobalTheory.IndefiniteRowSideFullHecke.HarmonicChartValues GlobalTheory.GermSectionCompare
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable {S : Type} [CommRing S] [Algebra c.F S] {y : FrPt Xo c S}
variable {d : ℕ} {j : JetPts Xo.univ.t.G y.x d} {e : FrameFam Xo.univ.t.G y.x Xo.univ.t.PP.L j} {B : FBar H S d}
  {cf : Lt1 Dw → Fin d → S} {h : Germ.PS S 2 d} {eL : FrameL Xo.univ.t.G y.x Xo.univ.t.PP.L j}
namespace GlobalTheory.NablaPinCompare
theorem _root_.solution : IsGaugedChart y j e B cf h eL ↔
    letI := H.starRing
    letI := ratAlg c S
    ∃ wP : PrimTyG Xo.univ.t,
      (IsChartG Xo.univ.t y.x d B.G.F B.A.act (fun ℓ : Lt1 Dw => y.u ℓ.1 ℓ.2) cf (chartEquiv _ y.x j) ∧
        IsFrameG Xo.univ.t y.x d (chartEquiv _ y.x j) B.G.F B.A.act B.ph1 B.ph2 B.sy B.ad (frameEquiv _ y.x j e) ∧
        IsPrimG Xo.univ.t wP ∧ B.IsCanonGauge S h ∧
        Rig0G Xo.univ.t y.x d (chartEquiv _ y.x j) B.A.act (frameEquiv _ y.x j e) wP) ∧
      FrTrunc Xo.univ.t y.x d (chartEquiv _ y.x j) (frameEquiv _ y.x j e) ∧
      ∀ m, (eL m).IsGen ∧ LB.Gen.Corr Xo.univ.t.PP.L _ _ _ _ (eL m)
        (eLG Xo.univ.t y.x d (chartEquiv _ y.x j) B.A.act (frameEquiv _ y.x j e) wP m) := by
  letI := H.starRing
  letI := ratAlg c S
  have tr : ∀ wP : PrimTyG Xo.univ.t,
      IsChartG Xo.univ.t y.x d B.G.F B.A.act (fun ℓ : Lt1 Dw => y.u ℓ.1 ℓ.2) cf (chartEquiv _ y.x j) →
      FrTrunc Xo.univ.t y.x d (chartEquiv _ y.x j) (frameEquiv _ y.x j e) →
      (∀ m, (eL m).IsGen ∧ LB.Gen.Corr Xo.univ.t.PP.L _ _ _ _ (eL m)
        (eLG Xo.univ.t y.x d (chartEquiv _ y.x j) B.A.act (frameEquiv _ y.x j e) wP m)) →
      ∀ m z J, Good Xo.univ.t.PP.L z J → val (eL (m + 1)) (ρT y.x d m).left z J = val (eL m) (𝟙 _) z J :=
    fun wP hc ht hL m z J hJ => (val_corr hJ (hL (m + 1)).2 _).trans
      ((val_eL_trunc hc _ wP ht m z J hJ).trans (val_corr hJ (hL m).2 _).symm)
  constructor
  · rintro ⟨hc, hr, hg, ⟨-, w, hw, hL⟩, h0⟩
    have hc' := (ChartCompare.isChartOf_iff_framed y j B.G B.A cf).1 hc
    obtain ⟨-, hf, ht⟩ := (FrameCompare.realises_iff e B).1 hr
    rw [← frameEquiv_eq] at hf ht
    have hL' := ((isFrameLVia_iff B.A.act e w eL).1 hL).2.2
    exact ⟨_, ⟨hc', hf, (isPrim_iff_isPrimG _ w).1 hw, hg,
      (isRigAtZero_iff eL (tr _ hc' ht hL') (hL' 0).2).1 h0⟩, ht, hL'⟩
  · rintro ⟨wP, ⟨hc', hf, hw, hg, h0⟩, ht, hL'⟩
    obtain ⟨w, rfl⟩ := (primEquiv Xo.univ.t).surjective wP
    have hc := (ChartCompare.isChartOf_iff_framed y j B.G B.A cf).2 hc'
    have hr : Realises Xo.univ.t y.x j e B := (FrameCompare.realises_iff e B).2
      ⟨⟨fun _ => rfl, hc.1, hc.2.1, hc.2.2.1⟩, by rw [← frameEquiv_eq]; exact ⟨hf, ht⟩⟩
    exact ⟨hc, hr, hg, ⟨hc.1, w, (isPrim_iff_isPrimG _ w).2 hw,
      (isFrameLVia_iff B.A.act e w eL).2 ⟨hr.2.2.2.2.1, hc.2.2.1 H.w0, hL'⟩⟩,
      (isRigAtZero_iff eL (tr _ hc' ht hL') (hL' 0).2).2 h0⟩
end GlobalTheory.NablaPinCompare
