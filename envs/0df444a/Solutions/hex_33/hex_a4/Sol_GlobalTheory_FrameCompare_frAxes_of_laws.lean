-- Prove2me | solution 1 for GlobalTheory.FrameCompare.frAxes_of_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:10:13.977704+00:00
-- url     : https://prove2.me/submissions/d44de3fe-da11-442e-84b4-10e2a7f801c7

import Mathlib
import Definitions.hex_4d.hex_58.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_SymmetricAdjointUnits
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_de.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecondCubicalLawIffClause
import Theorems.hex_29.hex_c5.Thm_GlobalTheory_FrameCompare_mk_zero
import Theorems.hex_a4.hex_f9.Thm_GlobalTheory_FrameCompare_pp_zero
import Theorems.hex_8d.hex_d2.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_jet_hom_ext
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_7b.hex_ba.Thm_GlobalTheory_FrameBiextId_VV_one
import Theorems.hex_ac.hex_6c.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtThreePoints
import Theorems.hex_0e.hex_d2.Thm_GlobalTheory_FrameBiextId_formalSeriesValueAtThreePoints_eq_ev
import Theorems.hex_87.hex_14.Thm_GlobalTheory_FrameBiextId_frame_biext_dictionary_first_partial_law
import Theorems.hex_17.hex_16.Thm_GlobalTheory_FrameBiextId_frame_biext_dictionary_second_partial_law
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_88.hex_ab.Thm_GlobalTheory_FrameBiextId_jQ_X
import Theorems.hex_d5.hex_9e.Thm_GlobalTheory_FrameBiextId_op0
import Theorems.hex_30.hex_26.Thm_GlobalTheory_FrameBiextId_psJet_X
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_FrameBiextId_sq_gen
import Theorems.hex_40.hex_15.Thm_GlobalTheory_FrameBiextId_val_peG
import Theorems.hex_0d.hex_27.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__8d4277abb339
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtThreePoints
attribute [local simp] GlobalTheory.FrameBiextId.sq_gen



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD GlobalTheory.FrameBiextId
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw)
open MvPolynomial (X)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} (t : SAB H X0)
variable {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) {d : ℕ}

variable {t x0} {j : JetPts t.G x0 d} (e : FrameFam t.G x0 t.PP.L j)
variable (t)
variable {t} {x : ∀ m, jOG x0 d m 1 ⟶ t.G} {e' : ∀ m, FrTyG t x0 d x m} {G : FGLaw S d} {A : Germ.OAct (𝓞 E) G}
  (hz : ∀ m, homAt x0 (jetAug : Jet S (Fin 1 × Fin d) m →ₐ[S] S) ≫ x m = 1)
include hz
namespace GlobalTheory.FrameCompare
theorem _root_.solution {ph1 ph2 : PS S 3 d} {sy : PS S 2 d} {ad : 𝓞 E → PS S 2 d}
    (hf : IsFrameG t x0 d x G.F A.act ph1 ph2 sy ad e')
    (h1 : ev (n := 2) ![0, pt S d 0, pt S d 1] ph1 = 1) (h2 : ev (n := 2) ![pt S d 0, 0, pt S d 1] ph2 = 1) :
    FrAxes t x0 d x e' := by
  have hL := t.PP.isLB
  intro m
  have hid : (homAt x0 (jQ m (gen : Fin 1 → Q S d 1))).left = 𝟙 _ := by
    have : jQ m (gen : Fin 1 → Q S d 1) = AlgHom.id S _ := jet_hom_ext fun s => by
      rw [jQ_X]; exact psJet_X m _
    rw [this]; exact Spec.map_id _
  have z : ∀ i, (Ideal.Quotient.mk _ 0 : Jet S (Fin 1 × Fin d) m) = psJet m ((0 : Q S d 1).1 i) := mk_zero m
  refine ⟨corr_of_val hL fun y J hJ => ?_, corr_of_val hL fun y J hJ => ?_⟩
  · have e₀ := val_peG x hJ e' gen ![fun _ => 0, fun j => X ((0 : Fin 1), j)] 0 (gen 0)
      (by rintro ⟨l, j⟩; fin_cases l; exacts [z j, hX 0 j])
      (by rintro ⟨l, j⟩; fin_cases l; exacts [map_zero _, MvPolynomial.constantCoeff_X _ _])
    rw [map_zero, sq_gen, hid] at e₀
    have k := congrArg (sb ![(0 : Q S d 1), gen 0]) ((formalSeriesValueAtThreePoints_eq_ev ph1 0 (gen 0) (gen 1)).trans h1)
    rw [formalPointSubstitutionSeries_valueAtThreePoints, map_zero, sq_gen, sq_gen, map_one] at k
    have k' := (frame_biext_dictionary_first_partial_law hJ hf 0 0 (gen 0)).symm.trans ((congrArg (VV m y) k).trans (VV_one m y))
    rw [op0, pp_zero hz, (isCub_cubV t.cub hJ).face, _root_.one_mul, inv_mul_cancel, _root_.one_mul] at k'
    exact e₀.trans ((Units.ext k').trans (val_one _).symm)
  · have e₁ := val_peG x hJ e' gen ![fun j => X ((0 : Fin 1), j), fun _ => 0] (gen 0) 0
      (by rintro ⟨l, j⟩; fin_cases l; exacts [hX 0 j, z j])
      (by rintro ⟨l, j⟩; fin_cases l; exacts [MvPolynomial.constantCoeff_X _ _, map_zero _])
    rw [map_zero, sq_gen, hid] at e₁
    have k := congrArg (sb ![(gen 0 : Q S d 1), 0]) ((formalSeriesValueAtThreePoints_eq_ev ph2 (gen 0) 0 (gen 1)).trans h2)
    rw [formalPointSubstitutionSeries_valueAtThreePoints, map_zero, sq_gen, sq_gen, map_one] at k
    have k' := (frame_biext_dictionary_second_partial_law hJ hf (gen 0) 0 0).symm.trans ((congrArg (VV m y) k).trans (VV_one m y))
    rw [op0, pp_zero hz, (isCub_cubV t.cub hJ).face₂, _root_.one_mul, inv_mul_cancel, _root_.one_mul] at k'
    exact e₁.trans ((Units.ext k').trans (val_one _).symm)
end GlobalTheory.FrameCompare
