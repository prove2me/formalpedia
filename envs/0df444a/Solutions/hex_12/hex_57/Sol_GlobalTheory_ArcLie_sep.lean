-- Prove2me | solution 1 for GlobalTheory.ArcLie.sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:13:20.87428+00:00
-- url     : https://prove2.me/submissions/618cdd61-40ad-4dbb-81ae-c667d1d96698

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_9a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DerivativeAlongTangentCombinationModuli
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_90.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameMatrixHasSum
import Theorems.hex_60.hex_7b.Thm_GlobalTheory_ArcLie_Cv_congr
import Theorems.hex_ad.hex_92.Thm_GlobalTheory_ArcLie_Cv_unique
import Theorems.hex_13.hex_38.Thm_GlobalTheory_ArcLie_lf_fst
import Theorems.hex_55.hex_95.Thm_GlobalTheory_ArcLie_lf_snd
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_ArcLie_lf_le_iff
import Theorems.hex_68.hex_54.Thm_GlobalTheory_ArcLie_snd_lf_comb
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_HolHom_IsDerivAt_unique
import Theorems.hex_fa.hex_3a.Thm_GlobalTheory_HolHom_point_ext
import Theorems.hex_40.hex_39.Thm_GlobalTheory_HolHom_valR_spMap
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_5a.hex_68.Thm_GlobalTheory_TanMod_exists_tangent_module
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_ab.Thm_P2M_GlobalTheory_TanMod_spMap_comp__ec2060aa7fa9
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcLie
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.HolHom GlobalTheory.TanMod GlobalTheory.ArcQ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β)
variable {S : Type} [CommRing S] [Algebra c.F S]
namespace GlobalTheory.ArcLie
theorem _root_.solution (y : FrPt Xo c S) (τ : E →+* ℂ) {V : Y.t.G.left.Opens} (hA : IsAffineOpen V)
    (hV : ⊤ ≤ unitAt Y (ptF y) ⁻¹ᵁ V) (a : Fin (Dw.mult τ) → S)
    (ha : ∀ f : Γ(Y.t.G.left, V), ∑ k, a k * (valR (lf Y y _ (y.tan τ k) ≫ Y.m.φ) V f).snd = 0) : a = 0 := by
  obtain ⟨N, _, _, ν, ρ, hinj, hr, hc, hρ, hs⟩ := exists_tangent_module E H Dw l Xo S y.x
  choose b hb using fun k => (hr _).1 (y.tan τ k)
  have hu : y.u τ = fun k => ν (b k) := funext fun k => (hb k).symm
  have ht : ∀ n, IsTanAt y.x (ν n) := fun n => (hr _).2 ⟨n, rfl⟩
  have hcomb : ∀ a', IsCombAt y.x (y.u τ) a' (ν (∑ k, a' k • b k)) := fun a' => by rw [hu, hc]
  have hle := (lf_le_iff Y y _ (ht (∑ k, a k • b k)) V).2 hV
  have h1 : spMap (epsMul (0 : S)) ≫ lf Y y _ (ht (∑ k, a k • b k)) = lf Y y _ (ht (∑ k, a k • b k)) := by
    refine Y.m.cart.1.hom_ext ?_ ?_
    · rw [Category.assoc]
      refine point_ext hA (TanDeriv.comp_top_le _ _ _ hle) hle fun f => ?_
      have h2 := (snd_lf_comb Y y τ a _ (ht _) (hcomb a) V hV f).trans (ha f)
      refine (valR_spMap _ _ _ hle f).trans ?_
      refine TrivSqZeroExt.ext ?_ (Eq.trans ?_ h2.symm) <;> simp [epsMul]
    · rw [Category.assoc, lf_snd, ← Category.assoc, spMap_comp']
      congr 2
      refine RingHom.ext fun r => ?_
      ext <;> simp [epsMul, TrivSqZeroExt.algebraMap_eq_inl]
  have h2 : ∑ k, a k • b k = 0 := by
    have h3 := congrArg (· ≫ Y.m0.toSABMap.φ) h1
    simp only [Category.assoc, lf_fst] at h3
    rw [← hs, zero_smul] at h3
    exact (hinj h3).symm
  have he : IsEigAt c τ (ν 0) := fun x => by rw [← hρ, ← hs, map_zero, smul_zero]
  refine (y.basis τ _ (ht 0) he).unique (h2 ▸ hcomb a) ?_
  simpa using hcomb 0
end GlobalTheory.ArcLie
