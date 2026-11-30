-- Prove2me | solution 1 for GlobalTheory.ArcLie.cv_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:17:23.930049+00:00
-- url     : https://prove2.me/submissions/a7b3e76b-aca2-4269-bdda-155205d87f8a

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
import Theorems.hex_6c.hex_85.Thm_GlobalTheory_ArcLie_Cv_mul
import Theorems.hex_b9.hex_e4.Thm_GlobalTheory_ArcLie_Cv_sub
import Theorems.hex_40.hex_20.Thm_GlobalTheory_ArcLie_Cv_inv
import Theorems.hex_bd.hex_b3.Thm_GlobalTheory_ArcLie_exists_frac
import Theorems.hex_12.hex_9d.Thm_GlobalTheory_ArcLie_le_iff_fst
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_ab.Thm_P2M_GlobalTheory_TanMod_spMap_comp__ec2060aa7fa9
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.HolHom
variable {A : Type} [CommRing A] {X : Scheme.{0}}
open scoped LaurentSeries
namespace GlobalTheory.ArcLie
theorem _root_.solution {Ω : Type} {p : Ω → ℂ} {R : Type} [CommRing R] (W : Sp (DualNumber R) ⟶ X) (V : X.Opens)
    (f : Γ(X, V)) (φ : R →+* ℂ⸨X⸩) (ψ : Ω → (R →+* ℂ)) (hc : ∀ r, Cv p (φ r) (fun ω => ψ ω r))
    (h : ⊤ ≤ (spMap (dualMap φ) ≫ W) ⁻¹ᵁ V) :
    (∀ᶠ ω in high p, ⊤ ≤ (spMap (dualMap (ψ ω)) ≫ W) ⁻¹ᵁ V) ∧
      Cv p (valR (spMap (dualMap φ) ≫ W) V f).snd (fun ω => (valR (spMap (dualMap (ψ ω)) ≫ W) V f).snd) := by
  rw [le_iff_fst, ← Category.assoc, TanMod.spMap_comp'] at h
  obtain ⟨H, r, h0, hr⟩ := exists_frac W V f _ h
  have h0' : φ H.fst ≠ 0 := by simpa [dualMap] using h0
  have key : ∀ (L : Type) [Field L] (χ : R →+* L), χ H.fst ≠ 0 → ⊤ ≤ (spMap (dualMap χ) ≫ W) ⁻¹ᵁ V ∧
      (valR (spMap (dualMap χ) ≫ W) V f).snd = (χ r.snd - χ r.fst * (χ H.fst)⁻¹ * χ H.snd) * (χ H.fst)⁻¹ := by
    intro L _ χ hχ
    obtain ⟨h1, h2⟩ := hr _ (dualMap χ) (by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
      simpa [dualMap] using hχ)
    refine ⟨h1, ?_⟩
    have h3 := congrArg TrivSqZeroExt.fst h2
    have h4 := congrArg TrivSqZeroExt.snd h2
    generalize valR (spMap (dualMap χ) ≫ W) V f = x at h3 h4
    simp [dualMap] at h3 h4
    rw [← h3, ← h4]
    field_simp
    ring
  obtain ⟨hne, hinv⟩ := (hc H.fst).inv h0'
  refine ⟨hne.mono fun ω hω => (key ℂ _ hω).1, ?_⟩
  rw [(key _ φ h0').2]
  exact (((hc _).sub (((hc _).mul hinv).mul (hc _))).mul hinv).congr (hne.mono fun ω hω => (key ℂ _ hω).2.symm)
end GlobalTheory.ArcLie
