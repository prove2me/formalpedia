-- Prove2me | solution 1 for GlobalTheory.ArcSpecialise.exists_lift_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:01:39.905942+00:00
-- url     : https://prove2.me/submissions/14aa1020-89d7-4821-9324-f4cdd811b428

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_d6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullFOfGenRel
import Theorems.hex_03.hex_0c.Thm_GlobalTheory_ArcPull_exists_down_om
import Theorems.hex_be.hex_e1.Thm_GlobalTheory_ArcPull_mul_push
import Theorems.hex_dd.hex_ae.Thm_GlobalTheory_ArcPull_pmaps_om
import Theorems.hex_8d.hex_cc.Thm_GlobalTheory_ArcTransport_cub_push
import Theorems.hex_28.hex_d8.Thm_GlobalTheory_ArcTransport_genRel_val
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
open GlobalTheory GlobalTheory.ArcSpecialise
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull (om pmaps_om exists_down_om mul_push)
open GlobalTheory.ArcTransport (unitStk genRel_val cub_push GtRel)
open scoped CategoryTheory.Obj
open NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
namespace GlobalTheory.ArcSpecialise
theorem _root_.solution {S F : Type} [CommRing S] [IsLocalRing S] [Field F] (π : S →+* F) [IsLocalHom π] (κ : F →+* S)
    (hπ : spMap π ≫ spMap κ = 𝟙 _) (ξ : Sp S ⟶ Y.X) (yF : Sp F ⟶ Xo.XF c) (h₁ : yF ≫ Y.j = spMap π ≫ ξ)
    (h₂ : ξ ≫ Y.s = spMap κ ≫ spMap π ≫ ξ ≫ Y.s) : ∃ yS : Sp S ⟶ Xo.XF c, yS ≫ Y.j = ξ ∧ spMap π ≫ yS = yF := by
  have h₁' : yF ≫ Y.jQ ≫ pullback.fst _ _ = spMap π ≫ ξ := h₁
  let ℓ : Sp S ⟶ pullback Y.s (spMap β) := pullback.lift ξ (spMap κ ≫ yF ≫ Y.jQ ≫ pullback.snd _ _) (by
    rw [h₂]
    simp only [Category.assoc, ← pullback.condition]
    rw [reassoc_of% h₁'])
  have ℓ₁ : ℓ ≫ pullback.fst _ _ = ξ := pullback.lift_fst _ _ _
  have ℓ₂ : ℓ ≫ pullback.snd _ _ = spMap κ ≫ yF ≫ Y.jQ ≫ pullback.snd _ _ := pullback.lift_snd _ _ _
  have hℓ : spMap π ≫ ℓ = yF ≫ Y.jQ := by
    apply pullback.hom_ext
    · rw [Category.assoc, ℓ₁, Category.assoc, h₁']
    · rw [Category.assoc, ℓ₂, ← Category.assoc, hπ, Category.id_comp, Category.assoc]
  have := Y.jQ_open
  have hr : Set.range ℓ ⊆ Set.range Y.jQ := by
    rintro _ ⟨x, rfl⟩
    have h0 : ℓ (IsLocalRing.closedPoint S) ∈ Set.range Y.jQ := by
      rw [← IsLocalRing.comap_closedPoint π]
      exact ⟨yF (IsLocalRing.closedPoint F), (congrArg (fun q => q (IsLocalRing.closedPoint F)) hℓ).symm⟩
    exact ((IsLocalRing.specializes_closedPoint x).map ℓ.continuous).mem_open Y.jQ.isOpenEmbedding.isOpen_range h0
  refine ⟨IsOpenImmersion.lift Y.jQ ℓ hr, ?_, ?_⟩
  · show _ ≫ Y.jQ ≫ pullback.fst _ _ = ξ
    rw [← Category.assoc, IsOpenImmersion.lift_fac, ℓ₁]
  · rw [← cancel_mono Y.jQ, Category.assoc, IsOpenImmersion.lift_fac, hℓ]
end GlobalTheory.ArcSpecialise
