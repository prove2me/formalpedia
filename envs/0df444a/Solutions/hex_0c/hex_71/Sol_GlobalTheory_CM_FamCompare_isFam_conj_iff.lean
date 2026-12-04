-- Prove2me | solution 1 for GlobalTheory.CM.FamCompare.isFam_conj_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:28:35.085487+00:00
-- url     : https://prove2.me/submissions/0d5a7eba-56b4-46f7-ac95-ff00fe11822e

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_31.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_EllipticFibrePrincipalData
import Definitions.hex_4a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKroneckerCharIff
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsEtaMeanOfIsKroneckerChar
import Definitions.hex_3a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsConjAction
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
import Definitions.hex_24.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_T2SpacePtsOverOfIsSeparated
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsDerivAt0NotIsDerivAlong
import Definitions.hex_78.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalRootReZeroImSq
import Theorems.hex_b6.hex_4c.Thm_GlobalTheory_CM_FamCompare_isLinearHom_iff
import Theorems.hex_ac.hex_26.Thm_GlobalTheory_CM_FamCompare_barK_wK
import Theorems.hex_2e.hex_48.Thm_GlobalTheory_CM_FamCompare_barK_kForm
import Theorems.hex_68.hex_a9.Thm_GlobalTheory_CM_FamCompare_isKForm_iff
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.FamCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {R : Type} [CommRing R] {ω : R}
variable {C : Ell H R ω} {T : PAT H (Sp R)} {D : Datum H} {L : Submodule (𝓞 E) D.La} {φ : L → (C.P.A ⟶ T.t.G)}
  {ε : ℤˣ} {h : D.La → D.La → OK H}
namespace GlobalTheory.CM.FamCompare
theorem _root_.solution (hh : IsKForm D ε h) : IsFam (conjEll C) T h L φ ↔ EllipticFibrePrincipalData.IsHomFam C T.t L ε false φ := by
  obtain rfl := (isKForm_iff h).1 hh
  have e₁ : (conjEll C).act.act (wK H) = C.act.act (EllipticFibrePrincipalData.wSide H false) := congrArg C.act.act barK_wK
  have e₂ : ∀ a b, (conjEll C).act.act (EllipticFibrePrincipalData.kForm D ε true a b) = C.act.act (EllipticFibrePrincipalData.kForm D ε false a b) :=
    fun a b => congrArg C.act.act (barK_kForm D ε a b)
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨fun x => (a x).1, b, c, fun x => e₁ ▸ (a x).2 (wK H), fun x y => e₂ x y ▸ d x y⟩,
    fun k => ⟨fun x => (isLinearHom_iff _ _ _).2 ⟨k.hom x, e₁.symm ▸ k.side x⟩, k.add, k.smul,
      fun x y => (e₂ x y).symm ▸ k.lam x y⟩⟩
end GlobalTheory.CM.FamCompare
