-- Prove2me | solution 1 for GlobalTheory.ThetaSysOfObj.exists_unit_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:01:35.4341+00:00
-- url     : https://prove2.me/submissions/4a0839f3-af93-4693-9ea1-94b8519f4428

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_1e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevelStatement
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_58.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymLiftGlobal
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_94.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChange
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBase
import Definitions.hex_a7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnit
import Definitions.hex_a9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsBigThetaSysWithAction
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_43.hex_54.Thm_GlobalTheory_EmbPull_isGenSec_pullS
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_c0.hex_b1.Thm_GlobalTheory_ThetaBaseChange_isThetaPtOver_pull_of_gen
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ThetaCompare_Reg_pow
import Theorems.hex_89.hex_8e.Thm_GlobalTheory_ThetaCoord_isGenSec_pullS
import Theorems.hex_d9.hex_dd.Thm_GlobalTheory_ThetaLocal_exists_isThetaPtOver
import Theorems.hex_51.hex_f1.Thm_GlobalTheory_ThetaPtMove_isGenSec_pullS
import Theorems.hex_44.hex_80.Thm_GlobalTheory_ThetaUniq_exists_unit_over
import Theorems.hex_39.hex_7f.Thm_GlobalTheory_ThetaUniq_isThetaPtOver_of_local
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_b4.hex_73.Thm_GlobalTheory_exists_symLift_global
import Theorems.hex_ef.hex_19.Thm_GlobalTheory_thetaPt_eq_unit_mul_th
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models GlobalTheory.ZM
open Classical
open GlobalTheory GlobalTheory.ThetaSysOfObj
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH GlobalTheory.SymBaseChange
namespace GlobalTheory.ThetaSysOfObj
theorem _root_.solution (hL : Laws) (hL₂ : Laws2) {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
    [hb : ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) {I : Type} (x : I → (baseOver (Sp S.R) ⟶ ρ.P.A))
    (a : I → S.Gam) (hx : ∀ i, x i ^ (S.r * S.N) = ρ.pt (a i)) (v : I → Ω) {m : ℕ} (hm : m = S.r * S.N)
    (w : Over.mk (spMap S.R.val.toRingHom) ⟶ baseOver (Sp S.R)) (hw : w.left = spMap S.R.val.toRingHom)
    (H : IsThetaPt ρ.P m (fun i => w ≫ x i)
      (fun i => (Scheme.ΓSpecIso (CommRingCat.of Ω)).inv.hom (v i))) :
    ∃ c : Ω, c ≠ 0 ∧ ∀ i, ∃ e : ℕ, v i = c * algebraMap o Ω (S.ζ ^ e) * S.th (a i) := by
  subst hm
  have := hb.ded
  have : IsNoetherianRing S.R := isNoetherianRing_of_fg S.fg
  have hu : IsUnit (((S.r * S.N) ^ 2 : ℕ) : Γ(Sp S.R, ⊤)) := by
    have := ((S.unit.map (algebraMap o S.R)).map (Scheme.ΓSpecIso (CommRingCat.of S.R)).inv.hom).pow 2
    rwa [map_natCast, map_natCast, ← Nat.cast_pow] at this
  obtain ⟨α, hα⟩ := hL.mulPull _ ρ.P (S.r * S.N)
  have hth : IsGenSec ρ.P.A ρ.P.L 1 ρ.th₁ := fun s => by
    obtain ⟨r, hr, -⟩ := ρ.th₁_basis s
    exact ⟨r 0, fun j => (hr j).trans (Fin.sum_univ_one _)⟩
  have lift : ∀ (z : ℤ), z = ((S.r * S.N) ^ 2 : ℕ) → ∀ i, ∃ θ : ThetaGrp ρ.P.A ρ.P.L z (baseOver (Sp S.R)),
      SymLift ρ.P.A ρ.P.L z ((S.r * S.N) ^ 2) (x i) θ := by
    rintro _ rfl i
    exact exists_symLift_global hL _ ρ.P _ H.1.pow hu _ _ (by rw [sq, pow_mul, hx, (ρ.fr_tors (a i)).1])
  obtain ⟨v₁, h₁⟩ := ThetaLocal.exists_isThetaPtOver ρ.P _ α hα x ρ.th₁ hth (lift _ (Nat.cast_pow _ _).symm)
  let iso := Scheme.ΓSpecIso (CommRingCat.of S.R)
  obtain ⟨v₂, rfl⟩ : ∃ v₂ : I → S.R, v₁ = fun i => fn (v₂ i) :=
    ⟨fun i => iso.hom.hom (v₁ i), funext fun i => (iso.hom_inv_id_apply (v₁ i)).symm⟩
  obtain ⟨c, hc⟩ := thetaPt_eq_unit_mul_th hL o Ω S ρ I x a v₂ hx h₁
  have : IsAffine (Over.mk (spMap S.R.val.toRingHom)).left := inferInstanceAs (IsAffine (Spec _))
  have : IsAffine (baseOver (Sp S.R)).left := inferInstanceAs (IsAffine (Spec _))
  have h₂ := ThetaBaseChange.isThetaPtOver_pull_of_gen ρ.P h₁ w
    fun _ => EmbPull.isGenSec_pullS ρ.P hL₂.secBaseChangeAny w
  let e : Γ(Sp Ω, ⊤) ≃+* Ω := (Scheme.ΓSpecIso (CommRingCat.of Ω)).commRingCatIsoToRingEquiv
  haveI : IsLocalRing Γ((Over.mk (spMap S.R.val.toRingHom)).left, ⊤) := e.symm.isLocalRing
  obtain ⟨d, hd⟩ := ThetaUniq.exists_unit_over hL.globalFns ρ.P H.1 h₂ (ThetaUniq.isThetaPtOver_of_local _ _ H)
  refine ⟨e d.val * (c : S.R), mul_ne_zero (d.isUnit.map e).ne_zero (c.isUnit.map S.R.val).ne_zero, fun i => ?_⟩
  obtain ⟨m, hm⟩ := hc i
  have q := (congrArg e (hd i)).trans (map_mul e _ _)
  have q₂ : w.left.appTop.hom (fn (v₂ i)) = e.symm (v₂ i) := by
    rw [hw]
    exact (congrArg (fun q => q.hom (v₂ i))
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom S.R.val.toRingHom))).symm
  refine ⟨m, (e.apply_symm_apply (v i)).symm.trans (q.trans ?_)⟩
  rw [q₂, e.apply_symm_apply, hm, _root_.mul_assoc, _root_.mul_assoc, _root_.mul_assoc]
end GlobalTheory.ThetaSysOfObj
