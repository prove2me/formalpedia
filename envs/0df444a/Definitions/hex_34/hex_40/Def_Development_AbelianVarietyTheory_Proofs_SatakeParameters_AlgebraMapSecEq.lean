-- Prove2me | Definitions.hex_34.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlgebraMapSecEq
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlgebraMapSecEq
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T19:46:18.205032+00:00
-- url     : https://prove2.me/theorems/344018b3-1a1a-50fd-9854-096764e8f387
-- title:
--   Algebra Map Sec Eq
-- statement:
--   Definitions and structural lemmas for Algebra Map Sec Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AlgebraMapSecEq.lean

import Mathlib
import Definitions.hex_92.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ToPtIdPtBijective
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsPowMulPowEqOfIsZeroCechH
import Theorems.hex_b1.hex_b1.Thm_GlobalTheory_CechDR_IsPull1_smul
import Theorems.hex_5a.hex_c2.Thm_GlobalTheory_CechDR_IsPull2_smul
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_4c.hex_44.Thm_GlobalTheory_HodgeCoh_totH_succ
import Theorems.hex_e9.hex_74.Thm_GlobalTheory_HodgeCoh_totH_zero
import Theorems.hex_14.hex_1f.Thm_GlobalTheory_HodgeCoh_totV_zero
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_95.hex_b0.Thm_GlobalTheory_QCoh_res_res
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.HodgeCoh.totH_succ
attribute [local simp] GlobalTheory.HodgeCoh.totH_zero
attribute [local simp] GlobalTheory.HodgeCoh.totV_zero
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.HodgeCoh
open GlobalTheory.CatCoh GlobalTheory.CechDR
variable {k : Type} [CommRing k] {X X' : Scheme.{0}}
def affIncl (X : Scheme.{0}) : X.affineOpens ⥤ X.Opens :=
  Monotone.functor (f := fun U : X.affineOpens ↦ U.1) fun _ _ h ↦ h
def affSec (s : X ⟶ Sp k) (q : ℕ) : AffOp X ⥤ ModuleCat.{0} k :=
  letI := algΓ s
  (affIncl X).op ⋙ sectionsPresheaf k (Omega s q)
theorem algebraMap_sec_eq (s : X ⟶ Sp k) (U : X.Opens) (r : k) :
    letI := algΓ s
    algebraMap k (Sec s U) r = restrictGlobal X U (algebraMap k Γ(X, ⊤) r) := rfl
theorem toOm_smul_k (s : X ⟶ Sp k) (q : ℕ) (U : X.Opens) (r : k) (x : OmU s U q) :
    letI := algΓ s
    toOm s q U (r • x) = restrictGlobal X U (algebraMap k Γ(X, ⊤) r) • toOm s q U x := by
  letI := algΓ s
  rw [algebra_compatible_smul (Sec s U) r x, map_smul, algebraMap_sec_eq]
  rfl
def omSecEquiv (s : X ⟶ Sp k) (q : ℕ) (U : X.affineOpens) :
    letI := algΓ s
    OmU s U.1 q ≃ₗ[k] sectionsOn (Omega s q) U.1 :=
  letI := algΓ s
  { (toOmEquiv s q U.2).toAddEquiv.trans (sectionsOn.toΓ (Omega s q) U.1).symm with
    map_smul' := fun r x ↦ (sectionsOn.toΓ (Omega s q) U.1).injective (by
      change toOm s q U.1 (r • x) = _
      rw [toOm_smul_k, sectionsOn.toΓ_smul]
      rfl) }
def omSecIso (s : X ⟶ Sp k) (q : ℕ) : OmF (OAff s) q ≅ affSec s q :=
  letI := algΓ s
  NatIso.ofComponents (fun U ↦ (omSecEquiv s q U.unop).toModuleIso) (fun {U V} a ↦ by
    ext x
    apply (sectionsOn.toΓ (Omega s q) V.unop.1).injective
    exact (res_toOm s q (leOfHom a.unop) x).symm)
section Pair
variable {s : X ⟶ Sp k} {s' : X' ⟶ Sp k} {f : X' ⟶ X}
def pairPtX' (hf : f ≫ s = s') : CoefMap (RingHom.id k) (OPt s) (OPair f s') :=
  ptCoef (F := OPair f s') (fun p ↦ affPt s' p.unop.1.1 ≫ f)
    (fun p ↦ (Category.assoc _ _ _).trans
      ((congrArg (fun g ↦ affPt s' p.unop.1.1 ≫ g) hf).trans (affPt_w s' p.unop.1.1)))
    (fun _ _ a ↦ (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ f) (affPt_res s' (Pair.le_fst (leOfHom a.unop)))))
def pairPtX (hf : f ≫ s = s') : CoefMap (RingHom.id k) (OPt s) (OPair f s') where
  G := pairSnd f ⋙ (affCoef s).G
  α p := (pairPull (over_id hf)).α p
  naturality φ b := (pairPull (over_id hf)).naturality φ b
  smul p r b := (pairPull (over_id hf)).smul p r b
def secPullAlg (hf : f ≫ s = s') (p : Pair f) :
    (OPt s).obj ((pairPtX hf).G.obj (op p)) ⟶ (OPt s).obj ((pairPtX' hf).G.obj (op p)) :=
  CommAlgCat.ofHom
    { toRingHom := secPull s s' p
      commutes' := fun r ↦ by
        have e := semiHom_secPull (over_id hf) p r 1
        simp only [smul_eq_mul, mul_one, map_one] at e
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact e }
def pairPtθ (hf : f ≫ s = s') : (pairPtX hf).G ⟶ (pairPtX' hf).G where
  app p := ⟨secPullAlg hf p.unop, secPull_affPt s s' p.unop⟩
  naturality p q a := AffPt.hom_ext (CommAlgCat.hom_ext (AlgHom.ext fun b ↦
    ((pairPull (over_id hf)).naturality a b)))
end Pair
section PairSec
variable {s : X ⟶ Sp k} {s' : X' ⟶ Sp k} {f : X' ⟶ X}
def pairSecMor (hf : f ≫ s = s') (q : ℕ) :
    GlobalTheory.CatH.Mor (affSec s q) (pairFst f ⋙ affSec s' q) (RingHom.id k) :=
  letI := algΓ s
  letI := algΓ s'
  { G := pairSnd f
    τ p := (sectionsOn.res k (Omega s' q) p.unop.2).comp
      (sectionsOn.mapOver (appTop_algebraMap hf) (omegaPull hf q) p.unop.1.2.1)
    nat := fun {p p'} a x ↦
      (congrArg (sectionsOn.res k (Omega s' q) p'.unop.2) (sectionsOn.mapOver_res
        (appTop_algebraMap hf) (omegaPull hf q) (Pair.le_snd (leOfHom a.unop)) x)).trans
        ((sectionsOn.res_res k _ _ _ _).trans (sectionsOn.res_res k _ _ _ _).symm) }
end PairSec
end GlobalTheory.HodgeCoh


