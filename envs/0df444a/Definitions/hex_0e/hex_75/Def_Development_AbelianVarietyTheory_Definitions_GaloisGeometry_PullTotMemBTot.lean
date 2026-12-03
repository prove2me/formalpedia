-- Prove2me | Definitions.hex_0e.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PullTotMemBTot
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PullTotMemBTot
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T05:12:00.806156+00:00
-- url     : https://prove2.me/theorems/0e753747-b631-527e-a1dc-3b318c417712
-- title:
--   Pull Tot Mem BTot
-- statement:
--   Definitions and structural lemmas for Pull Tot Mem BTot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PullTotMemBTot.lean

import Mathlib
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
import Definitions.hex_1c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FaceFaceApply
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CoeEqAlgebraMapZeroEquiv
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_8f.hex_06.Thm_GlobalTheory_CechDR_SemiHom_mOm_dOm
import Theorems.hex_1e.hex_31.Thm_GlobalTheory_CechDR_pOm_comp
import Theorems.hex_ec.hex_3b.Thm_GlobalTheory_CechDR_pOm_dOm
import Theorems.hex_aa.hex_ab.Thm_GlobalTheory_CechDR_pOm_id
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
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
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory KaehlerDifferential
namespace GlobalTheory.HodgeCoh
open GlobalTheory.CatCoh GlobalTheory.CechDR
universe v u v' u' v'' u''
section Complex
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ CommAlgCat.{0} R)
def OmF (q : ℕ) : C ⥤ ModuleCat.{0} R where
  obj T := ModuleCat.of R (Om R (F.obj T) q)
  map φ := ModuleCat.ofHom (pOm F q φ)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun x ↦ pOm_id F x)
  map_comp φ ψ := ModuleCat.hom_ext (LinearMap.ext fun x ↦ pOm_comp F φ ψ x)
def dOmNat (q : ℕ) : OmF F q ⟶ OmF F (q + 1) where
  app T := ModuleCat.ofHom (dOm R (F.obj T) q)
  naturality _ _ φ := ModuleCat.hom_ext (LinearMap.ext fun x ↦ (pOm_dOm F φ x).symm)
abbrev Term (a q : ℕ) : Type (max u v) := CatH.Cn (OmF F q) a
abbrev dH (a q : ℕ) : Term F a q →ₗ[R] Term F (a + 1) q := CatH.d (OmF F q) a
def dV (a q : ℕ) : Term F a q →ₗ[R] Term F a (q + 1) :=
  (CatH.Mor.ofNatTrans (dOmNat F q)).pullC a
abbrev Bidegree (n : ℕ) : Type := {p : ℕ × ℕ // p.1 + p.2 = n}
abbrev Tot (n : ℕ) : Type (max u v) := ∀ p : Bidegree n, Term F p.1.1 p.1.2
def totH (n : ℕ) : Tot F n →ₗ[R] Tot F (n + 1) :=
  LinearMap.pi fun p ↦ match p with
    | ⟨(0, _), _⟩ => 0
    | ⟨(a + 1, q), h⟩ => dH F a q ∘ₗ LinearMap.proj (⟨(a, q), by omega⟩ : Bidegree n)
def totV (n : ℕ) : Tot F n →ₗ[R] Tot F (n + 1) :=
  LinearMap.pi fun p ↦ match p with
    | ⟨(_, 0), _⟩ => 0
    | ⟨(a, q + 1), h⟩ => (-1 : ℤ) ^ a • (dV F a q ∘ₗ LinearMap.proj (⟨(a, q), by omega⟩ : Bidegree n))
def dTot (n : ℕ) : Tot F n →ₗ[R] Tot F (n + 1) := totH F n + totV F n
section
variable {F} {n : ℕ} (c : Tot F n)
@[simp] theorem totV_succ {a q : ℕ} (h : a + (q + 1) = n + 1) :
    totV F n c ⟨(a, q + 1), h⟩ = (-1 : ℤ) ^ a • dV F a q (c ⟨(a, q), by omega⟩) := rfl
theorem dTot_apply (p : Bidegree (n + 1)) : dTot F n c p = totH F n c p + totV F n c p := rfl
end
def ZTot (n : ℕ) : Submodule R (Tot F n) := LinearMap.ker (dTot F n)
def BTot : ∀ n : ℕ, Submodule R (Tot F n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (dTot F n)
def Hyp (n : ℕ) : Type (max u v) := ZTot F n ⧸ (BTot F n).submoduleOf (ZTot F n)
instance (n : ℕ) : AddCommGroup (Hyp F n) := inferInstanceAs (AddCommGroup (_ ⧸ _))
instance (n : ℕ) : Module R (Hyp F n) := inferInstanceAs (Module R (_ ⧸ _))
def Hyp.mk (n : ℕ) : ZTot F n →ₗ[R] Hyp F n := Submodule.mkQ _
def TotF (p n : ℕ) : Submodule R (Tot F n) where
  carrier := {c | ∀ b : Bidegree n, b.1.2 < p → c b = 0}
  add_mem' hc hc' b hb := by rw [Pi.add_apply, hc b hb, hc' b hb, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r c hc b hb := by rw [Pi.smul_apply, hc b hb, smul_zero]
theorem TotF_anti {p p' : ℕ} (h : p ≤ p') (n : ℕ) : TotF F p' n ≤ TotF F p n :=
  fun _ hc b hb ↦ hc b (hb.trans_le h)
def ZF (p n : ℕ) : Submodule R (Tot F n) := TotF F p n ⊓ ZTot F n
def BF (p : ℕ) : ∀ n : ℕ, Submodule R (Tot F n)
  | 0 => ⊥
  | n + 1 => (TotF F p n).map (dTot F n)
theorem BF_le_BTot (p : ℕ) : ∀ n : ℕ, BF F p n ≤ BTot F n
  | 0 => le_rfl
  | _ + 1 => LinearMap.map_le_range
theorem BF_anti {p p' : ℕ} (h : p ≤ p') : ∀ n : ℕ, BF F p' n ≤ BF F p n
  | 0 => le_rfl
  | n + 1 => Submodule.map_mono (TotF_anti F h n)
def HypF (p n : ℕ) : Type (max u v) := ZF F p n ⧸ (BF F p n).submoduleOf (ZF F p n)
instance (p n : ℕ) : AddCommGroup (HypF F p n) := inferInstanceAs (AddCommGroup (_ ⧸ _))
instance (p n : ℕ) : Module R (HypF F p n) := inferInstanceAs (Module R (_ ⧸ _))
def HypF.mk (p n : ℕ) : ZF F p n →ₗ[R] HypF F p n := Submodule.mkQ _
def HypF.toHyp (p n : ℕ) : HypF F p n →ₗ[R] Hyp F n :=
  Submodule.mapQ _ _ (Submodule.inclusion inf_le_right) fun _ hc ↦ BF_le_BTot F p n hc
def HypF.incl {p p' : ℕ} (h : p ≤ p') (n : ℕ) : HypF F p' n →ₗ[R] HypF F p n :=
  Submodule.mapQ _ _ (Submodule.inclusion (inf_le_inf_right _ (TotF_anti F h n)))
    fun _ hc ↦ BF_anti F h n hc
def Hyp.fil (p n : ℕ) : Submodule R (Hyp F n) := LinearMap.range (HypF.toHyp F p n)
theorem dH_lead {a p n : ℕ} (h : a + p = n) (c : ZF F p n) : dH F a p (c.1 ⟨(a, p), h⟩) = 0 := by
  have e := congrFun (show dTot F n c.1 = 0 from c.2.2) ⟨(a + 1, p), by omega⟩
  have hV : totV F n c.1 ⟨(a + 1, p), by omega⟩ = 0 := by
    rcases p with _ | p
    · rfl
    · rw [totV_succ, c.2.1 _ (Nat.lt_succ_self p), map_zero, smul_zero]
  rwa [dTot_apply, hV, add_zero] at e
def leadZ {a p n : ℕ} (h : a + p = n) : ZF F p n →ₗ[R] LinearMap.ker (CatH.d (OmF F p) a) :=
  ((LinearMap.proj (⟨(a, p), h⟩ : Bidegree n)) ∘ₗ (ZF F p n).subtype).codRestrict _ (dH_lead F h)
def HypF.lead {a p n : ℕ} (h : a + p = n) : HypF F p n →ₗ[R] CatH.H (OmF F p) a :=
  Submodule.mapQ _ _ (leadZ F h) (by
    intro c hc
    change c.1 ⟨(a, p), h⟩ ∈ CatH.Bn (OmF F p) a
    have hc' : c.1 ∈ BF F p n := hc
    rcases n with _ | n
    · rw [show c.1 = 0 from hc']; exact zero_mem _
    obtain ⟨e, he, hd⟩ := hc'
    have hV : totV F n e ⟨(a, p), h⟩ = 0 := by
      rcases p with _ | p
      · rfl
      · rw [totV_succ, he _ (Nat.lt_succ_self p), map_zero, smul_zero]
    rw [← hd, dTot_apply, hV, add_zero]
    rcases a with _ | a
    · exact zero_mem _
    · exact ⟨_, rfl⟩)
end Complex
section Pull
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
  {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C'] {C'' : Type u''} [Category.{v''} C'']
  {σ : R →+* R'} {τ : R' →+* R''} {F : C ⥤ CommAlgCat.{0} R} {F' : C' ⥤ CommAlgCat.{0} R'}
  {F'' : C'' ⥤ CommAlgCat.{0} R''} (m : CoefMap σ F F')
def omMor (q : ℕ) : CatH.Mor (OmF F q) (OmF F' q) σ where
  G := m.G
  τ T := qOm m q T
  nat φ x := qOm_pOm m φ x
abbrev pullTerm (a q : ℕ) : Term F a q →ₛₗ[σ] Term F' a q := (omMor m q).pullC a
theorem dH_pullTerm {a q : ℕ} (c : Term F a q) :
    dH F' a q (pullTerm m a q c) = pullTerm m (a + 1) q (dH F a q c) := (omMor m q).d_pullC a c
theorem dV_pullTerm {a q : ℕ} (c : Term F a q) :
    dV F' a q (pullTerm m a q c) = pullTerm m a (q + 1) (dV F a q c) :=
  funext fun s ↦ ((semiHom_coef m _).mOm_dOm (c (s ⋙ m.G))).symm
def pullTot (n : ℕ) : Tot F n →ₛₗ[σ] Tot F' n where
  toFun c b := pullTerm m _ _ (c b)
  map_add' c c' := funext fun b ↦ map_add _ (c b) (c' b)
  map_smul' r c := funext fun b ↦ map_smulₛₗ (pullTerm m _ _) r (c b)
theorem pullTot_apply {n : ℕ} (c : Tot F n) (b : Bidegree n) :
    pullTot m n c b = pullTerm m _ _ (c b) := rfl
theorem dTot_pullTot {n : ℕ} (c : Tot F n) :
    dTot F' n (pullTot m n c) = pullTot m (n + 1) (dTot F n c) := by
  funext ⟨(a, q), h⟩
  rw [pullTot_apply, dTot_apply, dTot_apply, map_add]
  congr 1
  · rcases a with _ | a
    · exact (map_zero _).symm
    · exact dH_pullTerm m _
  · rcases q with _ | q
    · exact (map_zero _).symm
    · rw [totV_succ, totV_succ, map_zsmul, pullTot_apply, dV_pullTerm]
theorem pullTot_mem_ZTot {n : ℕ} {c : Tot F n} (hc : c ∈ ZTot F n) : pullTot m n c ∈ ZTot F' n := by
  change dTot F' n _ = 0
  rw [dTot_pullTot, show dTot F n c = 0 from hc, map_zero]
theorem pullTot_mem_TotF {p n : ℕ} {c : Tot F n} (hc : c ∈ TotF F p n) :
    pullTot m n c ∈ TotF F' p n := fun b hb ↦ by rw [pullTot_apply, hc b hb, map_zero]
theorem pullTot_mem_BTot : ∀ {n : ℕ} {c : Tot F n}, c ∈ BTot F n → pullTot m n c ∈ BTot F' n
  | 0, c, hc => by rw [show c = 0 from hc, map_zero]; exact zero_mem _
  | _ + 1, _, ⟨e, he⟩ => ⟨_, (dTot_pullTot m e).trans (congrArg _ he)⟩
theorem pullTot_mem_BF {p : ℕ} : ∀ {n : ℕ} {c : Tot F n}, c ∈ BF F p n → pullTot m n c ∈ BF F' p n
  | 0, c, hc => by rw [show c = 0 from hc, map_zero]; exact zero_mem _
  | _ + 1, _, ⟨e, h, he⟩ => ⟨_, pullTot_mem_TotF m h, (dTot_pullTot m e).trans (congrArg _ he)⟩
def pullZ (n : ℕ) : ZTot F n →ₛₗ[σ] ZTot F' n :=
  ((pullTot m n).domRestrict _).codRestrict _ fun c ↦ pullTot_mem_ZTot m c.2
def pullZF (p n : ℕ) : ZF F p n →ₛₗ[σ] ZF F' p n :=
  ((pullTot m n).domRestrict _).codRestrict _ fun c ↦
    ⟨pullTot_mem_TotF m c.2.1, pullTot_mem_ZTot m c.2.2⟩
def Hyp.pull (n : ℕ) : Hyp F n →ₛₗ[σ] Hyp F' n :=
  Submodule.mapQ _ _ (pullZ m n) fun _ hc ↦ pullTot_mem_BTot m hc
def HypF.pull (p n : ℕ) : HypF F p n →ₛₗ[σ] HypF F' p n :=
  Submodule.mapQ _ _ (pullZF m p n) fun _ hc ↦ pullTot_mem_BF m hc
end Pull
end GlobalTheory.HodgeCoh


