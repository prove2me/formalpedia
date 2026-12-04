-- Prove2me | Definitions.hex_ac.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GeomClausesIff
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_GeomClausesIff
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T03:46:54.927269+00:00
-- url     : https://prove2.me/theorems/ac56db8d-324d-504c-b6ec-821042a379e8
-- title:
--   Geom Clauses Iff
-- statement:
--   Definitions and structural lemmas for Geom Clauses Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GeomClausesIff.lean

import Mathlib
import Definitions.hex_56.hex_92.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CompPowTate
import Definitions.hex_47.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeOfIsPullback
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_3c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsIffOfIsGrpPullbackComm
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_42.hex_a6.Thm_GlobalTheory_IwLevel_htAct_act
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_47.hex_0c.Thm_GlobalTheory_SiegelPull_diag_iso
import Theorems.hex_26.hex_b2.Thm_GlobalTheory_SiegelPull_push_injective
import Theorems.hex_c2.hex_46.Thm_GlobalTheory_SiegelPull_push_surjective
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_4d.hex_6a.Thm_GlobalTheory_evalPair_C
import Theorems.hex_ac.hex_16.Thm_GlobalTheory_evalPair_X
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_eb.hex_de.Thm_GlobalTheory_weilIs_iff_of_isGrpPullback_comm
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.IwLevel.htAct_act
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.evalPair_C
attribute [local simp] GlobalTheory.evalPair_X
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply


set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Matrix
namespace GlobalTheory.Et.Rel
variable {X Y : Scheme.{0}} {E : Type} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
  {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Type} [Group Γ]
section
variable (f : X ⟶ Y)
abbrev liftOver {T : Over X} {T' : Over Y} (u : T' ⟶ (Over.map f).obj T) : Over X := Over.mk (u.left ≫ T.hom)
def liftOverHom {T : Over X} {T' : Over Y} (u : T' ⟶ (Over.map f).obj T) : liftOver f u ⟶ T :=
  Over.homMk u.left rfl
def mapLiftOverHom {T : Over X} {T' : Over Y} (u : T' ⟶ (Over.map f).obj T) : (Over.map f).obj (liftOver f u) ⟶ T' :=
  Over.homMk (𝟙 _) (by
    have h : u.left ≫ ((Over.map f).obj T).hom = T'.hom := Over.w u
    simp only [Over.map_obj_hom, Over.mk_hom] at h ⊢
    rw [Category.id_comp, ← h, Category.assoc])
end
variable (E) (f : X ⟶ Y) (Q' : RActPre X Γ) (Q : RActPre Y Γ) (ξ : Γ →* GL ι E)
  (e : ∀ T : Over X, Q'.P.obj (op T) ≃ Q.P.obj (op ((Over.map f).obj T)))
  (he : ∀ {T₁ T₂ : Over X} (v : T₁ ⟶ T₂) (η : Q'.P.obj (op T₂)),
    e T₁ (Q'.P.map v.op η) = Q.P.map ((Over.map f).map v).op (e T₂ η))
  (hq : ∀ (T : Over X) (γ : Γ) (η : Q'.P.obj (op T)), e T ((Q'.act γ).app (op T) η) = (Q.act γ).app _ (e T η))
def resAssocFwd (T : Over X) : assocSet E Q ξ ((Over.map f).obj T) →ₗ[E] assocSet E Q' ξ T where
  toFun F := ⟨fun T'' u η => F.1 ((Over.map f).obj T'') ((Over.map f).map u) (e T'' η),
    ⟨fun T₃ T₂ v u η t => by
      have h1 := F.2.1 ((Over.map f).map v) ((Over.map f).map u) (e T₂ η) t
      rw [← Functor.map_comp, ← he] at h1
      exact h1,
     fun T₂ u η γ t => by
      have h1 := F.2.2 ((Over.map f).map u) (e T₂ η) γ t
      rw [← hq] at h1
      exact h1⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end GlobalTheory.Et.Rel
namespace GlobalTheory.Et.Rel
variable {X Y : Scheme.{0}} {E : Type} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
  {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Type} [Group Γ]
variable (E) (f : X ⟶ Y) (Q' : RActPre X Γ) (Q : RActPre Y Γ) (ξ : Γ →* GL ι E)
  (e : ∀ T : Over X, Q'.P.obj (op T) ≃ Q.P.obj (op ((Over.map f).obj T)))
  (he : ∀ {T₁ T₂ : Over X} (v : T₁ ⟶ T₂) (η : Q'.P.obj (op T₂)),
    e T₁ (Q'.P.map v.op η) = Q.P.map ((Over.map f).map v).op (e T₂ η))
  (hq : ∀ (T : Over X) (γ : Γ) (η : Q'.P.obj (op T)), e T ((Q'.act γ).app (op T) η) = (Q.act γ).app _ (e T η))
def resAssocBwd (T : Over X) : assocSet E Q' ξ T →ₗ[E] assocSet E Q ξ ((Over.map f).obj T) where
  toFun G := ⟨fun T' u η => G.1 (liftOver f u) (liftOverHom f u) ((e _).symm (Q.P.map (mapLiftOverHom f u).op η)),
    ⟨fun T₂ T₁ v u η t => by
      let w : liftOver f (v ≫ u) ⟶ liftOver f u := Over.homMk v.left (by simp)
      have h1 : w ≫ liftOverHom f u = liftOverHom f (v ≫ u) := by
        ext; simp [w, liftOverHom]
      have h2 : Q'.P.map w.op ((e _).symm (Q.P.map (mapLiftOverHom f u).op η)) =
          (e _).symm (Q.P.map (mapLiftOverHom f (v ≫ u)).op (Q.P.map v.op η)) := by
        apply (e _).injective
        rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← FunctorToTypes.map_comp_apply,
          ← FunctorToTypes.map_comp_apply, ← op_comp, ← op_comp]
        congr 2
      have h3 := G.2.1 w (liftOverHom f u) ((e _).symm (Q.P.map (mapLiftOverHom f u).op η)) t
      rw [h1, h2] at h3
      exact h3,
     fun T₁ u η γ t => by
      have h2 : (e _).symm (Q.P.map (mapLiftOverHom f u).op ((Q.act γ).app (op T₁) η)) =
          (Q'.act γ).app _ ((e _).symm (Q.P.map (mapLiftOverHom f u).op η)) := by
        apply (e _).injective
        rw [hq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact (NatTrans.naturality_apply (Q.act γ) (mapLiftOverHom f u).op η).symm
      change G.1 (liftOver f u) (liftOverHom f u) ((e _).symm (Q.P.map (mapLiftOverHom f u).op ((Q.act γ).app (op T₁) η))) t = _
      rw [h2]
      exact G.2.2 (liftOverHom f u) ((e _).symm (Q.P.map (mapLiftOverHom f u).op η)) γ t⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def resAssocEquiv (T : Over X) : assocSet E Q ξ ((Over.map f).obj T) ≃ₗ[E] assocSet E Q' ξ T :=
  { resAssocFwd E f Q' Q ξ e he hq T with
    invFun := resAssocBwd E f Q' Q ξ e he hq T
    left_inv := fun F => by
      apply Subtype.ext
      funext T' u η
      ext t : 1
      change F.1 ((Over.map f).obj (liftOver f u)) ((Over.map f).map (liftOverHom f u))
        (e _ ((e _).symm (Q.P.map (mapLiftOverHom f u).op η))) t = F.1 T' u η t
      rw [Equiv.apply_symm_apply]
      have h1 : (Over.map f).map (liftOverHom f u) = mapLiftOverHom f u ≫ u := by
        ext; simp [mapLiftOverHom, liftOverHom]
      have h3 := F.2.1 (mapLiftOverHom f u) u η t
      rw [h1, h3]
      rfl
    right_inv := fun G => by
      apply Subtype.ext
      funext T'' u η
      ext t : 1
      let d : liftOver f ((Over.map f).map u) ⟶ T'' := Over.homMk (𝟙 _) (by
        have h : u.left ≫ _ = T''.hom := Over.w u
        simp only [Over.mk_hom, Over.map_map_left, Category.id_comp]
        exact h.symm)
      have h1 : liftOverHom f ((Over.map f).map u) = d ≫ u := by
        ext; simp [d, liftOverHom]
      have h2 : (e _).symm (Q.P.map (mapLiftOverHom f ((Over.map f).map u)).op (e T'' η)) = Q'.P.map d.op η := by
        apply (e _).injective
        rw [Equiv.apply_symm_apply, he]
        congr 2
      change G.1 _ (liftOverHom f ((Over.map f).map u))
        ((e _).symm (Q.P.map (mapLiftOverHom f ((Over.map f).map u)).op (e T'' η))) t = G.1 T'' u η t
      rw [h1, h2, G.2.1 d u η t]
      rfl }
end GlobalTheory.Et.Rel
namespace GlobalTheory.Et.Rel
variable {X Y : Scheme.{0}} {E : Type} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
  {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Type} [Group Γ]
variable (E) (f : X ⟶ Y) (Q' : RActPre X Γ) (Q : RActPre Y Γ) (ξ : Γ →* GL ι E)
  (e : ∀ T : Over X, Q'.P.obj (op T) ≃ Q.P.obj (op ((Over.map f).obj T)))
  (he : ∀ {T₁ T₂ : Over X} (v : T₁ ⟶ T₂) (η : Q'.P.obj (op T₂)),
    e T₁ (Q'.P.map v.op η) = Q.P.map ((Over.map f).map v).op (e T₂ η))
  (hq : ∀ (T : Over X) (γ : Γ) (η : Q'.P.obj (op T)), e T ((Q'.act γ).app (op T) η) = (Q.act γ).app _ (e T η))
def resAssocPreIso : (Over.map f).op ⋙ assocPre E Q ξ ≅ assocPre E Q' ξ :=
  NatIso.ofComponents
    (fun T => LinearEquiv.toModuleIso
      { resAssocEquiv E f Q' Q ξ e he hq T.unop with
        map_smul' := fun r x => (resAssocEquiv E f Q' Q ξ e he hq T.unop).map_smul r.down x })
    (fun {T₁ T₂} w => by
      ext F : 2
      apply Subtype.ext
      funext T'' u η
      change F.1 ((Over.map f).obj T'') ((Over.map f).map u ≫ (Over.map f).map w.unop) (e T'' η) =
        F.1 ((Over.map f).obj T'') ((Over.map f).map (u ≫ w.unop)) (e T'' η)
      rw [Functor.map_comp])
def resAssocIso : (res E f).obj (assoc E Q ξ) ≅ assoc E Q' ξ :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (resAssocPreIso E f Q' Q ξ e he hq)
end GlobalTheory.Et.Rel
namespace GlobalTheory.UPel.HT
open CategoryTheory Limits AlgebraicGeometry Opposite Matrix MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ}
  {S S' : Scheme.{0}} {s : S ⟶ Sp R} {s' : S' ⟶ Sp R} {o' : Obj b N s'} {o : Obj b N s} {f : S' ⟶ S}
def ObjMap.ptEquiv (m : ObjMap o' o f) (T : Over S') : (T ⟶ o'.A) ≃* ((Over.map f).obj T ⟶ o.A) :=
  MulEquiv.ofBijective (pushHom m.cart T) ⟨GlobalTheory.SiegelPull.push_injective m.cart T, GlobalTheory.SiegelPull.push_surjective m.cart T⟩
theorem ObjMap.ptEquiv_left (m : ObjMap o' o f) (T : Over S') (x : T ⟶ o'.A) :
    (m.ptEquiv T x).left = x.left ≫ m.φ := rfl
theorem ObjMap.ptEquiv_act (m : ObjMap o' o f) (T : Over S') (x : T ⟶ o'.A) (c : D.O) :
    m.ptEquiv T (x ≫ o'.act.act c) = m.ptEquiv T x ≫ o.act.act c :=
  Over.OverMorphism.ext (by
    rw [ObjMap.ptEquiv_left, Over.comp_left, Over.comp_left, ObjMap.ptEquiv_left, Category.assoc, m.act,
      Category.assoc])
theorem ObjMap.exists_ptEquiv (m : ObjMap o' o f) (Z : Over S) (g : Z.left ⟶ S') (hg : g ≫ f = Z.hom) :
    ∃ σ : (Over.mk g ⟶ o'.A) ≃* (Z ⟶ o.A), (∀ x, (σ x).left = x.left ≫ m.φ) ∧
      ∀ (n : ℤ) (a c : Over.mk g ⟶ o'.A) (z : Γ(Z.left, ⊤)ˣ),
        (Out.WeilIs o'.A (o'.P.pull (lift (𝟙 o'.A) (𝟙 o'.A)).left) n a c z ↔
          Out.WeilIs o.A (o.P.pull (lift (𝟙 o.A) (𝟙 o.A)).left) n (σ a) (σ c) z) := by
  obtain ⟨Zl, Zr, Zh⟩ := Z
  change Zl ⟶ S' at g
  change g ≫ f = Zh at hg
  subst hg
  refine ⟨m.ptEquiv (Over.mk g), fun x => rfl, fun n a c z => ?_⟩
  exact GlobalTheory.weilIs_iff_of_isGrpPullback_comm _ _ o.A o'.A f m.φ _ _ (pull_isLB o.isLB _) (pull_isLB o'.isLB _)
    m.cart (GlobalTheory.SiegelPull.diag_iso m.sq m.pol) (Over.mk g) n a c _ _ z rfl rfl
end GlobalTheory.UPel.HT
namespace GlobalTheory.UPel.HT
open CategoryTheory Limits AlgebraicGeometry Opposite Matrix MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ}
  {S S' : Scheme.{0}} {s : S ⟶ Sp R} {s' : S' ⟶ Sp R} {o' : Obj b N s'} {o : Obj b N s} {f : S' ⟶ S}
theorem ObjMap.geom_clauses_iff (m : ObjMap o' o f) (ℓ : ℕ) [Fact ℓ.Prime] {T : Over S'}
    (ev : ℕ → (D.Ix → ℤ_[ℓ]) → (T ⟶ o'.A)) (k : Type) [Field k] (x : Sp k ⟶ S') (x₀ : Sp k ⟶ S)
    (j : Over.mk x ⟶ T) (j₀ : Over.mk x₀ ⟶ (Over.map f).obj T) (hj : j₀.left = j.left)
    (σ : (Over.mk x ⟶ o'.A) ≃* (Over.mk x₀ ⟶ o.A)) (hσ : ∀ y, (σ y).left = y.left ≫ m.φ)
    (hW : ∀ (n : ℤ) (a c : Over.mk x ⟶ o'.A) (z : Γ(Sp k, ⊤)ˣ),
        (Out.WeilIs o'.A (o'.P.pull (lift (𝟙 o'.A) (𝟙 o'.A)).left) n a c z ↔
          Out.WeilIs o.A (o.P.pull (lift (𝟙 o.A) (𝟙 o.A)).left) n (σ a) (σ c) z))
    (χ : ℕ → AddChar ℤ_[ℓ] kˣ) :
    ((∀ m v, j ≫ ev m v = 1 ↔ ∃ w, v = (ℓ : ℤ_[ℓ]) ^ m • w) ∧
      (∀ m (q : Over.mk x ⟶ o'.A), q ^ (ℓ ^ m) = 1 ↔ ∃ v, j ≫ ev m v = q) ∧
      ∀ m v w, Out.WeilIs o'.A (o'.P.pull (lift (𝟙 o'.A) (𝟙 o'.A)).left) ((ℓ ^ m : ℕ) : ℤ) (j ≫ ev m v) (j ≫ ev m w)
        (unitOn (χ m (2 * (v ⬝ᵥ (D.gramEF.map (Int.castRingHom ℤ_[ℓ]) *ᵥ w)))))) ↔
    ((∀ mm v, j₀ ≫ m.ptEquiv T (ev mm v) = 1 ↔ ∃ w, v = (ℓ : ℤ_[ℓ]) ^ mm • w) ∧
      (∀ mm (q : Over.mk x₀ ⟶ o.A), q ^ (ℓ ^ mm) = 1 ↔ ∃ v, j₀ ≫ m.ptEquiv T (ev mm v) = q) ∧
      ∀ mm v w, Out.WeilIs o.A (o.P.pull (lift (𝟙 o.A) (𝟙 o.A)).left) ((ℓ ^ mm : ℕ) : ℤ)
        (j₀ ≫ m.ptEquiv T (ev mm v)) (j₀ ≫ m.ptEquiv T (ev mm w))
        (unitOn (χ mm (2 * (v ⬝ᵥ (D.gramEF.map (Int.castRingHom ℤ_[ℓ]) *ᵥ w)))))) := by
  have key : ∀ y : T ⟶ o'.A, σ (j ≫ y) = j₀ ≫ m.ptEquiv T y := fun y => Over.OverMorphism.ext (by
    rw [hσ, Over.comp_left, Over.comp_left, ObjMap.ptEquiv_left, hj, Category.assoc])
  refine and_congr (forall₂_congr fun mm v => ?_) (and_congr (forall_congr' fun mm => ?_) (forall₃_congr fun mm v w => ?_))
  · rw [← key, map_eq_one_iff _ σ.injective]
  · rw [σ.surjective.forall]
    refine forall_congr' fun q => ?_
    rw [← map_pow, map_eq_one_iff _ σ.injective]
    exact iff_congr Iff.rfl (exists_congr fun v => by rw [← key, σ.injective.eq_iff])
  · rw [← key, ← key]
    exact hW _ _ _ _
end GlobalTheory.UPel.HT
namespace GlobalTheory.UPel.HT
open CategoryTheory Limits AlgebraicGeometry Opposite Matrix MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ}
  {S S' : Scheme.{0}} {s : S ⟶ Sp R} {s' : S' ⟶ Sp R} {o' : Obj b N s'} {o : Obj b N s} {f : S' ⟶ S}
theorem ObjMap.isTateL_iff (m : ObjMap o' o f) (ℓ : ℕ) [Fact ℓ.Prime] (T : Over S')
    (ev : ℕ → (D.Ix → ℤ_[ℓ]) → (T ⟶ o'.A)) :
    o'.IsTateL ℓ T ev ↔ o.IsTateL ℓ ((Over.map f).obj T) (fun mm v => m.ptEquiv T (ev mm v)) := by
  unfold Obj.IsTateL
  refine and_congr (forall₃_congr fun mm v w => ?_) (and_congr (forall₃_congr fun mm c v => ?_)
    (and_congr (forall₂_congr fun mm v => ?_) (and_congr (forall₂_congr fun mm v => ?_) ?_)))
  · rw [← map_mul, (m.ptEquiv T).injective.eq_iff]
  · rw [← ObjMap.ptEquiv_act, (m.ptEquiv T).injective.eq_iff]
  · exact (map_eq_one_iff _ (m.ptEquiv T).injective).symm
  · rw [← map_pow, (m.ptEquiv T).injective.eq_iff]
  constructor
  · intro h k _ _ x₀ j₀
    have hx : (j₀.left ≫ T.hom) ≫ f = x₀ := by
      have h0 : j₀.left ≫ ((Over.map f).obj T).hom = x₀ := Over.w j₀
      simpa only [Over.map_obj_hom, Category.assoc] using h0
    obtain ⟨σ, hσ, hW⟩ := m.exists_ptEquiv (Over.mk x₀) (j₀.left ≫ T.hom) hx
    obtain ⟨χ, h1, h2, hc⟩ := h k (j₀.left ≫ T.hom) (Over.homMk j₀.left rfl)
    exact ⟨χ, h1, h2, (m.geom_clauses_iff ℓ ev k _ x₀ (Over.homMk j₀.left rfl) j₀ rfl σ hσ hW χ).1 hc⟩
  · intro h k _ _ x j
    have hw : j.left ≫ T.hom = x := Over.w j
    let j₀ : Over.mk (x ≫ f) ⟶ (Over.map f).obj T := Over.homMk j.left (by
      rw [Over.map_obj_hom, ← Category.assoc, hw]; rfl)
    obtain ⟨σ, hσ, hW⟩ := m.exists_ptEquiv (Over.mk (x ≫ f)) x rfl
    obtain ⟨χ, h1, h2, hc⟩ := h k (x ≫ f) j₀
    exact ⟨χ, h1, h2, (m.geom_clauses_iff ℓ ev k x (x ≫ f) j j₀ rfl σ hσ hW χ).2 hc⟩
def ObjMap.tateLEquiv (m : ObjMap o' o f) (ℓ : ℕ) [Fact ℓ.Prime] (T : Over S') :
    (o'.tateL ℓ).P.obj (op T) ≃ (o.tateL ℓ).P.obj (op ((Over.map f).obj T)) :=
  Equiv.subtypeEquiv (Equiv.piCongrRight fun _ => Equiv.piCongrRight fun _ => (m.ptEquiv T).toEquiv)
    (fun ev => m.isTateL_iff ℓ T ev)
end GlobalTheory.UPel.HT


