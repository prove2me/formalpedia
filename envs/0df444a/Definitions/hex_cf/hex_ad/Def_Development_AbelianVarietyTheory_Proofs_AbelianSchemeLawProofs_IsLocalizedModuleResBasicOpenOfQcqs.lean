-- Prove2me | Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
-- name    : Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T05:34:02.603247+00:00
-- url     : https://prove2.me/theorems/cfadc0fc-38f2-5355-a863-dd360149560c
-- title:
--   Is Localized Module Res Basic Open Of Qcqs
-- statement:
--   Definitions and structural lemmas for Is Localized Module Res Basic Open Of Qcqs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/IsLocalizedModuleResBasicOpenOfQcqs.lean

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijectiveToPushforwardComp
import Theorems.hex_1c.hex_b6.Thm_GlobalTheory_AbLaw_SecOnR_pull_restrict
import Theorems.hex_03.hex_4d.Thm_GlobalTheory_AbLaw_SecOn_pull_restrict
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_8a.hex_18.Thm_GlobalTheory_LB_unit_comp_pullbackHom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_98.hex_95.Thm_GlobalTheory_QCoh_isBaseChange_of_eq_pullbackSections
import Theorems.hex_7e.hex_c0.Thm_GlobalTheory_QCoh_pullbackSections_smul
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_22.hex_78.Thm_GlobalTheory_isIso_cechComplexMap
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
namespace GlobalTheory.AbLaw
variable {X X' : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
namespace SecOn
open GlobalTheory.LB
variable {M : LB X} {V W : X.Opens}
variable (M) in

def resBasicOpen (a : Γ(X, V)) : SecOn M V →ₗ[Γ(X, V)] SecOn M (X.basicOpen a) :=
  QCoh.resBasicOpen (toMod M) a
@[simp] theorem resBasicOpen_apply (a : Γ(X, V)) (s : SecOn M V) :
    resBasicOpen M a s = restrict M (X.basicOpen_le a) s := rfl
theorem isBaseChange_pullLE (hM : M.IsLB) (π : X' ⟶ X) {V' : X'.Opens} (hV : IsAffineOpen V)
    (hV' : IsAffineOpen V') (e : V' ≤ π ⁻¹ᵁ V) [Algebra Γ(X, V) Γ(X', V')]
    [Module Γ(X, V) (SecOn (M.pull π) V')]
    [IsScalarTower Γ(X, V) Γ(X', V') (SecOn (M.pull π) V')]
    (halg : ∀ r, algebraMap Γ(X, V) Γ(X', V') r = (π.appLE V V' e).hom r)
    (l : SecOn M V →ₗ[Γ(X, V)] SecOn (M.pull π) V') (hl : ∀ s, l s = pullLE M π V V' e s) :
    IsBaseChange Γ(X', V') l := by
  haveI := isQuasicoherent_toMod hM
  letI : Module Γ(X, V) Γ((Scheme.Modules.pullback π).obj (toMod M), V') :=
    Module.compHom _ (algebraMap Γ(X, V) Γ(X', V'))
  haveI : IsScalarTower Γ(X, V) Γ(X', V') Γ((Scheme.Modules.pullback π).obj (toMod M), V') :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have h := QCoh.isBaseChange_of_eq_pullbackSections π (toMod M) hV' hV e halg
    { toFun := QCoh.pullbackSections π (toMod M) e
      map_add' s t := by
        letI := QCoh.appLEModule π ((Scheme.Modules.pullback π).obj (toMod M)) e
        exact (QCoh.pullbackSections π (toMod M) e).map_add s t
      map_smul' r s := by
        rw [QCoh.pullbackSections_smul]
        exact congrArg (· • QCoh.pullbackSections π (toMod M) e s) (halg r).symm } fun _ ↦ rfl
  refine IsBaseChange.of_equiv (h.equiv ≪≫ₗ appLinearEquiv (pullbackIso hM π) V') fun s => ?_
  rw [LinearEquiv.trans_apply, IsBaseChange.equiv_tmul, one_smul, appLinearEquiv_apply, hl]
  refine (app_map (pullbackHom M π) e _).trans ?_
  exact congrArg (restrict (M.pull π) e) congr(($(unit_comp_pullbackHom M π)).app V s)
end SecOn
theorem cst_eq_appLE (f : X ⟶ Spec (CommRingCat.of R)) (V : X.Opens) :
    CommRingCat.ofHom (cst f V) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ V le_top := rfl
section Pullback
variable {f : X ⟶ Spec (CommRingCat.of R)} {f' : X' ⟶ Spec (CommRingCat.of R')} {π : X' ⟶ X}
  {g : R →+* R'}
theorem isAffineOpen_preimage_of_isPullback
    (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom g))) {V : X.Opens} (hV : IsAffineOpen V) :
    IsAffineOpen (π ⁻¹ᵁ V) :=
  haveI : IsAffineHom π := MorphismProperty.of_isPullback (P := @IsAffineHom) H.flip inferInstance
  hV.preimage π
theorem isPushout_cst (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom g))) {V : X.Opens}
    (hV : IsAffineOpen V) {V' : X'.Opens} (e : V' = π ⁻¹ᵁ V) :
    IsPushout (CommRingCat.ofHom g) (CommRingCat.ofHom (cst f V))
      (CommRingCat.ofHom (cst f' V')) (π.appLE V V' e.le) := by
  have po := (isIso_pushoutSection_iff H (US := ⊤) (UT := ⊤) (UX := V) (UY := V') le_top
    le_top (by simp [e])).mp (isIso_pushoutSection_of_isAffineOpen H _ _ _ (isAffineOpen_top _)
      (isAffineOpen_top _) hV)
  refine po.flip.of_iso (Scheme.ΓSpecIso _) (Scheme.ΓSpecIso _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_ ?_
  · rw [← Scheme.ΓSpecIso_naturality, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  · simp [cst_eq_appLE]
  · simp [cst_eq_appLE]
  · simp
end Pullback
namespace SecOnR
variable (f : X ⟶ Spec (CommRingCat.of R)) {M : LB X} {V W : X.Opens}
section BaseChange
variable {f} [Algebra R R'] {f' : X' ⟶ Spec (CommRingCat.of R')} {π : X' ⟶ X}
theorem isBaseChange_pull (hM : M.IsLB)
    (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (hV : IsAffineOpen V)
    {V' : X'.Opens} (e : V' = π ⁻¹ᵁ V) [Module R (SecOnR f' (M.pull π) V')]
    [IsScalarTower R R' (SecOnR f' (M.pull π) V')]
    (l : SecOnR f M V →ₗ[R] SecOnR f' (M.pull π) V') (hl : ∀ s, l s = pull M H.w V V' e.le s) :
    IsBaseChange R' l := by
  letI := cstAlgebra f V
  letI := cstAlgebra f' V'
  letI : Algebra Γ(X, V) Γ(X', V') := (π.appLE V V' e.le).hom.toAlgebra
  letI : Algebra R Γ(X', V') := ((cst f' V').comp (algebraMap R R')).toAlgebra
  haveI : IsScalarTower R R' Γ(X', V') := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R Γ(X, V) Γ(X', V') :=
    .of_algebraMap_eq fun r => (appLE_cst H.w e.le r).symm
  haveI : Algebra.IsPushout R R' Γ(X, V) Γ(X', V') :=
    CommRingCat.isPushout_iff_isPushout.mp (isPushout_cst H hV e)
  letI : Module Γ(X, V) (SecOn (M.pull π) V') := Module.compHom _ (π.appLE V V' e.le).hom
  haveI : IsScalarTower Γ(X, V) Γ(X', V') (SecOn (M.pull π) V') :=
    .of_algebraMap_smul fun _ _ => rfl
  have h := SecOn.isBaseChange_pullLE hM π hV (e ▸ isAffineOpen_preimage_of_isPullback H hV) e.le
    (fun _ => rfl)
    { toFun := SecOn.pullLE M π V V' e.le
      map_add' := map_add _
      map_smul' := (SecOn.pullLE M π V V' e.le).map_smulₛₗ } fun _ => rfl
  let E : Γ(X', V') ⊗[Γ(X, V)] SecOnR f M V ≃ₗ[Γ(X', V')] SecOnR f' (M.pull π) V' := h.equiv
  have hE (s : SecOnR f M V) : E (1 ⊗ₜ s) = pull M H.w V V' e.le s :=
    (h.equiv_tmul 1 s).trans (one_smul _ _)
  refine IsBaseChange.of_equiv
    ((Algebra.IsPushout.cancelBaseChange R R' Γ(X, V) Γ(X', V') (SecOnR f M V)).symm ≪≫ₗ
      E.restrictScalars R') fun s => ?_
  simp [hl, hE]
variable (M) in

def baseChangeHom (w : π ≫ f = f' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
    (V : X.Opens) (V' : X'.Opens) (e : V' ≤ π ⁻¹ᵁ V) :
    R' ⊗[R] SecOnR f M V →ₗ[R'] SecOnR f' (M.pull π) V' :=
  letI : Module R (SecOnR f' (M.pull π) V') := Module.compHom _ (algebraMap R R')
  haveI : IsScalarTower R R' (SecOnR f' (M.pull π) V') := .of_algebraMap_smul fun _ _ => rfl
  LinearMap.liftBaseChange R'
    { toFun := pull M w V V' e
      map_add' := map_add _
      map_smul' := (pull M w V V' e).map_smulₛₗ }
@[simp] theorem baseChangeHom_tmul
    (w : π ≫ f = f' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) {V' : X'.Opens}
    (e : V' ≤ π ⁻¹ᵁ V) (c : R') (s : SecOnR f M V) :
    baseChangeHom M w V V' e (c ⊗ₜ s) = c • pull M w V V' e s := rfl
theorem baseChangeHom_restrict
    (w : π ≫ f = f' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) {V' W' : X'.Opens}
    (h : W ≤ V) (h' : W' ≤ V') (e : V' ≤ π ⁻¹ᵁ V) (e' : W' ≤ π ⁻¹ᵁ W)
    (x : R' ⊗[R] SecOnR f M V) :
    baseChangeHom M w W W' e' ((restrict f M h).baseChange R' x) =
      restrict f' _ h' (baseChangeHom M w V V' e x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c s =>
    rw [LinearMap.baseChange_tmul, baseChangeHom_tmul, baseChangeHom_tmul, map_smul,
      pull_restrict w h h' e e']
theorem baseChangeHom_bijective (hM : M.IsLB)
    (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (hV : IsAffineOpen V)
    {V' : X'.Opens} (e : V' = π ⁻¹ᵁ V) :
    Function.Bijective (baseChangeHom M H.w V V' e.le) := by
  letI : Module R (SecOnR f' (M.pull π) V') := Module.compHom _ (algebraMap R R')
  haveI : IsScalarTower R R' (SecOnR f' (M.pull π) V') := .of_algebraMap_smul fun _ _ => rfl
  have h := isBaseChange_pull hM H hV e
    { toFun := pull M H.w V V' e.le
      map_add' := map_add _
      map_smul' := (pull M H.w V V' e.le).map_smulₛₗ } fun _ => rfl
  have E : h.equiv.toLinearMap = baseChangeHom M H.w V V' e.le :=
    TensorProduct.AlgebraTensorModule.ext fun c s => h.equiv_tmul c s
  exact E ▸ h.equiv.bijective
def baseChangeEquiv (hM : M.IsLB)
    (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (hV : IsAffineOpen V)
    {V' : X'.Opens} (e : V' = π ⁻¹ᵁ V) :
    R' ⊗[R] SecOnR f M V ≃ₗ[R'] SecOnR f' (M.pull π) V' :=
  LinearEquiv.ofBijective _ (baseChangeHom_bijective hM H hV e)
end BaseChange
end SecOnR
section Cech
variable {κ : Type} {f : X ⟶ Spec (CommRingCat.of R)} {f' : X' ⟶ Spec (CommRingCat.of R')}
  {π : X' ⟶ X} (M : LB X) (D : κ → X.Opens)
section Alg
variable [Algebra R R']
def secCubeBaseChange (w : π ≫ f = f' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) :
    GlobalTheory.Cube.baseChange R' (secCube f M D) ⟶ secCube f' (M.pull π) fun i => π ⁻¹ᵁ D i :=
  GlobalTheory.Cube.homMk (fun s => SecOnR.baseChangeHom M w _ _ (preimage_biInf D π s).ge)
    fun {s t} h x => SecOnR.baseChangeHom_restrict w (iInf_le_iInf_of_subset D h)
      (iInf_le_iInf_of_subset (fun i => π ⁻¹ᵁ D i) h) (preimage_biInf D π s).ge
      (preimage_biInf D π t).ge x
variable {M} in

theorem secCubeBaseChange_app_bijective (hM : M.IsLB)
    (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom (algebraMap R R')))) {s : Finset κ}
    (hs : IsAffineOpen (⨅ i ∈ s, D i)) :
    Function.Bijective ((secCubeBaseChange M D H.w).app s).hom :=
  SecOnR.baseChangeHom_bijective hM H hs (preimage_biInf D π s).symm
def secTermBaseChange (w : π ≫ f = f' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) (p : ℕ) :
    R' ⊗[R] GlobalTheory.Cube.Term (secCube f M D) p →ₗ[R']
      GlobalTheory.Cube.Term (secCube f' (M.pull π) fun i => π ⁻¹ᵁ D i) p :=
  GlobalTheory.Cube.termMap (secCubeBaseChange M D w) p ∘ₗ GlobalTheory.Cube.termBaseChange R' (secCube f M D) p
end Alg
variable {g : R →+* R'}
def secCubeExtendScalars (w : π ≫ f = f' ≫ Spec.map (CommRingCat.ofHom g)) :
    secCube f M D ⋙ ModuleCat.extendScalars g ⟶ secCube f' (M.pull π) fun i => π ⁻¹ᵁ D i :=
  letI := g.toAlgebra
  secCubeBaseChange M D w
def cechLBBaseChange [LinearOrder κ] (w : π ≫ f = f' ≫ Spec.map (CommRingCat.ofHom g)) :
    ((ModuleCat.extendScalars g).mapHomologicalComplex _).obj (cechLB f M D) ⟶
      cechLB f' (M.pull π) fun i => π ⁻¹ᵁ D i :=
  cechComparison (ModuleCat.extendScalars g) (secCube f M D) ≫
    cechComplexMap (secCubeExtendScalars M D w)
variable {M D}
theorem isIso_cechLBBaseChange [LinearOrder κ] [Finite κ] (hM : M.IsLB)
    (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom g)))
    (hD : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (⨅ i ∈ s, D i)) :
    IsIso (cechLBBaseChange M D H.w) :=
  letI := g.toAlgebra
  haveI : IsIso (cechComplexMap (secCubeExtendScalars M D H.w)) :=
    isIso_cechComplexMap _ fun s hs => secCubeBaseChange_app_bijective D hM H (hD s hs)
  inferInstanceAs (IsIso (cechComparison (ModuleCat.extendScalars g) (secCube f M D) ≫
    cechComplexMap (secCubeExtendScalars M D H.w)))
def cechLBBaseChangeIso [LinearOrder κ] [Finite κ] (hM : M.IsLB)
    (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom g)))
    (hD : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (⨅ i ∈ s, D i)) :
    ((ModuleCat.extendScalars g).mapHomologicalComplex _).obj (cechLB f M D) ≅
      cechLB f' (M.pull π) fun i => π ⁻¹ᵁ D i :=
  haveI := isIso_cechLBBaseChange hM H hD
  asIso (cechLBBaseChange M D H.w)
end Cech
end GlobalTheory.AbLaw


