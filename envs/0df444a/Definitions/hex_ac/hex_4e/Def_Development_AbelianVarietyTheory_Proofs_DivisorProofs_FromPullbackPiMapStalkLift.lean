-- Prove2me | Definitions.hex_ac.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromPullbackPiMapStalkLift
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromPullbackPiMapStalkLift
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:16:06.614021+00:00
-- url     : https://prove2.me/theorems/ac4e4182-f0e6-50a2-ba27-ef757760119c
-- title:
--   From Pullback Pi Map Stalk Lift
-- statement:
--   Definitions and structural lemmas for From Pullback Pi Map Stalk Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FromPullbackPiMapStalkLift.lean

import Mathlib
import Definitions.hex_06.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoFromNormalization
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits Opposite TensorProduct
universe u
noncomputable section
namespace GlobalTheory.StalkProd
variable {X : Scheme.{u}}
def homMk {F G : X.Modules} (φ : ∀ U : X.Opens, Γ(F, U) →ₗ[Γ(X, U)] Γ(G, U))
    (hφ : ∀ {U V : X.Opens} (i : V ⟶ U) (s : Γ(F, U)),
      φ V (F.presheaf.map i.op s) = G.presheaf.map i.op (φ U s)) : F ⟶ G :=
  SheafOfModules.Hom.mk <| PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (φ U.unop).toAddMonoidHom
      naturality := fun _ _ i => by
        ext s
        exact hφ i.unop s }
    (fun U r m => (φ U.unop).map_smul r m)
section Pi
variable (E : X → Type u) [∀ x, AddCommGroup (E x)] [∀ x, Module (X.presheaf.stalk x) (E x)]
def presheafAb : TopCat.Presheaf Ab.{u} X where
  obj U := AddCommGrpCat.of (∀ x : U.unop, E x)
  map i := AddCommGrpCat.ofHom
    { toFun := fun s x => s ⟨x.1, i.unop.le x.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
theorem isSheaf_presheafAb : (presheafAb E).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget Ab.{u})]
  exact TopCat.Presheaf.toTypes_isSheaf X E
abbrev secModule (U : X.Opens) : Module Γ(X, U) (∀ x : U, E x) :=
  @Pi.module U (fun x : U => E x.1) Γ(X, U) _ _ fun x => Module.compHom (E x.1) (X.presheaf.germ U x.1 x.2).hom
def pi : X.Modules :=
  letI : ∀ U, Module (X.ringCatSheaf.obj.obj U) ((presheafAb E).obj U) :=
    fun U => secModule E U.unop
  { val := PresheafOfModules.ofPresheaf (presheafAb E) fun U V i r s => by
      funext x
      show X.presheaf.germ U.unop x.1 _ r • s ⟨x.1, i.unop.le x.2⟩ =
        X.presheaf.germ V.unop x.1 x.2 (X.presheaf.map i r) • s ⟨x.1, i.unop.le x.2⟩
      rw [← Quiver.Hom.op_unop i, X.presheaf.germ_res_apply i.unop x.1 x.2 r]
    isSheaf := isSheaf_presheafAb E }
variable {E}
def fam {U : X.Opens} (s : Γ(pi E, U)) : ∀ x : U, E x := s
def mk {U : X.Opens} (s : ∀ x : U, E x) : Γ(pi E, U) := s
variable {E' : X → Type u} [∀ x, AddCommGroup (E' x)] [∀ x, Module (X.presheaf.stalk x) (E' x)]
def piMap (L : ∀ x, E x →ₗ[X.presheaf.stalk x] E' x) : pi E ⟶ pi E' :=
  homMk (fun U =>
    { toFun := fun s => mk fun x => L x.1 (fam s x)
      map_add' := fun s t => funext fun x => map_add (L x.1) _ _
      map_smul' := fun r s => funext fun x => (L x.1).map_smul _ _ })
    fun _ _ => rfl
end Pi
def germs (F : X.Modules) : F ⟶ pi (fun x => (F.presheaf.stalk x : Type u)) :=
  homMk (fun U =>
    { toFun := fun s => mk fun x => F.presheaf.germ U x.1 x.2 s
      map_add' := fun s t => funext fun x => map_add _ _ _
      map_smul' := fun r s => funext fun x => QCoh.germ_smul F x.1 x.2 r s })
    fun i s => funext fun x => F.presheaf.germ_res_apply i x.1 x.2 s
section Tensor
variable {Y : Scheme.{u}} (f : X ⟶ Y)
abbrev stalkAlgebra (x : X) : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
  (f.stalkMap x).hom.toAlgebra
attribute [local instance] stalkAlgebra
variable (M : Y.Modules)
def tensorStalk (x : X) : Type u :=
  X.presheaf.stalk x ⊗[Y.presheaf.stalk (f x)] (M.presheaf.stalk (f x) : Type u)
instance (x : X) : AddCommGroup (tensorStalk f M x) :=
  inferInstanceAs (AddCommGroup (X.presheaf.stalk x ⊗[Y.presheaf.stalk (f x)]
    (M.presheaf.stalk (f x) : Type u)))
instance (x : X) : Module (X.presheaf.stalk x) (tensorStalk f M x) :=
  inferInstanceAs (Module (X.presheaf.stalk x) (X.presheaf.stalk x ⊗[Y.presheaf.stalk (f x)]
    (M.presheaf.stalk (f x) : Type u)))
def oneTmul (x : X) (m : (M.presheaf.stalk (f x) : Type u)) : tensorStalk f M x :=
  (1 : X.presheaf.stalk x) ⊗ₜ[Y.presheaf.stalk (f x)] m
theorem oneTmul_add (x : X) (m n : (M.presheaf.stalk (f x) : Type u)) :
    oneTmul f M x (m + n) = oneTmul f M x m + oneTmul f M x n :=
  TensorProduct.tmul_add _ _ _
theorem oneTmul_smul (x : X) (a : Y.presheaf.stalk (f x)) (m : (M.presheaf.stalk (f x) : Type u)) :
    oneTmul f M x (a • m) = f.stalkMap x a • oneTmul f M x m := by
  change (1 : X.presheaf.stalk x) ⊗ₜ[Y.presheaf.stalk (f x)] (a • m) =
    (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) a) •
      ((1 : X.presheaf.stalk x) ⊗ₜ[Y.presheaf.stalk (f x)] m)
  rw [algebraMap_smul, TensorProduct.tmul_smul]
theorem oneTmul_germ_smul {V : Y.Opens} (r : Γ(Y, V)) (s : Γ(M, V)) (x : X) (hx : f x ∈ V) :
    oneTmul f M x (M.presheaf.germ V (f x) hx (r • s)) =
      X.presheaf.germ (f ⁻¹ᵁ V) x hx (f.app V r) • oneTmul f M x (M.presheaf.germ V (f x) hx s) := by
  rw [QCoh.germ_smul, oneTmul_smul, Scheme.Hom.germ_stalkMap_apply]
theorem oneTmul_germ_res {U V : Y.Opens} (i : V ⟶ U) (s : Γ(M, U)) (x : X) (hx : f x ∈ V) :
    oneTmul f M x (M.presheaf.germ V (f x) hx (M.presheaf.map i.op s)) =
      oneTmul f M x (M.presheaf.germ U (f x) (i.le hx) s) := by
  rw [M.presheaf.germ_res_apply]
def toPi : M ⟶ (Scheme.Modules.pushforward f).obj (pi (tensorStalk f M)) :=
  homMk (fun V =>
    { toFun := fun s => (mk fun x => oneTmul f M x.1 (M.presheaf.germ V (f x.1) x.2 s) :
        Γ(pi (tensorStalk f M), f ⁻¹ᵁ V))
      map_add' := fun s t => funext fun x => by
        show oneTmul f M x.1 (M.presheaf.germ V (f x.1) x.2 (s + t)) = _
        rw [map_add, oneTmul_add]; rfl
      map_smul' := fun r s => funext fun x => by
        exact oneTmul_germ_smul f M r s x.1 x.2 })
    fun i s => funext fun x => oneTmul_germ_res f M i s x.1 x.2
def fromPullback : (Scheme.Modules.pullback f).obj M ⟶ pi (tensorStalk f M) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm (toPi f M)
def stalkUnit (x : X) : (M.presheaf.stalk (f x) : Type u) →+
    (((Scheme.Modules.pullback f).obj M).presheaf.stalk x : Type u) :=
  ((TopCat.Presheaf.stalkFunctor Ab.{u} (f x)).map
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).mapPresheaf ≫
    TopCat.Presheaf.stalkPushforward Ab.{u} f.base ((Scheme.Modules.pullback f).obj M).presheaf x).hom
theorem stalkUnit_germ (x : X) {V : Y.Opens} (hx : f x ∈ V) (s : Γ(M, V)) :
    stalkUnit f M x (M.presheaf.germ V (f x) hx s) =
      ((Scheme.Modules.pullback f).obj M).presheaf.germ (f ⁻¹ᵁ V) x hx
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app V s) := by
  have e1 := QCoh.stalkFunctor_map_germ ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M) (f x) hx s
  have h' := congr(ConcreteCategory.hom $(TopCat.Presheaf.stalkPushforward_germ Ab.{u} f.base
    ((Scheme.Modules.pullback f).obj M).presheaf V x hx)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app V s))
  refine Eq.trans ?_ h'
  exact congrArg (TopCat.Presheaf.stalkPushforward Ab.{u} f.base _ x).hom e1
theorem stalkUnit_smul (x : X) (a : Y.presheaf.stalk (f x)) (m : (M.presheaf.stalk (f x) : Type u)) :
    stalkUnit f M x (a • m) = f.stalkMap x a • stalkUnit f M x m := by
  obtain ⟨U, hU, r, rfl⟩ := Y.presheaf.exists_germ_eq a
  obtain ⟨V, hV, s, rfl⟩ := M.presheaf.exists_germ_eq m
  have hx : f x ∈ U ⊓ V := ⟨hU, hV⟩
  rw [← Y.presheaf.germ_res_apply (homOfLE (inf_le_left : U ⊓ V ≤ U)) (f x) hx,
    ← M.presheaf.germ_res_apply (homOfLE (inf_le_right : U ⊓ V ≤ V)) (f x) hx,
    ← QCoh.germ_smul, stalkUnit_germ, stalkUnit_germ, Scheme.Hom.germ_stalkMap_apply]
  exact (congrArg _ (Scheme.Modules.Hom.app_smul _ _ _)).trans (QCoh.germ_smul _ _ _ _ _)
def stalkLift (x : X) :
    tensorStalk f M x →ₗ[X.presheaf.stalk x] (((Scheme.Modules.pullback f).obj M).presheaf.stalk x : Type u) :=
  letI : Module (Y.presheaf.stalk (f x)) (((Scheme.Modules.pullback f).obj M).presheaf.stalk x : Type u) :=
    Module.compHom _ (f.stalkMap x).hom
  haveI : IsScalarTower (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)
      (((Scheme.Modules.pullback f).obj M).presheaf.stalk x : Type u) :=
    .of_algebraMap_smul fun _ _ => rfl
  LinearMap.liftBaseChange (X.presheaf.stalk x)
    { toFun := stalkUnit f M x
      map_add' := map_add _
      map_smul' := stalkUnit_smul f M x }
variable {M} {M' : Y.Modules}
def tensorStalkMap (φ : M ⟶ M') (x : X) : tensorStalk f M x →ₗ[X.presheaf.stalk x] tensorStalk f M' x :=
  (QCoh.stalkLinear φ (f x)).baseChange (X.presheaf.stalk x)
end Tensor
end GlobalTheory.StalkProd


