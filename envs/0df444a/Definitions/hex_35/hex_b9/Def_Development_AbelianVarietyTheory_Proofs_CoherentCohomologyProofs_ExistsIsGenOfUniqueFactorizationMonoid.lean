-- Prove2me | Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
-- name    : Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T08:23:00.390103+00:00
-- url     : https://prove2.me/theorems/35b946cd-ebbf-4fc7-902e-6d5c06cc31a1
-- title:
--   Exists Is Gen Of Unique Factorization Monoid
-- statement:
--   Definitions and structural lemmas for Exists Is Gen Of Unique Factorization Monoid, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsIsGenOfUniqueFactorizationMonoid.lean

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_48.hex_e5.Thm_GlobalTheory_LB_chartEquiv_apply
import Theorems.hex_9f.hex_68.Thm_GlobalTheory_LB_chartEquiv_change
import Theorems.hex_0d.hex_c2.Thm_GlobalTheory_LB_chartEquiv_map
import Theorems.hex_48.hex_2a.Thm_GlobalTheory_LB_chartEquiv_symm_apply
import Theorems.hex_da.hex_47.Thm_GlobalTheory_LB_coord_homOfSec_app
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_95.hex_b0.Thm_GlobalTheory_QCoh_res_res
import Theorems.hex_d3.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_res_res
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory
namespace LB
variable {X : Scheme.{0}}
section Frames
variable {F G : X.Modules} {U U' V W : X.Opens}
def IsFrame (e : Γ(F, U)) : Prop :=
  ∀ (V : X.Opens) (h : V ≤ U),
    Function.Bijective fun a : Γ(X, V) => a • F.presheaf.map (homOfLE h).op e
theorem isFrame_chartSec {L : LB X} (hL : L.IsLB) (i : L.ι) : IsFrame (chartSec hL i) :=
  bijective_smul_chartSec hL i
theorem map_smul_resG (h : V ≤ U) (a : Γ(X, U)) (s : Γ(F, U)) :
    F.presheaf.map (homOfLE h).op (a • s) = resG X h a • F.presheaf.map (homOfLE h).op s :=
  F.map_smul (homOfLE h) a s
theorem app_map (φ : F ⟶ G) (h : V ≤ U) (s : Γ(F, U)) :
    φ.app V (F.presheaf.map (homOfLE h).op s) = G.presheaf.map (homOfLE h).op (φ.app U s) :=
  ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE h).op) s
def appLinear (φ : F ⟶ G) (V : X.Opens) : Γ(F, V) →ₗ[Γ(X, V)] Γ(G, V) where
  toFun := φ.app V
  map_add' := map_add _
  map_smul' := Scheme.Modules.Hom.app_smul φ
@[simp] theorem appLinear_apply (φ : F ⟶ G) (V : X.Opens) (s : Γ(F, V)) :
    appLinear φ V s = φ.app V s := rfl
def appLinearEquiv (φ : F ≅ G) (V : X.Opens) : Γ(F, V) ≃ₗ[Γ(X, V)] Γ(G, V) :=
  LinearEquiv.ofBijective (appLinear φ.hom V)
    (ConcreteCategory.bijective_of_isIso (φ.hom.app V))
@[simp] theorem appLinearEquiv_apply (φ : F ≅ G) (V : X.Opens) (s : Γ(F, V)) :
    appLinearEquiv φ V s = φ.hom.app V s := rfl
theorem mod_ext_of_cover {ι : Type*} (W : ι → X.Opens) (hW : ∀ k, W k ≤ V)
    (hc : V ≤ iSup W) {s t : Γ(F, V)}
    (h : ∀ k, F.presheaf.map (homOfLE (hW k)).op s = F.presheaf.map (homOfLE (hW k)).op t) :
    s = t :=
  TopCat.Sheaf.eq_of_locally_eq' (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf Ab X) W V
    (fun k => homOfLE (hW k)) hc s t h
theorem exists_mod_of_cover {ι : Type*} (W : ι → X.Opens) (hW : ∀ k, W k ≤ V)
    (hc : V ≤ iSup W) (s : ∀ k, Γ(F, W k))
    (h : ∀ k l, F.presheaf.map (homOfLE (inf_le_left : W k ⊓ W l ≤ W k)).op (s k) =
      F.presheaf.map (homOfLE (inf_le_right : W k ⊓ W l ≤ W l)).op (s l)) :
    ∃ t : Γ(F, V), ∀ k, F.presheaf.map (homOfLE (hW k)).op t = s k :=
  (TopCat.Sheaf.existsUnique_gluing' (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf Ab X) W V
    (fun k => homOfLE (hW k)) hc s h).exists
namespace IsFrame
variable {e : Γ(F, U)} {e' : Γ(F, U')}
theorem map (he : IsFrame e) (h : V ≤ U) : IsFrame (F.presheaf.map (homOfLE h).op e) :=
  fun W h' => by
    rw [QCoh.res_res]
    exact he W _
theorem app (he : IsFrame e) (φ : F ≅ G) : IsFrame (φ.hom.app U e) := fun V h => by
  have : (fun a : Γ(X, V) => a • G.presheaf.map (homOfLE h).op (φ.hom.app U e)) =
      appLinearEquiv φ V ∘ fun a : Γ(X, V) => a • F.presheaf.map (homOfLE h).op e := by
    ext a
    rw [Function.comp_apply, map_smul, appLinearEquiv_apply, app_map]
  rw [this]
  exact (appLinearEquiv φ V).bijective.comp (he V h)
def repr (he : IsFrame e) (h : V ≤ U) : Γ(F, V) ≃ₗ[Γ(X, V)] Γ(X, V) :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(X, V) Γ(F, V)
    (F.presheaf.map (homOfLE h).op e)) (he V h)).symm
theorem repr_smul (he : IsFrame e) (h : V ≤ U) (s : Γ(F, V)) :
    he.repr h s • F.presheaf.map (homOfLE h).op e = s :=
  (he.repr h).symm_apply_apply s
theorem repr_eq (he : IsFrame e) (h : V ≤ U) {s : Γ(F, V)} {a : Γ(X, V)}
    (ha : a • F.presheaf.map (homOfLE h).op e = s) : he.repr h s = a := by
  rw [← ha]
  exact (he.repr h).apply_symm_apply a
theorem resG_repr (he : IsFrame e) (h : V ≤ U) (h' : W ≤ V) (s : Γ(F, V)) :
    resG X h' (he.repr h s) = he.repr (h'.trans h) (F.presheaf.map (homOfLE h').op s) := by
  refine (he.repr_eq _ ?_).symm
  rw [← QCoh.res_res F h h', ← map_smul_resG, repr_smul]
theorem repr_change (he : IsFrame e) (he' : IsFrame e') (h : V ≤ U) (h' : V ≤ U') (s : Γ(F, V)) :
    he.repr h s = he.repr h (F.presheaf.map (homOfLE h').op e') * he'.repr h' s := by
  conv_lhs => rw [← he'.repr_smul h' s]
  rw [map_smul, smul_eq_mul, mul_comm]
theorem repr_self (he : IsFrame e) (h : V ≤ U) :
    he.repr h (F.presheaf.map (homOfLE h).op e) = 1 :=
  he.repr_eq h (one_smul _ _)
def unit (he : IsFrame e) (he' : IsFrame e') (h : V ≤ U) (h' : V ≤ U') : Γ(X, V)ˣ :=
  Units.mkOfMulEqOne (he.repr h (F.presheaf.map (homOfLE h').op e'))
    (he'.repr h' (F.presheaf.map (homOfLE h).op e))
    (by rw [← he.repr_change he' h h', repr_self])
theorem val_unit (he : IsFrame e) (he' : IsFrame e') (h : V ≤ U) (h' : V ≤ U') :
    (he.unit he' h h' : Γ(X, V)) = he.repr h (F.presheaf.map (homOfLE h').op e') := rfl
theorem resG_unit (he : IsFrame e) (he' : IsFrame e') (h : V ≤ U) (h' : V ≤ U') (h'' : W ≤ V) :
    resG X h'' (he.unit he' h h' : Γ(X, V)) =
      he.repr (h''.trans h) (F.presheaf.map (homOfLE (h''.trans h')).op e') := by
  rw [val_unit, resG_repr, QCoh.res_res]
end IsFrame
end Frames
section OfFrames
variable {F : X.Modules} {ι : Type} {U : ι → X.Opens} {e : ∀ i, Γ(F, U i)}
abbrev ofFrames (he : ∀ i, IsFrame (e i)) : LB X where
  ι := ι
  U := U
  g i j := (he i).unit (he j) inf_le_left inf_le_right
theorem resG_ofFrames_g (he : ∀ i, IsFrame (e i)) (i j : ι) {W : X.Opens} (h : W ≤ U i ⊓ U j) :
    resG X h ((ofFrames he).g i j : Γ(X, U i ⊓ U j)) =
      (he i).repr (h.trans inf_le_left)
        (F.presheaf.map (homOfLE (h.trans inf_le_right)).op (e j)) :=
  (he i).resG_unit (he j) _ _ h
theorem ofFrames_isLB (he : ∀ i, IsFrame (e i)) (hU : ⨆ i, U i = ⊤) : (ofFrames he).IsLB where
  cover := hU
  g_self i := Units.ext ((resG_ofFrames_g he i i _).trans ((he i).repr_self _))
  cocycle i j k := Units.ext <| by
    rw [Units.val_mul, val_res, val_res, val_res]
    rw [resG_ofFrames_g, resG_ofFrames_g, resG_ofFrames_g]
    exact ((he i).repr_change (he j) _ _ _).symm
def toFramesLinear (he : ∀ i, IsFrame (e i)) (V : X.Opens) :
    Γ(F, V) →ₗ[Γ(X, V)] Γ(toMod (ofFrames he), V) where
  toFun s := mkSec (L := ofFrames he) (fun i => (he i).repr (inf_le_right : V ⊓ U i ≤ U i)
      (F.presheaf.map (homOfLE inf_le_left).op s)) fun i j => by
    rw [resG_ofFrames_g, IsFrame.resG_repr, IsFrame.resG_repr, QCoh.res_res, QCoh.res_res]
    exact (he i).repr_change (he j) _ _ _
  map_add' s t := sec_ext fun i => by
    simp only [coord_add, map_add]
    rfl
  map_smul' a s := sec_ext fun i => by
    simp only [coord_smul, map_smul_resG, map_smul, smul_eq_mul, RingHom.id_apply]
    rfl
theorem coord_toFramesLinear (he : ∀ i, IsFrame (e i)) (V : X.Opens) (s : Γ(F, V)) (i : ι) :
    coord (toFramesLinear he V s) i = (he i).repr (inf_le_right : V ⊓ U i ≤ U i)
      (F.presheaf.map (homOfLE inf_le_left).op s) := rfl
theorem bijective_toFramesLinear (he : ∀ i, IsFrame (e i)) (hU : ⨆ i, U i = ⊤) (V : X.Opens) :
    Function.Bijective (toFramesLinear he V) := by
  constructor
  · intro s t h
    refine mod_ext_of_cover (fun i => V ⊓ U i) (fun _ => inf_le_left) (le_iSup_inf hU V)
      fun i => ((he i).repr inf_le_right).injective ?_
    exact congrArg (fun s => coord s i) h
  · intro t
    obtain ⟨s, hs⟩ := exists_mod_of_cover (F := F) (fun i => V ⊓ U i) (fun _ => inf_le_left)
      (le_iSup_inf hU V)
      (fun i => coord t i •
        F.presheaf.map (homOfLE inf_le_right).op (e i)) fun i j => by
        have hij : V ⊓ U i ⊓ (V ⊓ U j) ≤ U i ⊓ U j := inf_le_inf inf_le_right inf_le_right
        have h₁ := coord_rel t i j inf_le_left inf_le_right hij
        rw [resG_ofFrames_g] at h₁
        rw [map_smul_resG, map_smul_resG, QCoh.res_res, QCoh.res_res]
        rw [h₁]
        rw [mul_comm, mul_smul, IsFrame.repr_smul]
    refine ⟨s, sec_ext fun i => ?_⟩
    rw [coord_toFramesLinear, hs]
    exact (he i).repr_eq _ rfl
def ofFramesIso (he : ∀ i, IsFrame (e i)) (hU : ⨆ i, U i = ⊤) : F ≅ toMod (ofFrames he) :=
  isoOfLinear (fun V => LinearEquiv.ofBijective _ (bijective_toFramesLinear he hU V))
    fun {V W} h s => sec_ext fun i => by
      rw [coord_map, LinearEquiv.ofBijective_apply, LinearEquiv.ofBijective_apply,
        coord_toFramesLinear, coord_toFramesLinear, IsFrame.resG_repr, QCoh.res_res,
        QCoh.res_res]
end OfFrames
section Hom
variable {L M : LB X}
theorem map_chartSec_change (hL : L.IsLB) (i j : L.ι) {V : X.Opens} (hi : V ≤ L.U i)
    (hj : V ≤ L.U j) :
    (toMod L).presheaf.map (homOfLE hj).op (chartSec hL j) =
      resG X (le_inf hi hj) (L.g i j : Γ(X, L.U i ⊓ L.U j)) •
        (toMod L).presheaf.map (homOfLE hi).op (chartSec hL i) :=
  sec_ext fun k => by
    simp only [coord_map, coord_smul, coord_chartSec, resG_resG]
    rw [mul_comm]
    exact (resG_cocycle hL k i j _ _ _).symm
def homFun (hL : L.IsLB) (hM : M.IsLB) (φ : toMod L ⟶ toMod M) (p : M.ι) (q : L.ι) :
    Γ(X, M.U p ⊓ L.U q) :=
  chartEquiv hM p inf_le_left
    ((toMod M).presheaf.map (homOfLE inf_le_right).op (φ.app _ (chartSec hL q)))
theorem resG_homFun (hL : L.IsLB) (hM : M.IsLB) (φ : toMod L ⟶ toMod M) (p : M.ι) (q : L.ι)
    {W : X.Opens} (h : W ≤ M.U p ⊓ L.U q) :
    resG X h (homFun hL hM φ p q) = chartEquiv hM p (h.trans inf_le_left) (appLinear φ W
      ((toMod L).presheaf.map (homOfLE (h.trans inf_le_right)).op (chartSec hL q))) := by
  rw [homFun, ← chartEquiv_map, QCoh.res_res, appLinear_apply, app_map]
def secOfHom (hL : L.IsLB) (hM : M.IsLB) (φ : toMod L ⟶ toMod M) : LB.Sec (LB.div M L) where
  f p := homFun hL hM φ p.1 p.2
  compat := by
    rintro ⟨p, q⟩ ⟨p', q'⟩
    let W : X.Opens := M.U p ⊓ L.U q ⊓ (M.U p' ⊓ L.U q')
    have hp : W ≤ M.U p ⊓ M.U p' := inf_le_inf inf_le_left inf_le_left
    have hq : W ≤ L.U q ⊓ L.U q' := inf_le_inf inf_le_right inf_le_right
    change resG X (inf_le_left : W ≤ _) (homFun hL hM φ p q) =
      ((res hp (M.g p p') * (res hq (L.g q q'))⁻¹ : Γ(X, W)ˣ) : Γ(X, W)) *
        resG X (inf_le_right : W ≤ _) (homFun hL hM φ p' q')
    rw [resG_homFun, resG_homFun, map_chartSec_change hL q q' (hq.trans inf_le_left), map_smul,
      map_smul, smul_eq_mul, chartEquiv_change hM p p' _ (hp.trans inf_le_right), ← val_res,
      ← val_res, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
theorem homCoord_secOfHom (hL : L.IsLB) (hM : M.IsLB) (φ : toMod L ⟶ toMod M) (p : M.ι)
    (q : L.ι) : homCoord (secOfHom hL hM φ) p q = homFun hL hM φ p q := rfl
theorem homOfSec_secOfHom (hL : L.IsLB) (hM : M.IsLB) (φ : toMod L ⟶ toMod M) :
    homOfSec hL hM (secOfHom hL hM φ) = φ := by
  ext V s : 3
  refine sec_ext_of_cover hL.cover fun p q => ?_
  have h₁ : V ⊓ M.U p ⊓ L.U q ≤ V := inf_le_left.trans inf_le_left
  have h₂ : V ⊓ M.U p ⊓ L.U q ≤ M.U p := inf_le_left.trans inf_le_right
  have e₁ := chartEquiv_apply hM p h₂ ((toMod M).presheaf.map (homOfLE h₁).op (φ.app V s))
  have e₂ := chartEquiv_apply hL q (inf_le_right : V ⊓ M.U p ⊓ L.U q ≤ L.U q)
    ((toMod L).presheaf.map (homOfLE h₁).op s)
  rw [coord_map, resG_resG] at e₁ e₂
  rw [coord_homOfSec_app hL hM _ s p q _ (le_inf h₁ inf_le_right) (le_inf h₂ inf_le_right),
    homCoord_secOfHom, resG_homFun, ← e₁, ← e₂, mul_comm, ← smul_eq_mul, ← map_smul, ← map_smul,
    ← chartEquiv_symm_apply, LinearEquiv.symm_apply_apply, appLinear_apply, app_map]
theorem secOfHom_homOfSec (hL : L.IsLB) (hM : M.IsLB) (w : LB.Sec (LB.div M L)) :
    secOfHom hL hM (homOfSec hL hM w) = w := by
  refine f_injective (funext fun ⟨p, q⟩ => ?_)
  change homFun hL hM _ p q = homCoord w p q
  rw [homFun, chartEquiv_apply, coord_map, resG_resG,
    coord_homOfSec_app hL hM w _ p q _ (le_inf inf_le_right inf_le_right) le_rfl, coord_chartSec,
    resG_resG, resG_g_self hL, mul_one, resG_self]
def homEquiv (hL : L.IsLB) (hM : M.IsLB) : LB.Sec (LB.div M L) ≃ (toMod L ⟶ toMod M) where
  toFun := homOfSec hL hM
  invFun := secOfHom hL hM
  left_inv := secOfHom_homOfSec hL hM
  right_inv := homOfSec_secOfHom hL hM
end Hom
section Affine
variable {F : X.Modules} {U : X.Opens} {L M : LB X}
end Affine
section Spectrum
variable {R : Type} [CommRing R] {L M : LB (Sp R)}
variable (R) in

def globalRingEquiv : R ≃+* Γ(Sp R, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv
instance secModuleSp : Module R (LB.Sec L) :=
  Module.compHom (LB.Sec L) (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
theorem spec_smul_top {S : CommRingCat.{0}} (F : (Spec S).Modules) (r : S) (s : Γ(F, ⊤)) :
    r • s = (show Γ(Spec S, ⊤) from (Scheme.ΓSpecIso S).inv r) • s :=
  congrArg (fun a : Γ(Spec S, ⊤) => a • s) (resG_self (X := Spec S) le_top _)
variable (L) in

def globalEquivSp :
    (modulesSpecToSheaf (R := CommRingCat.of R).obj (toMod L)).presheaf.obj (op ⊤) ≃ₗ[R]
      LB.Sec L where
  __ := (globalEquiv L).toAddEquiv
  map_smul' r s := (congrArg (globalEquiv L)
    (spec_smul_top (S := CommRingCat.of R) (toMod L) r s)).trans ((globalEquiv L).map_smul _ s)
def secEquivOfIso (φ : toMod L ≅ toMod M) : LB.Sec L ≃ₗ[R] LB.Sec M where
  __ := ((globalEquiv L).symm ≪≫ₗ appLinearEquiv φ ⊤ ≪≫ₗ globalEquiv M).toAddEquiv
  map_smul' r σ := map_smul ((globalEquiv L).symm ≪≫ₗ appLinearEquiv φ ⊤ ≪≫ₗ globalEquiv M)
    (globalRingEquiv R r) σ
def tildeSecIso (hL : L.IsLB) :
    tilde (R := CommRingCat.of R) (ModuleCat.of R (LB.Sec L)) ≅ toMod L :=
  haveI := isQuasicoherent_toMod hL
  (tilde.functor (CommRingCat.of R)).mapIso (globalEquivSp L).symm.toModuleIso ≪≫
    @asIso _ _ _ _ (Scheme.Modules.fromTildeΓ (R := CommRingCat.of R) (toMod L))
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := CommRingCat.of R) (toMod L))
end Spectrum
end LB
end GlobalTheory


