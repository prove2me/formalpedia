-- Prove2me | Definitions.hex_19.hex_da.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubTransfer
-- name    : Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubTransfer
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T07:46:43.539359+00:00
-- url     : https://prove2.me/theorems/19da1e7f-b435-55b8-ab19-4f310653e7db
-- title:
--   Cub Transfer
-- statement:
--   Definitions and structural lemmas for Cub Transfer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/CubTransfer.lean

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_42.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SelfTorusExtensionCoordValuesEqOne
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Theorems.hex_44.hex_0d.Thm_GlobalTheory_UU_toBase_mul_pullback
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_94.hex_67.Thm_GlobalTheory_UnifPullRig_thickMap_fstG
import Theorems.hex_b0.hex_27.Thm_GlobalTheory_isSemiAbelian_of_isAbelianScheme
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
namespace GlobalTheory.GoodReductionUnif
theorem vals_change {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] (P : CP G) (T : Over S) (z : T.left)
    {J' J : (T.left ⟶ G.left) → P.L.L.ι} (hJ' : Good P.L.L z J') (hJ : Good P.L.L z J)
    (W : (T ⟶ G) → (T.left.presheaf.stalk z)ˣ)
    (a : ∀ x : T ⟶ G, W x = gm x.left z _ (P.L.L.g (J x.left) (J' x.left))) :
    (val (L := P.L.L) (φ := fun _ : PUnit => eSec G) (ε := fun _ => 1) P.L.rig T.hom z J =
        W 1 * val (L := P.L.L) (φ := fun _ : PUnit => eSec G) (ε := fun _ => 1) P.L.rig T.hom z J') ∧
      (∀ x : T ⟶ G, val P.sym x.left z J * W x = W x⁻¹ * val P.sym x.left z J') ∧
      ∀ x y u : T ⟶ G, cubV P.c z J x y u * W (x * y) * W (x * u) * W (y * u) * W 1 =
        W (x * y * u) * W x * W y * W u * cubV P.c z J' x y u := by
  obtain ⟨h₁, h₂, h₃⟩ := (IsCPMap.id P).vals T z J' J hJ' hJ W fun x => by
    rw [a, Category.comp_id, gw_idIso _ _ _ (hJ _) (hJ' _)]
  refine ⟨?_, fun x => ?_, fun x y u => ?_⟩
  · rwa [Category.comp_id] at h₁
  · have := h₂ x
    rwa [Category.comp_id] at this
  · have := h₃ x y u
    rwa [_root_.id, cubV_toBase_id] at this
theorem cub_transfer {A A' U : Type} [Monoid A] [Monoid A'] [Monoid U] (β : A →* A') (W : A → U) (W' : A' → U)
    (a : ∀ x, W x = W' (β x)) {x y u : A} {c₁ c₁' c₂ c₂' : U} (e₁ : c₁ = c₁') (e₂ : c₂ = c₂')
    (h : c₁' * W' (β x * β y) * W' (β x * β u) * W' (β y * β u) * W' 1 =
      W' (β x * β y * β u) * W' (β x) * W' (β y) * W' (β u) * c₂') :
    c₁ * W (x * y) * W (x * u) * W (y * u) * W 1 = W (x * y * u) * W x * W y * W u * c₂ := by
  simpa only [a, map_mul, map_one, e₁, e₂] using h
open SelfUnif in

def selfPreU (hG : GlobalFnsSt) {R : Type} [CommRing R] [IsDomain R] (I : Ideal R) (D : DegPre R) [Subsingleton D.X]
    (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (eA : (Over.pullback (jK R)).obj D.P.A ≅ A.A)
    (hA : IsMonHom eA.hom) (w : LB.Iso (A.L.pull eA.hom.left) (D.P.L.pull (pullback.fst D.P.A.hom (jK R))))
    (hw : w.IsGen) : PreU I D A D.P.A where
  semi := isSemiAbelian_of_isAbelianScheme _ D.P.isAb
  gen := eA
  gen_hom := hA
  P := CP.ofDegPre hG D
  wA := w
  wA_gen := hw
  gt := selfGt I D
  gt_q e := by rw [selfGt_pG_left, selfGt_pG_left, UnifPullRig.thickMap_fstG]
  gt_t e χ := corr_of_val D.P.isLB fun y J hJ =>
    (val_pull hJ _ _ _).trans ((selfTorusExtensionCoord_values_eq_one I _ _ χ _ y hJ).trans (selfTorusExtensionCoord_values_eq_one I _ _ χ _ y hJ).symm)
  w := selfW I D
  w_gen := selfW_gen I D
  w_vals e T z JG J hJG hJ W hW := by
    let β := toBaseHom (toBase_mul_pullback D.P.A (thick R I e)) T
    have hβ : ∀ x : T ⟶ thickObj R I e D.P.A, (Over.map (thick R I e)).map x ≫ fstG I e D.P.A = β x :=
      fun x => Over.OverMorphism.ext rfl
    obtain ⟨W', hW'⟩ : ∃ W' : (Over.mk (T.hom ≫ thick R I e) ⟶ D.P.A) → (T.left.presheaf.stalk z)ˣ,
      ∀ x, W' x = gm x.left z _ (D.P.L.g (J x.left) (JG x.left)) := ⟨_, fun _ => rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := vals_change (CP.ofDegPre hG D) (Over.mk (T.hom ≫ thick R I e)) z hJG hJ W' hW'
    have p : ∀ x : T ⟶ thickObj R I e D.P.A, x.left ≫ (selfGt I D e).pG.left = (β x).left :=
      fun x => congrArg (x.left ≫ ·) (selfGt_pG_left I D e)
    have a : ∀ x : T ⟶ thickObj R I e D.P.A, W x = W' (β x) := fun x => by
      refine (hW x).trans ((congrArg (fun q => gw (selfW I D e) x.left z (J q) (fun _ => JG (β x).left)) (p x)).trans ?_)
      exact (selfW_ident I D e _ x.left z _ _ (hJ (β x).left) (hJG (β x).left)).trans (hW' (β x)).symm
    refine ⟨?_, fun x => ?_, fun x y u => ?_⟩
    · rw [a, β.map_one]
      exact h₁
    · rw [a, a, β.map_inv]
      exact (congrArg (fun q => val D.sym q z J * _) (p x)).trans (h₂ (β x))
    · have c₁ : @id (T.left.presheaf.stalk z)ˣ (cubV D.cub (T := (Over.map (thick R I e)).obj T) z J
          ((Over.map (thick R I e)).map x ≫ (selfGt I D e).pG) ((Over.map (thick R I e)).map y ≫ (selfGt I D e).pG)
          ((Over.map (thick R I e)).map u ≫ (selfGt I D e).pG)) =
          cubV (CP.ofDegPre hG D).c (T := Over.mk (T.hom ≫ thick R I e)) z J (β x) (β y) (β u) := by
        rw [selfGt_pG, hβ, hβ, hβ]; rfl
      have c₂ : @id (T.left.presheaf.stalk z)ˣ (cubV (CP.ofDegPre hG D).c (T := (Over.map (thick R I e)).obj T) z JG
          ((Over.map (thick R I e)).map x ≫ fstG I e D.P.A) ((Over.map (thick R I e)).map y ≫ fstG I e D.P.A)
          ((Over.map (thick R I e)).map u ≫ fstG I e D.P.A)) =
          cubV (CP.ofDegPre hG D).c (T := Over.mk (T.hom ≫ thick R I e)) z JG (β x) (β y) (β u) := by
        rw [hβ, hβ, hβ]; rfl
      exact cub_transfer β W W' a c₁ c₂ (h₃ (β x) (β y) (β u))
  w_compat e Z x z j k hj hk := by
    have hj' : (x ≫ (fstG I e D.P.A).left) z ∈ D.P.L.U j :=
      (congrArg (fun q => q (x z) ∈ _) (selfGt_pG_left I D e)).mp hj
    have t : (x ≫ thickMap R I e D.P.A) ≫ (fstG I (e + 1) D.P.A).left = x ≫ (fstG I e D.P.A).left :=
      (Category.assoc _ _ _).trans (congrArg (x ≫ ·) (UnifPullRig.thickMap_fstG I e D.P.A))
    have a := selfW_ident I D e _ x z _ _ hj' hk
    have b := selfW_ident I D (e + 1) _ (x ≫ thickMap R I e _) z _ _
      ((congrArg (fun q => q z ∈ _) t).mpr hj') ((congrArg (fun q => q z ∈ _) t).mpr hk)
    exact (b.trans (congrArg (fun q => gm q z _ (D.P.L.g j k)) t)).trans a.symm
end GlobalTheory.GoodReductionUnif
end


