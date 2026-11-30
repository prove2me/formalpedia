-- Prove2me | Definitions.hex_7f.hex_ce.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafCore
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafCore
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T07:59:35.021856+00:00
-- url     : https://prove2.me/theorems/7fcea279-d4f5-4473-a07c-279ef29cb62b
-- title:
--   Twisting Sheaf Core
-- statement:
--   Definitions and structural lemmas for Twisting Sheaf Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/TwistingSheafCore.lean

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_06.hex_ec.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjTwistLeray
import Theorems.hex_6e.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_map_of_alt
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict
import Theorems.hex_03.hex_bc.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_tmul
import Theorems.hex_e8.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_X_mem
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_55.hex_a7.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_iSup_stdOpen
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_6e.hex_45.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_isLocallyFraction_mul
import Theorems.hex_90.hex_d2.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_isLocallyFraction_val
import Theorems.hex_70.hex_34.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_twistMap_bijective
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_ff.hex_17.Thm_GroundTheory_Arith_SchemeCoh_W_tensorToSheaf
import Theorems.hex_ea.hex_69.Thm_GroundTheory_Arith_SchemeCoh_isBasisOn_one
import Theorems.hex_d7.hex_dd.Thm_GroundTheory_Arith_SchemeCoh_isIso_of_isBasisOn
import Theorems.hex_93.hex_8a.Thm_GroundTheory_Arith_SchemeCoh_tensorToSheaf_tensorLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory MvPolynomial
universe u
noncomputable section
namespace ProjTwist
variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
def upow {u : A} (hu : u ∈ 𝒜 1) (k : ℤ) :
    ((preMod (Proj 𝒜)).obj (twistingSheaf 𝒜 k)).obj (op (Proj.basicOpen 𝒜 u)) :=
  twistMap hu k (W := Proj.basicOpen 𝒜 u) (fun x => x.2) 1
lemma val_upow {u : A} (hu : u ∈ 𝒜 1) (k : ℤ) (x : Proj.basicOpen 𝒜 u) :
    val (k := k) (U := Proj.basicOpen 𝒜 u) (upow 𝒜 hu k) x = twistFrac u k x.1 x.2 := by
  change twistFrac u k x.1 x.2 * ((1 : (ProjectiveSpectrum.Proj.structureSheaf 𝒜).obj.obj
    (op (Proj.basicOpen 𝒜 u))).1 x).val = _
  erw [Proj.one_apply, HomogeneousLocalization.val_one, mul_one]
theorem isBasisOn_upow {u : A} (hu : u ∈ 𝒜 1) (k : ℤ) :
    IsBasisOn ((preMod (Proj 𝒜)).obj (twistingSheaf 𝒜 k)) (Proj.basicOpen 𝒜 u) (upow 𝒜 hu k) := by
  intro V h
  have hW : ∀ x : V, u ∉ x.1.asHomogeneousIdeal := fun x => h x.2
  have e : ∀ r : ringOn (Proj 𝒜) V,
      r • resM ((preMod (Proj 𝒜)).obj (twistingSheaf 𝒜 k)) h (upow 𝒜 hu k) =
        twistMap hu k (W := V) hW r := by
    intro r
    apply ProjTwist.ext (k := k) (U := V)
    funext x
    change (r.1 x).val * val (k := k) (U := Proj.basicOpen 𝒜 u) (upow 𝒜 hu k) ⟨x.1, h x.2⟩ =
      twistFrac u k x.1 (hW x) * (r.1 x).val
    rw [val_upow, mul_comm]
  have hb := twistMap_bijective hu k (W := V) hW
  refine ⟨fun a b hab => hb.1 ?_, fun s => ?_⟩
  · rw [← e, ← e]
    exact hab
  · obtain ⟨r, hr⟩ := hb.2 s
    exact ⟨r, (e r).trans hr⟩
def ratio {u v : A} (hu : u ∈ 𝒜 1) (hv : v ∈ 𝒜 1) : Γ(Proj 𝒜, Proj.basicOpen 𝒜 u) :=
  (Proj.awayToSection 𝒜 u).hom (HomogeneousLocalization.mk ⟨1, ⟨v, hv⟩, ⟨u, hu⟩, ⟨1, pow_one u⟩⟩)
variable {𝒜}
variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable {𝒜 : ℕ → σ} [GradedRing 𝒜]
lemma twistFrac_mul (u : A) (a b : ℤ) (x : ProjectiveSpectrum 𝒜)
    (hx : u ∉ x.asHomogeneousIdeal) :
    twistFrac u a x hx * twistFrac u b x hx = twistFrac u (a + b) x hx := by
  rw [twistFrac, twistFrac, twistFrac, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_mul, OneMemClass.coe_one, one_mul, ← pow_add]
  congr 1
  omega
def mulSec {a b : ℤ} {U : (Proj 𝒜).Opens} (s : Γ(twistingSheaf 𝒜 a, U))
    (t : Γ(twistingSheaf 𝒜 b, U)) : Γ(twistingSheaf 𝒜 (a + b), U) :=
  mkSection (val s * val t) (isLocallyFraction_mul rfl (isLocallyFraction_val s)
    (isLocallyFraction_val t))
@[simp] lemma val_mulSec {a b : ℤ} {U : (Proj 𝒜).Opens} (s : Γ(twistingSheaf 𝒜 a, U))
    (t : Γ(twistingSheaf 𝒜 b, U)) (x : U) : val (mulSec s t) x = val s x * val t x := rfl
def mulLin (a b : ℤ) (U : (Proj 𝒜).Opens) :
    ((preMod (Proj 𝒜)).obj (twistingSheaf 𝒜 a)).obj (op U) →ₗ[ringOn (Proj 𝒜) U]
      ((preMod (Proj 𝒜)).obj (twistingSheaf 𝒜 b)).obj (op U) →ₗ[ringOn (Proj 𝒜) U]
        ((preMod (Proj 𝒜)).obj (twistingSheaf 𝒜 (a + b))).obj (op U) :=
  LinearMap.mk₂ _ (fun s t => mulSec s t)
    (fun s s' t => ProjTwist.ext (funext fun x => by
      change (val s x + val s' x) * val t x = val s x * val t x + val s' x * val t x
      ring))
    (fun r s t => ProjTwist.ext (funext fun x => by
      change ((r.1 x).val * val s x) * val t x = (r.1 x).val * (val s x * val t x)
      ring))
    (fun s t t' => ProjTwist.ext (funext fun x => by
      change val s x * (val t x + val t' x) = val s x * val t x + val s x * val t' x
      ring))
    (fun r s t => ProjTwist.ext (funext fun x => by
      change val s x * ((r.1 x).val * val t x) = (r.1 x).val * (val s x * val t x)
      ring))
variable (𝒜) in

def mulPre (a b : ℤ) :
    (preMod (Proj 𝒜)).obj (twistingSheaf 𝒜 a) ⊗ (preMod (Proj 𝒜)).obj (twistingSheaf 𝒜 b) ⟶
      (preMod (Proj 𝒜)).obj (twistingSheaf 𝒜 (a + b)) where
  app U := ModuleCat.ofHom
    (X := ((preMod (Proj 𝒜)).obj (twistingSheaf 𝒜 a) ⊗
      (preMod (Proj 𝒜)).obj (twistingSheaf 𝒜 b)).obj U)
    (Y := ((preMod (Proj 𝒜)).obj (twistingSheaf 𝒜 (a + b))).obj U)
    (by exact TensorProduct.lift (mulLin a b U.unop))
  naturality {U V} f := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro s t
    exact ProjTwist.ext (funext fun x => rfl)
variable (𝒜) in

def twistMul (a b : ℤ) : twistingSheaf 𝒜 a ⊗ twistingSheaf 𝒜 b ⟶ twistingSheaf 𝒜 (a + b) :=
  tensorLift (mulPre 𝒜 a b)
lemma twistMul_app (a b : ℤ) (U : (Proj 𝒜).Opens)
    (s : ((preMod (Proj 𝒜)).obj (twistingSheaf 𝒜 a)).obj (op U))
    (t : ((preMod (Proj 𝒜)).obj (twistingSheaf 𝒜 b)).obj (op U)) :
    ((preMod (Proj 𝒜)).map (twistMul 𝒜 a b)).app (op U)
        ((tensorToSheaf _ _).app (op U) (s ⊗ₜ t : ((preMod (Proj 𝒜)).obj (twistingSheaf 𝒜 a) ⊗
          (preMod (Proj 𝒜)).obj (twistingSheaf 𝒜 b)).obj (op U))) =
      mulSec s t := by
  have := congrArg (fun φ => φ.app (op U) (s ⊗ₜ t : ((preMod (Proj 𝒜)).obj (twistingSheaf 𝒜 a) ⊗
    (preMod (Proj 𝒜)).obj (twistingSheaf 𝒜 b)).obj (op U))) (tensorToSheaf_tensorLift (mulPre 𝒜 a b))
  exact this
lemma mulSec_upow {u : A} (hu : u ∈ 𝒜 1) (a b : ℤ) :
    mulSec (upow 𝒜 hu a) (upow 𝒜 hu b) = upow 𝒜 hu (a + b) :=
  ProjTwist.ext (funext fun x => by
    erw [val_mulSec, val_upow, val_upow, val_upow, twistFrac_mul])
variable (𝒜) in

def oneSections : (twistingSheaf 𝒜 0).sections :=
  ⟨fun U => mkSection (U := U.unop)
      (fun x => ((1 : (ProjectiveSpectrum.Proj.structureSheaf 𝒜).obj.obj U).1 x).val)
      (isLocallyFraction_val_section (𝒜 := 𝒜) _),
    fun _ => ProjTwist.ext (funext fun _ => rfl)⟩
lemma val_oneSections (U : (Proj 𝒜).Opens) (x : U) :
    val (k := 0) (U := U) ((oneSections 𝒜).val (op U)) x = 1 := by
  change ((1 : (ProjectiveSpectrum.Proj.structureSheaf 𝒜).obj.obj (op U)).1 x).val = 1
  erw [Proj.one_apply, HomogeneousLocalization.val_one]
variable (𝒜) in

def unitToTwistZero : 𝟙_ (Proj 𝒜).Modules ⟶ twistingSheaf 𝒜 0 :=
  (SheafOfModules.unitHomEquiv _).symm (oneSections 𝒜)
lemma unitToTwistZero_one (U : (Proj 𝒜).Opens) {u : A} (hu : u ∈ 𝒜 1)
    (h : U ≤ Proj.basicOpen 𝒜 u) :
    ((preMod (Proj 𝒜)).map (unitToTwistZero 𝒜)).app (op U) (1 : ringOn (Proj 𝒜) U) =
      resM ((preMod (Proj 𝒜)).obj (twistingSheaf 𝒜 0)) h (upow 𝒜 hu 0) := by
  have e : ((preMod (Proj 𝒜)).map (unitToTwistZero 𝒜)).app (op U) (1 : ringOn (Proj 𝒜) U) =
      (1 : ringOn (Proj 𝒜) U) • (show ((preMod (Proj 𝒜)).obj (twistingSheaf 𝒜 0)).obj (op U) from
        (oneSections 𝒜).val (op U)) := rfl
  rw [e, one_smul]
  apply ProjTwist.ext (k := 0) (U := U)
  funext x
  change val (k := 0) (U := U) ((oneSections 𝒜).val (op U)) x =
    val (k := 0) (U := Proj.basicOpen 𝒜 u) (upow 𝒜 hu 0) ⟨x.1, h x.2⟩
  rw [val_oneSections]
  erw [val_upow]
  simp [twistFrac]
theorem isIso_twistMul_of_cover (a b : ℤ)
    (hc : ∀ x : Proj 𝒜, ∃ u, u ∈ 𝒜 1 ∧ x ∈ Proj.basicOpen 𝒜 u) : IsIso (twistMul 𝒜 a b) := by
  apply isIso_of_isBasisOn
  intro x
  obtain ⟨u, hu, hx⟩ := hc x
  have e := (twistMul_app a b (Proj.basicOpen 𝒜 u) (upow 𝒜 hu a) (upow 𝒜 hu b)).trans
    (mulSec_upow hu a b)
  refine ⟨Proj.basicOpen 𝒜 u, hx, (tensorToSheaf _ _).app (op (Proj.basicOpen 𝒜 u))
    (upow 𝒜 hu a ⊗ₜ upow 𝒜 hu b :
      ((preMod _).obj (twistingSheaf 𝒜 a) ⊗
        (preMod _).obj (twistingSheaf 𝒜 b)).obj (op (Proj.basicOpen 𝒜 u))),
    ((isBasisOn_upow _ hu a).tmul (isBasisOn_upow _ hu b)).map_of_alt _
      (W_tensorToSheaf _ _), ?_⟩
  rw [e]
  exact isBasisOn_upow _ hu (a + b)
end ProjTwist
namespace ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
open ProjTwist
attribute [local instance] MvPolynomial.gradedAlgebra
lemma exists_mem_stdOpen_proj (x : projectiveSpace A n) : ∃ j, x ∈ stdOpen A n j := by
  have hx : x ∈ ⨆ j, stdOpen A n j := by rw [iSup_stdOpen]; trivial
  exact Opens.mem_iSup.1 hx
instance isIso_twistMul (a b : ℤ) : IsIso (twistMul (grading A n) a b) :=
  isIso_twistMul_of_cover a b fun x => by
    obtain ⟨j, hj⟩ := exists_mem_stdOpen_proj x
    exact ⟨_, X_mem j, hj⟩
def twistMulIso (a b : ℤ) :
    twistingSheaf (grading A n) a ⊗ twistingSheaf (grading A n) b ≅
      twistingSheaf (grading A n) (a + b) :=
  asIso (twistMul (grading A n) a b)
instance isIso_unitToTwistZero : IsIso (unitToTwistZero (grading A n)) := by
  apply isIso_of_isBasisOn
  intro x
  obtain ⟨j, hj⟩ := exists_mem_stdOpen_proj x
  refine ⟨stdOpen A n j, hj, (1 : ringOn _ (stdOpen A n j)), isBasisOn_one _, ?_⟩
  rw [unitToTwistZero_one (stdOpen A n j) (X_mem j) le_rfl]
  exact (isBasisOn_upow _ (X_mem j) 0).restrict le_rfl
instance isNoetherianRing_gradeZero [IsNoetherianRing A] : IsNoetherianRing (grading A n 0) := by
  refine isNoetherianRing_of_surjective A _ (algebraMap A (grading A n 0)) ?_
  rintro ⟨p, hp⟩
  refine ⟨coeff 0 p, Subtype.ext ?_⟩
  rw [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq]
  by_cases h0 : p = 0
  · subst h0
    simp
  · exact (totalDegree_eq_zero_iff_eq_C.1
      (((mem_homogeneousSubmodule _ _).1 hp).totalDegree h0)).symm
instance isScalarTower_gradeZero :
    IsScalarTower A (grading A n 0) (MvPolynomial (Fin (n + 1)) A) :=
  IsScalarTower.of_algebraMap_eq (R := A) (S := grading A n 0) (A := MvPolynomial (Fin (n + 1)) A)
    fun _ => rfl
instance finiteType_gradeZero :
    Algebra.FiniteType (grading A n 0) (MvPolynomial (Fin (n + 1)) A) :=
  Algebra.FiniteType.of_restrictScalars_finiteType A _ _
instance isLocallyNoetherian [IsNoetherianRing A] : IsLocallyNoetherian (projectiveSpace A n) :=
  LocallyOfFiniteType.isLocallyNoetherian (Proj.toSpecZero (grading A n))
def twistZeroIso : twistingSheaf (grading A n) 0 ≅ 𝟙_ (projectiveSpace A n).Modules :=
  (asIso (unitToTwistZero (grading A n))).symm
end ProjSpace
end
end GroundTheory.Arith.SchemeCoh


