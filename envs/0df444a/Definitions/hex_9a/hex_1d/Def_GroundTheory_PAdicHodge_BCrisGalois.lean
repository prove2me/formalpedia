-- Prove2me | Definitions.hex_9a.hex_1d.Def_GroundTheory_PAdicHodge_BCrisGalois
-- name    : GroundTheory_PAdicHodge_BCrisGalois
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T13:03:34.983298+00:00
-- url     : https://prove2.me/theorems/9a1dfd6a-820f-5f2a-8e33-95906d12c07e
-- title:
--   BCris Galois
-- statement:
--   Definitions and structural lemmas for BCris Galois, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisGalois.lean

import Mathlib
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Theorems.hex_e8.hex_b3.Thm_GroundTheory_PAdicHodge_ACris_gal_smul_algebraMap_plus
import Theorems.hex_b4.hex_7e.Thm_GroundTheory_PAdicHodge_ACris_iota_gal_smul
import Theorems.hex_03.hex_3f.Thm_GroundTheory_PAdicHodge_ACris_iota_injective
import Theorems.hex_40.hex_81.Thm_GroundTheory_PAdicHodge_ACris_iota_padicInt
import Theorems.hex_e3.hex_e2.Thm_GroundTheory_PAdicHodge_ACris_iota_periodT
import Theorems.hex_7f.hex_b0.Thm_GroundTheory_PAdicHodge_gal_smul_fontaineT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
section AwayAction
variable {G R : Type*} [Monoid G] [CommRing R] [MulSemiringAction G R] (t : R)
def awaySMulHom (h : ∀ σ : G, IsUnit (algebraMap R (Localization.Away t) (σ • t))) (σ : G) :
    Localization.Away t →+* Localization.Away t :=
  Localization.awayLift
    ((algebraMap R (Localization.Away t)).comp (MulSemiringAction.toRingHom G R σ)) t (h σ)
variable {t} (h : ∀ σ : G, IsUnit (algebraMap R (Localization.Away t) (σ • t)))
theorem awaySMulHom_algebraMap (σ : G) (x : R) :
    awaySMulHom t h σ (algebraMap R (Localization.Away t) x) =
      algebraMap R (Localization.Away t) (σ • x) :=
  IsLocalization.lift_eq _ x
theorem awaySMulHom_one : awaySMulHom t h (1 : G) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers t)
  refine RingHom.ext fun x => ?_
  rw [RingHom.comp_apply, awaySMulHom_algebraMap, one_smul, RingHom.comp_apply, RingHom.id_apply]
theorem awaySMulHom_mul (σ τ : G) :
    awaySMulHom t h (σ * τ) = (awaySMulHom t h σ).comp (awaySMulHom t h τ) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers t)
  refine RingHom.ext fun x => ?_
  rw [RingHom.comp_apply, awaySMulHom_algebraMap, mul_smul, RingHom.comp_apply, RingHom.comp_apply,
    awaySMulHom_algebraMap, awaySMulHom_algebraMap]
def awayMulSemiringAction : MulSemiringAction G (Localization.Away t) where
  smul σ x := awaySMulHom t h σ x
  one_smul x := by
    change awaySMulHom t h 1 x = x
    rw [awaySMulHom_one, RingHom.id_apply]
  mul_smul σ τ x := by
    change awaySMulHom t h (σ * τ) x = awaySMulHom t h σ (awaySMulHom t h τ x)
    rw [awaySMulHom_mul, RingHom.comp_apply]
  smul_zero σ := map_zero (awaySMulHom t h σ)
  smul_add σ := map_add (awaySMulHom t h σ)
  smul_one σ := map_one (awaySMulHom t h σ)
  smul_mul σ := map_mul (awaySMulHom t h σ)
end AwayAction
namespace ACris
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
def chiCris (σ : Gal(PadicAlgCl p/K)) : ACris ℂ_[p] p :=
  algebraMap (AInf ℂ_[p] p) (ACris ℂ_[p] p)
    (IsPerfectoidField.padicIntToWitt p (cycloChar K σ : ℤ_[p]))
theorem isUnit_chiCris (σ : Gal(PadicAlgCl p/K)) : IsUnit (chiCris σ) :=
  ((cycloChar K σ).isUnit.map (IsPerfectoidField.padicIntToWitt p)).map _
theorem gal_smul_periodT (σ : Gal(PadicAlgCl p/K)) {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1) :
    σ • periodT hε = chiCris σ * periodT hε := by
  apply iota_injective (K := ℂ_[p]) (p := p)
  rw [iota_gal_smul, iota_periodT, map_mul, iota_periodT, chiCris, iota_padicInt,
    gal_smul_fontaineT]
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
omit hp in
theorem isUnit_map_of_eq_mul {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) {x c t : A}
    (h : x = c * t) (hc : IsUnit c) (ht : IsUnit (f t)) : IsUnit (f x) := by
  rw [h, map_mul]
  exact (hc.map f).mul ht
theorem isUnit_gal_smul_periodT (σ : Gal(PadicAlgCl p/K)) :
    IsUnit (algebraMap (BCrisPlus ℂ_[p] p) (BCris hε)
      (σ • algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p) (periodT hε))) :=
  isUnit_map_of_eq_mul (algebraMap (BCrisPlus ℂ_[p] p) (BCris hε))
    ((gal_smul_algebraMap_plus σ _).trans
      ((congrArg (algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p)) (gal_smul_periodT σ hε)).trans
        (map_mul _ _ _)))
    ((isUnit_chiCris σ).map _) (IsLocalization.Away.algebraMap_isUnit (S := BCris hε) _)
def galB (σ : Gal(PadicAlgCl p/K)) : BCris hε →+* BCris hε :=
  awaySMulHom _ (isUnit_gal_smul_periodT hε) σ
def galBAction : MulSemiringAction Gal(PadicAlgCl p/K) (BCris hε) :=
  awayMulSemiringAction (isUnit_gal_smul_periodT hε)
end ACris
end GroundTheory.PAdicHodge


