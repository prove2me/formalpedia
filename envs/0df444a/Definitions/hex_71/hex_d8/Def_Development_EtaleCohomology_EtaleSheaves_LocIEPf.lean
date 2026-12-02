-- Prove2me | Definitions.hex_71.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LocIEPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LocIEPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T09:43:58.695363+00:00
-- url     : https://prove2.me/theorems/71d83a45-73b9-5b4c-bbad-9ee32c5220eb
-- title:
--   Loc IEPf
-- statement:
--   Definitions and structural lemmas for Loc IEPf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocIEPf.lean

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Theorems.hex_26.hex_33.Thm_LateralTheory_E_t_E3Cut_RE_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
namespace LateralTheory.E.LocIEPf
variable {A : Type} [CommRing A]
def DivS (S : Submonoid A) : Type := S
def val {S : Submonoid A} (s : DivS S) : A := (show S from s).1
lemma val_mem {S : Submonoid A} (s : DivS S) : val s ∈ S := (show S from s).2
instance (S : Submonoid A) : Preorder (DivS S) where
  le s t := val s ∣ val t
  le_refl s := dvd_refl _
  le_trans _ _ _ h1 h2 := dvd_trans h1 h2
def mkD {S : Submonoid A} (a : A) (h : a ∈ S) : DivS S := (⟨a, h⟩ : S)
instance (S : Submonoid A) : IsDirected (DivS S) (· ≤ ·) :=
  ⟨fun s t => ⟨mkD (val s * val t) (S.mul_mem (val_mem s) (val_mem t)),
    Dvd.intro _ rfl, Dvd.intro_left _ rfl⟩⟩
instance (S : Submonoid A) : Nonempty (DivS S) := ⟨mkD 1 S.one_mem⟩
lemma unit_of_dvd {a b : A} (h : a ∣ b) : IsUnit (algebraMap A (Localization.Away b) a) := by
  obtain ⟨c, rfl⟩ := h
  refine isUnit_of_mul_isUnit_left (y := algebraMap A (Localization.Away (a * c)) c) ?_
  rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit _
def mp {a b : A} (h : a ∣ b) : Localization.Away a →+* Localization.Away b :=
  IsLocalization.Away.lift a (unit_of_dvd h)
lemma mp_comp {a b : A} (h : a ∣ b) : (mp h).comp (algebraMap A _) = algebraMap A _ :=
  IsLocalization.lift_comp _
lemma mp_alg {a b : A} (h : a ∣ b) (x : A) : mp h (algebraMap A _ x) = algebraMap A _ x :=
  RingHom.congr_fun (mp_comp h) x
lemma ext_away {a : A} {P : Type} [CommRing P] {j k : Localization.Away a →+* P}
    (h : j.comp (algebraMap A _) = k.comp (algebraMap A _)) : j = k :=
  IsLocalization.ringHom_ext (Submonoid.powers a) h
variable (S : Submonoid A)
def F : DivS S ⥤ CommRingCat.{0} where
  obj s := CommRingCat.of (Localization.Away (val s))
  map f := CommRingCat.ofHom (mp (leOfHom f))
  map_id s := by
    ext1; apply ext_away; ext x; exact mp_alg (leOfHom (𝟙 s)) x
  map_comp f g := by
    ext1; apply ext_away; ext x
    exact (by rw [mp_alg, mp_alg, mp_alg] : mp (leOfHom (f ≫ g)) (algebraMap A _ x) =
      mp (leOfHom g) (mp (leOfHom f) (algebraMap A _ x)))
def tN : (Functor.const (DivS S)).obj (CommRingCat.of A) ⟶ F S where
  app s := CommRingCat.ofHom (algebraMap A (Localization.Away (val s)))
  naturality s t f := by
    ext1; apply RingHom.ext; intro x
    exact (mp_alg (leOfHom f) x).symm
variable (B : Type) [CommRing B] [Algebra A B] [IsLocalization S B]
def lB (s : DivS S) : Localization.Away (val s) →+* B :=
  IsLocalization.Away.lift (val s) (IsLocalization.map_units B ⟨val s, val_mem s⟩)
lemma lB_alg (s : DivS S) (x : A) : lB S B s (algebraMap A _ x) = algebraMap A B x :=
  RingHom.congr_fun (IsLocalization.lift_comp _) x
def sN : F S ⟶ (Functor.const (DivS S)).obj (CommRingCat.of B) where
  app s := CommRingCat.ofHom (lB S B s)
  naturality s t f := by
    ext1; apply ext_away; ext x
    exact (by rw [mp_alg, lB_alg, lB_alg] :
      lB S B t (mp (leOfHom f) (algebraMap A _ x)) = lB S B s (algebraMap A _ x))
end LateralTheory.E.LocIEPf


