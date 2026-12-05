-- Prove2me | Definitions.hex_94.hex_c3.Def_WeilConjectures_P1Proper_Etaleness
-- name    : WeilConjectures_P1Proper_Etaleness
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:51.130827+00:00
-- url     : https://prove2.me/theorems/94c32c9b-0bdd-5482-8e50-c8e83ca72cda
-- title:
--   Affine opens and pushouts in cartesian squares of schemes, and truncations of an ideal on global sections
-- statement:
--   - In a cartesian square of schemes with affine opens $U_S,U_T,U_X$ compatible with the maps, the corresponding open of the fibre product is affine and its ring of sections is the pushout of the others.
--   - For a ring $R$ and an ideal $I$, `gammaIdeal I` is $I$ seen in the global sections of $\operatorname{Spec}R$; the truncation $\operatorname{Spec}(R/I^{n+1})\to\operatorname{Spec}R$ is surjective on global sections with kernel $I^{n+1}$.
--   - Étaleness of ring maps is stable under composition with localizations away from an element at the source.
-- source:
--   Auxiliary material of this formalization (algebraic geometry), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_b3.Def_WeilConjectures_P1Proper_AdicTruncations
import Definitions.hex_96.hex_12.Def_WeilConjectures_P1Proper_FlatnessModuloPowers

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Affine opens and pushouts in cartesian squares of schemes, and truncations of an ideal on global sections -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.P1Proper

set_option backward.isDefEq.respectTransparency.types false

universe u

section Sections

variable {X Y S T : Scheme.{u}} {f : T ⟶ S} {g : Y ⟶ X} {iX : X ⟶ S} {iY : Y ⟶ T}
  (H : IsPullback g iY iX f)
  {US : S.Opens} {UT : T.Opens} {UX : X.Opens} (hUST : UT ≤ f ⁻¹ᵁ US) (hUSX : UX ≤ iX ⁻¹ᵁ US)
  {UY : Y.Opens} (hUY : UY = g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT)

include H hUST hUSX hUY in

theorem isAffineOpen_of_isPullback (hUS : IsAffineOpen US) (hUT : IsAffineOpen UT)
    (hUX : IsAffineOpen UX) : IsAffineOpen UY := by
  have : IsAffine US := hUS
  have : IsAffine UT := hUT
  have : IsAffine UX := hUX
  exact .of_isIso (Scheme.Hom.isPullback_resLE H hUST hUSX hUY).isoPullback.hom

include H in

theorem isPushout_appLE_of_isPullback (hUS : IsAffineOpen US) (hUT : IsAffineOpen UT)
    (hUX : IsAffineOpen UX) :
    IsPushout (iX.appLE US UX hUSX) (f.appLE US UT hUST)
      (g.appLE UX UY (by rw [hUY]; exact inf_le_left))
      (iY.appLE UT UY (by rw [hUY]; exact inf_le_right)) :=
  (isIso_pushoutSection_iff H hUST hUSX hUY).mp
    (isIso_pushoutSection_of_isAffineOpen H hUST hUSX hUY hUS hUT hUX)

end Sections

section Trunc

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The ideal `I` of `R`, transported to the global sections of `Spec R`. -/
def gammaIdeal : Ideal Γ(Spec (CommRingCat.of R), ⊤) :=
  I.comap (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom

theorem appLE_truncSpec_surjective_ker (n : ℕ) :
    Function.Surjective ((truncSpec R I n).appLE ⊤ ⊤ le_top).hom ∧
      RingHom.ker ((truncSpec R I n).appLE ⊤ ⊤ le_top).hom = gammaIdeal I ^ (n + 1) := by
  set φ : CommRingCat.of R ⟶ CommRingCat.of (R ⧸ I ^ (n + 1)) :=
    CommRingCat.ofHom (algebraMap R (R ⧸ I ^ (n + 1)))
  have h1 : (truncSpec R I n).appLE ⊤ ⊤ le_top = (truncSpec R I n).appTop := by
    simp [Scheme.Hom.appLE]
  have h2 : (truncSpec R I n).appTop =
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ φ ≫
        (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I ^ (n + 1)))).inv := by
    rw [Scheme.ΓSpecIso_inv_naturality, Iso.hom_inv_id_assoc]; rfl
  let e := (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv
  let e' := (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I ^ (n + 1)))).commRingCatIsoToRingEquiv
  have h3 : ((truncSpec R I n).appLE ⊤ ⊤ le_top).hom =
      e'.symm.toRingHom.comp ((Ideal.Quotient.mk (I ^ (n + 1))).comp e.toRingHom) := by
    rw [h1, h2]; rfl
  rw [h3]
  refine ⟨e'.symm.surjective.comp (Ideal.Quotient.mk_surjective.comp e.surjective), ?_⟩
  have hg : gammaIdeal I = I.map (e.symm : R →+* Γ(Spec (CommRingCat.of R), ⊤)) := by
    rw [Ideal.map_comap_of_equiv]; rfl
  ext x
  change e'.symm (Ideal.Quotient.mk _ (e x)) = 0 ↔ _
  rw [map_eq_zero_iff _ e'.symm.injective, Ideal.Quotient.eq_zero_iff_mem, hg, ← Ideal.map_pow,
    Ideal.map_comap_of_equiv, RingEquiv.symm_symm, Ideal.mem_comap]

end Trunc

section Local

variable {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
  {X U : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f] (G : U ⟶ X) [IsFinite G]

end Local

section Global

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {I : Ideal R}
  {X U : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f] (G : U ⟶ X) [IsFinite G]

theorem etale_stableUnderCompositionWithLocalizationAwaySource :
    RingHom.StableUnderCompositionWithLocalizationAwaySource RingHom.Etale := by
  intro R S T _ _ _ _ r _ f hf
  have : Algebra.Etale R S := Algebra.Etale.of_isLocalizationAway r
  exact RingHom.Etale.stableUnderComposition _ _ (RingHom.etale_algebraMap.mpr this) hf

end Global

end WeilConjectures.P1Proper


