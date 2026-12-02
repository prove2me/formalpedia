-- Prove2me | Definitions.hex_ff.hex_6c.Def_HodgeComputerFormal_CechDeRham_ComplexAPI
-- name    : HodgeComputerFormal_CechDeRham_ComplexAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:10:49.134793+00:00
-- url     : https://prove2.me/theorems/ff6c260e-f035-59eb-a9b5-3c0aab7aae2b
-- title:
--   HodgeComputer definitions: CechDeRham ComplexAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_ComplexAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Complex.lean

import Definitions.hex_66.hex_4b.Def_HodgeComputerFormal_CechDeRham_Complex
import Theorems.hex_aa.hex_2e.Thm_HodgeComputer_Formal_CechDeRham_complex_refinement
import Theorems.hex_07.hex_9a.Thm_HodgeComputer_Formal_CechDeRham_complex_functoriality

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

namespace HodgeComputer.CechDeRham

universe u

section ComplexAPI

variable {K : Type u} [CommRing K] {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))

theorem refinementMap_mapH_eq_coverIso [X.IsSeparated] (U V : FinAffineCover X)
    (ρ : Fin V.m → Fin U.m) (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j)) (n : ℤ) :
    (refinementMap sX U V ρ hρ).mapH n = (coverIso sX U V n).toLinearMap :=
  HodgeComputer.Formal.CechDeRham.complex_refinement.{u}.refinementMap_mapH_eq_coverIso sX U V ρ hρ n

lemma coverIso_self [X.IsSeparated] (U : FinAffineCover X) (n : ℤ) :
    coverIso sX U U n = LinearEquiv.refl K _ :=
  HodgeComputer.Formal.CechDeRham.complex_refinement.{u}.coverIso_self sX U n

lemma coverIso_symm [X.IsSeparated] (U V : FinAffineCover X) (n : ℤ) :
    (coverIso sX U V n).symm = coverIso sX V U n :=
  HodgeComputer.Formal.CechDeRham.complex_refinement.{u}.coverIso_symm sX U V n

theorem coverIso_trans [X.IsSeparated] (U V W : FinAffineCover X) (n : ℤ) :
    (coverIso sX U V n).trans (coverIso sX V W n) = coverIso sX U W n :=
  HodgeComputer.Formal.CechDeRham.complex_functoriality.{u}.coverIso_trans sX U V W n

lemma H_dR_equiv_comp_coverIso [X.IsSeparated] (hX : Nonempty (FinAffineCover X))
    (U V : FinAffineCover X) (n : ℤ) :
    (coverIso sX U V n).trans (H_dR_equiv sX hX V n) = H_dR_equiv sX hX U n :=
  HodgeComputer.Formal.CechDeRham.complex_functoriality.{u}.H_dR_equiv_comp_coverIso sX hX U V n

end ComplexAPI

section ComplexPullbackAPI

variable {K : Type u} [CommRing K]

theorem pullbackChainMap_wellDefined {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (U₁ U₂ : FinAffineCover X) (V₁ V₂ : FinAffineCover Y)
    (ρ₁ : Fin U₁.m → Fin V₁.m) (hρ₁ : ∀ i, U₁.open_ i ≤ f ⁻¹ᵁ V₁.open_ (ρ₁ i))
    (ρ₂ : Fin U₂.m → Fin V₂.m) (hρ₂ : ∀ i, U₂.open_ i ≤ f ⁻¹ᵁ V₂.open_ (ρ₂ i)) (n : ℤ) :
    (H_dR_equiv sX hX U₁ n).toLinearMap ∘ₗ (pullbackChainMap hf U₁ V₁ ρ₁ hρ₁).mapH n ∘ₗ
      (H_dR_equiv sY hY V₁ n).symm.toLinearMap =
    (H_dR_equiv sX hX U₂ n).toLinearMap ∘ₗ (pullbackChainMap hf U₂ V₂ ρ₂ hρ₂).mapH n ∘ₗ
      (H_dR_equiv sY hY V₂ n).symm.toLinearMap :=
  HodgeComputer.Formal.CechDeRham.complex_functoriality.{u}.pullbackChainMap_wellDefined hf hX hY U₁ U₂ V₁ V₂ ρ₁ hρ₁ ρ₂ hρ₂ n

lemma H_dR_pullback_eq_pullbackChainMap {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (U : FinAffineCover X) (V : FinAffineCover Y)
    (ρ : Fin U.m → Fin V.m) (hρ : ∀ i, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i)) (n : ℤ) :
    H_dR_pullback hf hX hY n =
      (H_dR_equiv sX hX U n).toLinearMap ∘ₗ (pullbackChainMap hf U V ρ hρ).mapH n ∘ₗ
        (H_dR_equiv sY hY V n).symm.toLinearMap :=
  HodgeComputer.Formal.CechDeRham.complex_functoriality.{u}.H_dR_pullback_eq_pullbackChainMap hf hX hY U V ρ hρ n

lemma H_dR_pullback_id {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (hX : Nonempty (FinAffineCover X)) (n : ℤ) :
    H_dR_pullback (f := 𝟙 X) (Category.id_comp sX) hX hX n = LinearMap.id :=
  HodgeComputer.Formal.CechDeRham.complex_functoriality.{u}.H_dR_pullback_id sX hX n

lemma H_dR_pullback_comp {X Y Z : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hZ : Nonempty (FinAffineCover Z)) (n : ℤ) :
    H_dR_pullback (f := f ≫ g) (by rw [Category.assoc, hg, hf]) hX hZ n =
      (H_dR_pullback hf hX hY n).comp (H_dR_pullback hg hY hZ n) :=
  HodgeComputer.Formal.CechDeRham.complex_functoriality.{u}.H_dR_pullback_comp hf hg hX hY hZ n

end ComplexPullbackAPI

end HodgeComputer.CechDeRham


