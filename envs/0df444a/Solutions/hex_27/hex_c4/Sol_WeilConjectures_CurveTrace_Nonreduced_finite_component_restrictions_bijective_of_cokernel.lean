-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.finite_component_restrictions_bijective_of_cokernel
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:17:04.431182+00:00
-- url     : https://prove2.me/submissions/41f3190d-eb7a-46bf-883b-739b514f1af8

import Mathlib
import Definitions.hex_3b.hex_7f.Def_WeilConjectures_CurveTrace_HcBasic
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Theorems.hex_fa.hex_b9.Thm_WeilConjectures_CurveTrace_Nonreduced_pullbackCoeff_eq_finite_cohomology
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.finite_component_restrictions_bijective_of_cokernel`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Nonreduced

/-- Restriction to finitely many finite covers is bijective in degree two when the cokernel has no $H^1$, $H^2$ -/
theorem _root_.solution
    {Y : Scheme.{0}} {I : Type} [Fintype I] {Z : I → Scheme.{0}}
    (a : ∀ i, Z i ⟶ Y) [hfin : ∀ i, IsFinite (a i)]
    (F : SmallEtaleAbelianSheaf Y) (G : ∀ i, SmallEtaleAbelianSheaf (Z i))
    (β : ∀ i, F ⟶ (smallEtalePushforward (a i)).obj (G i))
    [hmono : Mono (biproduct.lift β)]
    (h₁ : Subsingleton ((cokernel (biproduct.lift β)).H 1))
    (h₂ : Subsingleton ((cokernel (biproduct.lift β)).H 2)) :
    Function.Bijective (fun (x : F.H 2) i => pullbackCoeff (a i) (β i) 2 x) := by
  let P := fun i => (smallEtalePushforward (a i)).obj (G i)
  let t : F ⟶ ⨁ P := biproduct.lift β
  let S := ShortComplex.mk t (cokernel.π t) (cokernel.condition t)
  have hs : S.ShortExact := {
    exact := ShortComplex.exact_cokernel t
    mono_f := hmono
    epi_g := inferInstanceAs (Epi (cokernel.π t)) }
  let e := WeilConjectures.CurveTrace.equivOfSubsingleton hs 0 h₁ h₂
  let p := Ext.addEquivBiproduct (const Y (AddCommGrpCat.of (ULift.{1} ℤ)))
    (biproduct.isBilimit P) 2
  let c := Equiv.piCongrRight (fun i => (HFiniteEquiv (a i) (G i) 2).toEquiv)
  have h (x : F.H 2) (i : I) :
      p (e x) i = Sheaf.H.map (β i) 2 x := by
    change (Sheaf.H.map t 2 x).comp (Ext.mk₀ (biproduct.π P i)) (add_zero 2) = _
    rw [Sheaf.H.map_apply, Sheaf.H.map_apply, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀, biproduct.lift_π]
  have he : (fun (x : F.H 2) i => pullbackCoeff (a i) (β i) 2 x) =
      fun x => c (p (e x)) := by
    funext x i
    rw [pullbackCoeff_eq_finite_cohomology]
    change _ = HFinite (a i) (G i) 2 (p (e x) i)
    rw [h]
  rw [he]
  exact c.bijective.comp (p.bijective.comp e.bijective)

end WeilConjectures.CurveTrace.Nonreduced
end

end
