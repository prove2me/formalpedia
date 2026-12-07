-- Prove2me | solution 1 for WeilConjectures.Etale.henselian_sections_restrict_bijective_of_codimTwo
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:33:52.672701+00:00
-- url     : https://prove2.me/submissions/d13e0bc6-e1b2-4ca8-86a5-db5652183c67

import Mathlib
import Theorems.hex_80.hex_20.Thm_Polynomial_henselianTruncation_free_finite_finrank
import Theorems.hex_ad.hex_9c.Thm_WeilConjectures_Etale_finiteFree_sections_restrict_bijective_of_codimTwo
import Theorems.hex_72.hex_52.Thm_WeilConjectures_Etale_spec_sections_restrict_bijective_of_codimTwo
import Theorems.hex_db.hex_c9.Thm_WeilConjectures_Etale_tHenselization_sections_restrict_bijective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.henselian_sections_restrict_bijective_of_codimTwo`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.etaleProperty WeilConjectures.Etale.etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private etaleProperty etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

universe u

private instance instSolutionAux1 : etaleProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

private instance instSolutionAux2 : etaleProperty.IsStableUnderCobaseChange :=
  RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux3 : etaleProperty.ContainsIdentities where
  id_mem X := RingHom.Etale.containsIdentities X

private instance instSolutionAux4 : etaleProperty.HasOfPrecompProperty etaleProperty where
  of_precomp f g hf hfg := etale_right_of_comp f.hom g.hom hf hfg

variable {A C : Type u} [CommRing A] [CommRing C]

variable {D : Type u} [CommRing D]

variable {B : Type u} [CommRing B]

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures WeilConjectures.Etale in
/-- $H^0(V)=A$, $H^0(U)=A\{t\}$, $H^0(U_\nu)=A\{t\}/t^{\nu+1}$ -/
theorem _root_.solution
    (A : Type) [CommRing A] [HenselianLocalRing A] [IsNoetherianRing A] [IsDomain A]
    [IsIntegrallyClosed A] (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V) :
    (Function.Bijective ((Spec (.of A)).presheaf.map
        (homOfLE (show (V : (Spec (.of A)).Opens) ≤ ⊤ from le_top)).op) ∧
      Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (Spec (.of A)).presheaf.map
          (homOfLE (show (V : (Spec (.of A)).Opens) ≤ ⊤ from le_top)).op)) ∧
    (let B := THens A (IsLocalRing.maximalIdeal A)
      let q : Spec (.of B) ⟶ Spec (.of A) :=
        Spec.map (CommRingCat.ofHom (tBase A (IsLocalRing.maximalIdeal A)))
      Function.Bijective ((Spec (.of B)).presheaf.map
          (homOfLE (show q ⁻¹ᵁ V ≤ ⊤ from le_top)).op) ∧
        Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
          (Spec (.of B)).presheaf.map (homOfLE (show q ⁻¹ᵁ V ≤ ⊤ from le_top)).op)) ∧
    ∀ ν : ℕ, Function.Bijective ((Spec (.of (Polynomial.henselianTruncationRing A ν))).presheaf.map
      (homOfLE (show (Spec.map (CommRingCat.ofHom
          (algebraMap A (Polynomial.henselianTruncationRing A ν)))) ⁻¹ᵁ
            (V : (Spec (.of A)).Opens) ≤ ⊤ from le_top)).op) := by
  refine ⟨WeilConjectures.Etale.spec_sections_restrict_bijective_of_codimTwo A V hV,
    WeilConjectures.Etale.tHenselization_sections_restrict_bijective A V hV, fun ν ↦ ?_⟩
  obtain ⟨h1, h2, -⟩ := Polynomial.henselianTruncation_free_finite_finrank A ν
  exact WeilConjectures.Etale.finiteFree_sections_restrict_bijective_of_codimTwo A _ V hV
end

end
