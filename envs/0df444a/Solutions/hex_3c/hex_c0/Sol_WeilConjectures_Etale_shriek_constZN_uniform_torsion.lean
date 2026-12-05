-- Prove2me | solution 1 for WeilConjectures.Etale.shriek_constZN_uniform_torsion
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:29:42.119498+00:00
-- url     : https://prove2.me/submissions/59a9264f-d1eb-4537-bc08-6f0667edb28c

import Mathlib
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriek_constZN_uniform_torsion`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.EtaleUniformTorsion

universe u1 u2 v1 v2

private theorem mapAnnihilator
    {C : Type u1} {D : Type u2} [Category.{v1} C] [Category.{v2} D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {A : C} {n : ℕ} (h : n • 𝟙 A = 0) : n • 𝟙 (F.obj A) = 0 := by
  rw [← CategoryTheory.Functor.map_id F, ← CategoryTheory.Functor.map_nsmul F,
    h, CategoryTheory.Functor.map_zero F]

private theorem coproductAnnihilator
    {C : Type u1} [Category.{v1} C] [Preadditive C]
    {I : Type v2} (F : I → C) [HasCoproduct F] (n : ℕ)
    (h : ∀ i, n • 𝟙 (F i) = 0) : n • 𝟙 (∐ F) = 0 := by
  apply Sigma.hom_ext
  intro i
  calc
    Sigma.ι F i ≫ (n • 𝟙 (∐ F)) = n • Sigma.ι F i := by
      rw [Preadditive.comp_nsmul, CategoryTheory.Category.comp_id]
    _ = (n • 𝟙 (F i)) ≫ Sigma.ι F i := by
      rw [Preadditive.nsmul_comp, CategoryTheory.Category.id_comp]
    _ = Sigma.ι F i ≫ 0 := by rw [h i, zero_comp, comp_zero]

end WeilConjectures.EtaleUniformTorsion

/-- A sum of extensions by zero of $\mathbb Z/\ell^{\nu_i+1}$ with bounded exponents is killed by $\ell^N$ -/
theorem _root_.solution
    (X : Scheme.{u}) {I : Type v} (U : I → Scheme.{u})
    (j : ∀ i, U i ⟶ X) [hEtale : ∀ i, Etale (j i)]
    (ell N : ℕ) (nu : I → ℕ) (hBound : ∀ i, nu i + 1 ≤ N)
    [hCoproduct : HasCoproduct
      (fun i => (shriek (j i)).obj (constZN (U i) (ell ^ (nu i + 1))))] :
    ell ^ N • 𝟙 (∐ (fun i =>
      (shriek (j i)).obj (constZN (U i) (ell ^ (nu i + 1))))) = 0 := by
  apply WeilConjectures.EtaleUniformTorsion.coproductAnnihilator
  intro i
  let m := ell ^ (nu i + 1)
  letI additiveShriek : (shriek (j i)).Additive := by
    letI binaryPreservation : PreservesBinaryBiproducts (shriek (j i)) :=
      preservesBinaryBiproducts_of_preservesBinaryCoproducts (shriek (j i))
    exact CategoryTheory.Functor.additive_of_preservesBinaryBiproducts _
  have hCoefficient : m • 𝟙 (ZN.{u} m) = 0 := by
    ext x
    change (m • x).down = (0 : ULift.{u + 1} (ZMod m)).down
    exact ZModModule.char_nsmul_eq_zero m x.down
  have hConstant : m • 𝟙 (constZN (U i) m) = 0 :=
    WeilConjectures.EtaleUniformTorsion.mapAnnihilator
      (constantSheaf (Scheme.smallEtaleTopology (U i)) Ab.{u + 1}) hCoefficient
  have hFactor : m • 𝟙 ((shriek (j i)).obj (constZN (U i) m)) = 0 :=
    WeilConjectures.EtaleUniformTorsion.mapAnnihilator (shriek (j i)) hConstant
  obtain ⟨k, hMul⟩ := pow_dvd_pow ell (hBound i)
  rw [hMul, mul_comm (ell ^ (nu i + 1)) k, mul_smul, hFactor, smul_zero]
end

end
