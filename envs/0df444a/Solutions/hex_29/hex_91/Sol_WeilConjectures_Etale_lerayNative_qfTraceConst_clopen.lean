-- Prove2me | solution 1 for WeilConjectures.Etale.lerayNative_qfTraceConst_clopen
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T07:59:41.141679+00:00
-- url     : https://prove2.me/submissions/8f7cd847-e841-4370-beb4-3b37cf48f2e5

import Mathlib
import Definitions.hex_5a.hex_f7.Def_WeilConjectures_Etale_QfTraceLevelZeroHeavy
import Theorems.hex_b9.hex_f5.Thm_WeilConjectures_Etale_finiteFlatTrace_const_comp_clopen
import Theorems.hex_74.hex_39.Thm_WeilConjectures_Etale_lerayNativeLevelsNatIso_clopen_degreeZero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayNative_qfTraceConst_clopen`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local notation "PF" => smallEtalePushforward

private theorem zn_v (ℓ : ℕ) [Fact ℓ.Prime] {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    [IsClosedImmersion j] (p : P ⟶ Y) [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] (n : ℕ)
    (hn : n = 0) (ν : ℕ) :
    qfTraceLevelZero ℓ j p n hn ν =
      (openFiniteModelZeroIso j p n hn).hom.app ((CurveTr.Dsh ℓ U).obj ν) ≫
        (PF (j ≫ p)).map (constIso (j ≫ p) ((CurveTr.Lseq ℓ).obj ν)).inv ≫
        (finiteFlatTrace (j ≫ p)).hom.app (const Y ((CurveTr.Lseq ℓ).obj ν)) := rfl

private theorem zn_nat {Y Q T : Scheme.{0}} (k : Y ⟶ Q) [IsOpenImmersion k] [IsClosedImmersion k] (q : Q ⟶ T)
    [IsFinite q] {A B : SmallEtaleAbelianSheaf Y} (g : A ⟶ B) :
    (RfShriek.higher k q (2 * 0)).map g ≫ (openFiniteModelZeroIso k q (2 * 0) rfl).hom.app B =
    (openFiniteModelZeroIso k q (2 * 0) rfl).hom.app A ≫ (PF (k ≫ q)).map g :=
  (openFiniteModelZeroIso k q (2 * 0) rfl).hom.naturality g

private theorem zn_chase {𝒞 : Type*} [Category* 𝒞] {A B C C' D D' Z A' : 𝒞}
    {E : A ⟶ B} {Ro : B ⟶ C} {Rg : C ⟶ D} {y : C ⟶ C'} {z : D ⟶ D'} {w : C' ⟶ D'} {s : D' ⟶ Z}
    {o' : A ⟶ A'} {q : A' ⟶ C'} {t : A' ⟶ Z}
    (H1 : E ≫ Ro ≫ y = o' ≫ q) (H2 : Rg ≫ z = y ≫ w) (H3 : q ≫ w ≫ s = t) :
    E ≫ Ro ≫ Rg ≫ z ≫ s = o' ≫ t := by
  rw [reassoc_of% H2, reassoc_of% H1, H3]

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency.types false in

/-- (Var 3) in degree zero for finite models with open and closed sections -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {X' X T P Q M : Scheme.{0}} (w : T ⟶ Spec (.of K))
    (j : X' ⟶ P) [IsOpenImmersion j] [IsClosedImmersion j] (p : P ⟶ T) [IsFinite p]
    (k : X ⟶ Q) [IsOpenImmersion k] [IsClosedImmersion k] (q : Q ⟶ T) [IsFinite q]
    (i : X' ⟶ M) [IsOpenImmersion i] [IsClosedImmersion i] (r : M ⟶ X) [IsFinite r]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] [Flat (k ≫ q)] [LocallyOfFinitePresentation (k ≫ q)]
    [Flat (i ≫ r)] [LocallyOfFinitePresentation (i ≫ r)]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X'] [IsLocallyNoetherian T] [IsLocallyNoetherian X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (hrk : LocallyProjective K (r ≫ k)) (hp₀ : LocallyProjective K ((r ≫ k) ≫ q))
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q)
    (hd : ∀ s : T, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ (0 : ℕ))
    (he : ∀ y : X, topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ (0 : ℕ))
    (hY : IsUnit (ℓ : Γ(X, ⊤))) (hS : IsUnit (ℓ : Γ(T, ⊤)))
    [∀ x, ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ X' ⋙ DerivedCategory.Plus.singleFunctor _ 0).obj x)).IsLE
      ((2 * 0 : ℕ) : ℤ)] (ν : ℕ) :
    (lerayNativeLevelsNatIso w j p k q i r hp hq hr h 0 0 ℓ hd he hY hS).hom.app ν ≫
      (RfShriek.higher k q (2 * 0)).map
        (qfTraceLevelZero ℓ i r (2 * 0) rfl ν) ≫
      qfTraceLevelZero ℓ k q (2 * 0) rfl ν =
    qfTraceLevelZero ℓ j p (2 * (0 + 0)) rfl ν := by
  rw [zn_v ℓ i r (2 * 0) rfl ν, zn_v ℓ k q (2 * 0) rfl ν, zn_v ℓ j p (2 * (0 + 0)) rfl ν,
    Functor.map_comp (RfShriek.higher k q (2 * 0))]
  simp only [Category.assoc]
  exact zn_chase (lerayNativeLevelsNatIso_clopen_degreeZero w j p k q i r hp hq hr hrk hp₀ h ℓ hd he hY hS ν)
    (zn_nat k q (A := (PF (i ≫ r)).obj ((CurveTr.Dsh ℓ X').obj ν)) (B := (CurveTr.Dsh ℓ X).obj ν)
      ((PF (i ≫ r)).map (constIso (i ≫ r) ((CurveTr.Lseq ℓ).obj ν)).inv ≫
        (finiteFlatTrace (i ≫ r)).hom.app (const X ((CurveTr.Lseq ℓ).obj ν))))
    (finiteFlatTrace_const_comp_clopen ℓ j p k q i r h ν)

end WeilConjectures.Etale
end

end
