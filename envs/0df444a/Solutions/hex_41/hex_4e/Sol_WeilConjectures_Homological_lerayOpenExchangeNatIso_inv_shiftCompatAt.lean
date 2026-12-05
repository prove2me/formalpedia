-- Prove2me | solution 1 for WeilConjectures.Homological.lerayOpenExchangeNatIso_inv_shiftCompatAt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T15:57:24.79715+00:00
-- url     : https://prove2.me/submissions/630c74ee-6faa-4326-bb8e-2076ea36d705

import Mathlib
import Definitions.hex_1c.hex_da.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveCompositionNat
import Theorems.hex_cd.hex_4c.Thm_WeilConjectures_Etale_OpenProperExchange_openProperExchange_eq_lerayOpenExchange
import Theorems.hex_51.hex_60.Thm_WeilConjectures_Homological_ShiftStep_id_comp_eq
import Theorems.hex_8f.hex_ab.Thm_WeilConjectures_Homological_openProperExchange_app
import Theorems.hex_f2.hex_3b.Thm_WeilConjectures_Homological_openProperExchange_inv_compatAt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.lerayOpenExchangeNatIso_inv_shiftCompatAt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus rfShift)
open WeilConjectures.PoincareDuality.TraceFK (lerayOpenExchangeNatIso LerayLevelDiagram)

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayCompNat

private theorem shd8_inv_eq {C : Type*} [Category* C] {A B : C} (f : A ⟶ B) (h : IsIso f) (e : A ≅ B)
    (hf : f = e.hom) : inv (I := h) f = e.inv := by
  subst hf
  exact IsIso.inv_eq_of_hom_inv_id e.hom_inv_id

private theorem shd8_compatAt_inv {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ]
    {Φ Ψ : 𝒞 ⥤ 𝒟} {σ : ShiftStep Φ} {σ' : ShiftStep Ψ} {K : 𝒞}
    {f1 : Ψ.obj (K⟦(1 : ℤ)⟧) ⟶ Φ.obj (K⟦(1 : ℤ)⟧)} {f0 : Ψ.obj K ⟶ Φ.obj K} (h1 : IsIso f1) (h0 : IsIso f0)
    (e1 : Ψ.obj (K⟦(1 : ℤ)⟧) ≅ Φ.obj (K⟦(1 : ℤ)⟧)) (e0 : Ψ.obj K ≅ Φ.obj K) (hf1 : f1 = e1.hom)
    (hf0 : f0 = e0.hom) (h : ShiftStep.CompatAt σ σ' K (inv (I := h1) f1) (inv (I := h0) f0)) :
    ShiftStep.CompatAt σ σ' K e1.inv e0.inv := by
  rw [shd8_inv_eq f1 h1 e1 hf1, shd8_inv_eq f0 h0 e0 hf0] at h
  exact h

/-- The inverse open exchange is compatible with the shift step at each object -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {U P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP]
    (r : P ⟶ V) (g : X ⟶ Y) [IsProper g] (hg : LocallyProjective K g) (jV : V ⟶ Y) [IsOpenImmersion jV]
    (H : IsPullback jP r g jV) (j : U ⟶ P) [IsOpenImmersion j] {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) (hE : LerayLevelDiagram E)
    (hE1 : LerayLevelDiagram (E ⋙ shiftFunctor _ (1 : ℤ))) (x : D) :
    ShiftStep.CompatAt (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek (j ≫ jP)))) (rfShift (smallEtalePushforward g))) (ShiftStep.comp (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek j))) (rfShift (smallEtalePushforward r))) (ShiftStep.ofCommShift (pullPlus (shriek jV)))) (E.obj x)
      ((lerayOpenExchangeNatIso jP r g hg jV H j (E ⋙ shiftFunctor _ (1 : ℤ)) hE1).inv.app x)
      ((lerayOpenExchangeNatIso jP r g hg jV H j E hE).inv.app x) := by
  let Kx := E.obj x
  let d := WeilConjectures.Etale.OpenProperExchange.openProperExchange jP r g jV H j
    (𝟭 (DerivedCategory.Plus (SmallEtaleAbelianSheaf U)))
  let b := lerayOpenExchangeNatIso jP r g hg jV H j E hE
  let b1 := lerayOpenExchangeNatIso jP r g hg jV H j (E ⋙ shiftFunctor _ (1 : ℤ)) hE1
  have e0 : d.app Kx = b.hom.app x :=
    (openProperExchange_app jP r g jV H j E x).symm.trans (congrArg (fun τ ↦ τ.app x)
      (WeilConjectures.Etale.OpenProperExchange.openProperExchange_eq_lerayOpenExchange jP r g hg jV H j E hE))
  have e1 : d.app (Kx⟦(1 : ℤ)⟧) = b1.hom.app x :=
    (openProperExchange_app jP r g jV H j (E ⋙ shiftFunctor _ (1 : ℤ)) x).symm.trans
      (congrArg (fun τ ↦ τ.app x)
        (WeilConjectures.Etale.OpenProperExchange.openProperExchange_eq_lerayOpenExchange jP r g hg jV H j
          (E ⋙ shiftFunctor _ (1 : ℤ)) hE1))
  have h0 : IsIso (d.app Kx) := by rw [e0]; infer_instance
  have h1 : IsIso (d.app (Kx⟦(1 : ℤ)⟧)) := by rw [e1]; infer_instance
  have p := shd8_compatAt_inv h1 h0 (b1.app x) (b.app x) e1 e0
    (openProperExchange_inv_compatAt jP r g jV H j Kx h0 h1)
  rw [ShiftStep.id_comp_eq, ShiftStep.id_comp_eq] at p
  exact p

end WeilConjectures.Homological
end

end
