-- Prove2me | Definitions.hex_de.hex_c1.Def_WeilConjectures_TraceFormula_AdditivityLinkTheta
-- name    : WeilConjectures_TraceFormula_AdditivityLinkTheta
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:10:03.381078+00:00
-- url     : https://prove2.me/theorems/dec1847d-93ea-55c0-8bea-0547080e295c
-- title:
--   Comparison maps between derived functors along an exact functor
-- statement:
--   Given abelian categories $C,C',D$, an exact functor $P:C\to C'$, additive functors $F:C\to D$, $F':C'\to D$ and a natural transformation $\gamma:F\to F'\circ P$, `gammaPlus L` is the map of bounded-below complexes $F(L)\to F'(P(L))$ induced by $\gamma$. The file also builds from $\gamma$ the comparison of right derived functors on bounded-below derived categories (`gammaP`) and, for $F'\circ P\cong F$ with $P$ preserving injectives, its inverse comparison; these are used by the solutions of the nodes `gammaP_app_quotient` and `pullQIso_eq_mapPlusQIso`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections
import Definitions.hex_5c.hex_5e.Def_WeilConjectures_TraceFormula_AdditivityLongExcision
import Definitions.hex_1d.hex_11.Def_WeilConjectures_TraceFormula_AdditivityNaturalPull

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Comparison maps between derived functors along an exact functor -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.TraceFormula.Proj

section Rho

variable {C C' D : Type*} [Category* C] [Category* C'] [Category* D] [Abelian C] [Abelian C']
  [Abelian D] [HasDerivedCategory C] [HasDerivedCategory C'] [HasDerivedCategory D]
  (P : C ⥤ C') [P.Additive] {F : C ⥤ D} {F' : C' ⥤ D} [F.Additive] [F'.Additive]
  (γ : F ⟶ P ⋙ F')

/-- The morphism of bounded-below complexes `F(L) ⟶ F'(P(L))` induced by `γ : F ⟶ P ⋙ F'`. -/
abbrev gammaPlus (L : CochainComplex.Plus C) :
    F.mapCochainComplexPlus.obj L ⟶ F'.mapCochainComplexPlus.obj (P.mapCochainComplexPlus.obj L) :=
  ObjectProperty.homMk ((gammaCx P γ).app L.obj)

end Rho

section RhoCx

variable {C C' D : Type*} [Category* C] [Category* C'] [Category* D] [Abelian C] [Abelian C']
  [Abelian D] [HasDerivedCategory C] [HasDerivedCategory C'] [HasDerivedCategory D]
  (P : C ⥤ C') [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]

variable [EnoughInjectives C] [EnoughInjectives C'] {F : C ⥤ D} {F' : C' ⥤ D} [F.Additive]
  [F'.Additive] (γ : F ⟶ P ⋙ F')

end RhoCx

section CompIso

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D] [Abelian C₁] [Abelian C₂]
  [Abelian D] [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory D]
  [EnoughInjectives C₁] [EnoughInjectives C₂]
  (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (Γ₂ : C₂ ⥤ D) [Γ₂.Additive] (Γ₁ : C₁ ⥤ D) [Γ₁.Additive]
  (e : F ⋙ Γ₂ ≅ Γ₁) (hF : ∀ I : C₁, Injective I → Injective (F.obj I))

end CompIso

end WeilConjectures.TraceFormula.Additivity


