-- Prove2me | Definitions.hex_5c.hex_5e.Def_WeilConjectures_TraceFormula_AdditivityLongExcision
-- name    : WeilConjectures_TraceFormula_AdditivityLongExcision
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:01:02.135409+00:00
-- url     : https://prove2.me/theorems/5c5e6df0-6f14-5521-af46-9a746b51b21f
-- title:
--   Boundedness of excision complexes
-- statement:
--   Instances recording that the excision short complexes of `AdditivityExcision` and `AdditivityCompactTriangle`, and the termwise images of a complex strictly $\ge n$ under pullback, restriction and extension by zero, are again strictly $\ge n$ (`isStrictlyGE_mapZ` and the instances).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f9.hex_94.Def_WeilConjectures_TraceFormula_AdditivityCompactTriangle
import Definitions.hex_79.hex_c7.Def_WeilConjectures_TraceFormula_AdditivityLongDerived

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Boundedness of excision complexes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

lemma isStrictlyGE_mapZ {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] [Abelian C₁] [Abelian C₂]
    (F : C₁ ⥤ C₂) [F.PreservesZeroMorphisms] (L : CochainComplex C₁ ℤ) (n : ℤ)
    [L.IsStrictlyGE n] :
    CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) n := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro q hq
  exact F.map_isZero (L.isZero_of_isStrictlyGE n q hq)

section LES

variable {X : Scheme.{0}} (S : ShortComplex (CochainComplex (SmallEtaleAbelianSheaf X) ℤ))
  (hS : S.ShortExact) (n : ℤ) [S.X₁.IsStrictlyGE n] [S.X₂.IsStrictlyGE n] [S.X₃.IsStrictlyGE n]

include hS

end LES

section Excision

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  (K : CochainComplex (SmallEtaleAbelianSheaf X) ℤ) (n : ℤ) [K.IsStrictlyGE n]

/-- Pullback along a closed immersion preserves zero morphisms. Registered as an instance. -/
instance instPreservesZeroMorphismsSmallEtaleAbelianSheafSmallEtalePullback : (smallEtalePullback i).PreservesZeroMorphisms :=
  have : (smallEtalePullback i).IsLeftAdjoint :=
    (smallEtalePullbackPushforwardAdjunction i).isLeftAdjoint
  inferInstance

/-- The first term of the excision complex of a complex strictly `≥ n` is strictly `≥ n`. Registered as an instance. -/
instance excisionCx_X₁_isStrictlyGE : (excisionCx i K).X₁.IsStrictlyGE n :=
  isStrictlyGE_mapZ (excE₁ i) K n

/-- The middle term of the excision complex of a complex strictly `≥ n` is strictly `≥ n`. Registered as an instance. -/
instance excisionCx_X₂_isStrictlyGE : (excisionCx i K).X₂.IsStrictlyGE n :=
  inferInstanceAs (K.IsStrictlyGE n)

/-- The third term of the excision complex of a complex strictly `≥ n` is strictly `≥ n`. Registered as an instance. -/
instance excisionCx_X₃_isStrictlyGE : (excisionCx i K).X₃.IsStrictlyGE n :=
  isStrictlyGE_mapZ (excE₃ i) K n

/-- Termwise pullback of a complex strictly `≥ n` is strictly `≥ n`. Registered as an instance. -/
instance pullback_isStrictlyGE : CochainComplex.IsStrictlyGE
    ((smallEtalePullback i).mapHomologicalComplex (ComplexShape.up ℤ) |>.obj K) n :=
  isStrictlyGE_mapZ (smallEtalePullback i) K n

end Excision

section Loc

variable {X : Scheme.{0}} (L : LocClosed X) {T₂ : Scheme.{0}} (k₂ : T₂ ⟶ L.Z)
  [IsClosedImmersion k₂] (hk : Set.range L.k ⊆ Set.range k₂)
  (K : CochainComplex (SmallEtaleAbelianSheaf L.W) ℤ) (n : ℤ) [K.IsStrictlyGE n]

/-- Extension by zero from the shrunken locally closed subscheme preserves finite limits. Registered as an instance. -/
instance shrink_extZero_pfl : PreservesFiniteLimits (L.shrink k₂).extZero := by
  have : PreservesFiniteLimits (shriek (L.shrink k₂).j) :=
    shriek_preservesFiniteLimits (L.shrink k₂).j (L.shrink k₂).k (openCompl_cover _)
  unfold LocClosed.extZero; infer_instance

/-- Extension by zero from the shrunken locally closed subscheme preserves finite colimits. Registered as an instance. -/
instance shrink_extZero_pfc : PreservesFiniteColimits (L.shrink k₂).extZero := by
  unfold LocClosed.extZero; infer_instance

/-- Restriction along `inclU` of a complex strictly `≥ n` is strictly `≥ n`. Registered as an instance. -/
instance restr_inclU_isStrictlyGE : (mapCx (restr (inclU L k₂ hk)) K).IsStrictlyGE n :=
  isStrictlyGE_mapZ _ K n

/-- First term of the localized excision complex is strictly `≥ n`. Registered as an instance. -/
instance excisionCxLoc_X₁_isStrictlyGE : (excisionCxLoc L k₂ hk K).X₁.IsStrictlyGE n :=
  isStrictlyGE_mapZ (L.shrink k₂).extZero _ n

/-- Middle term of the localized excision complex is strictly `≥ n`. Registered as an instance. -/
instance excisionCxLoc_X₂_isStrictlyGE : (excisionCxLoc L k₂ hk K).X₂.IsStrictlyGE n :=
  isStrictlyGE_mapZ L.extZero K n

/-- Third term of the localized excision complex is strictly `≥ n`. Registered as an instance. -/
instance excisionCxLoc_X₃_isStrictlyGE : (excisionCxLoc L k₂ hk K).X₃.IsStrictlyGE n :=
  isStrictlyGE_mapZ (extZeroMinus L k₂) K n

end Loc

end WeilConjectures.TraceFormula.Additivity


