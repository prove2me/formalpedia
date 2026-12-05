-- Prove2me | Definitions.hex_87.hex_6d.Def_WeilConjectures_TraceFormula_AdditivityRestLoc
-- name    : WeilConjectures_TraceFormula_AdditivityRestLoc
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:34:01.826253+00:00
-- url     : https://prove2.me/theorems/876d5455-135d-588e-aa6f-a7350ae24691
-- title:
--   Restriction of extensions by zero to a smaller locally closed subscheme
-- statement:
--   - `pullbackEquivOfIso`, `shriekIsoOfIso`: an isomorphism of schemes $e:A\cong B$ gives an equivalence of categories of étale sheaves, and $e_!\cong (e^{-1})^*$; `shriekEqIso`: $j_!$ along equal maps.
--   - For a locally closed $L$ and a closed $k_2:T_2\to Z$: `LocClosed.minus` is the locally closed $(T_2)\setminus T$, with `minusIso` identifying its open part with $W\times_ZT_2$ and `rMinus'` the map to $W$.
--   - Instances: extension by zero from `L.minus k₂` is additive and exact, `jMinus` is an étale open immersion, and termwise pullbacks preserve strict lower bounds.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a3.hex_e1.Def_WeilConjectures_TraceFormula_AdditivityLinkBase

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction of extensions by zero to a smaller locally closed subscheme -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

section Iso

variable {A B : Scheme.{0}} (e : A ≅ B)

/-- The equivalence of categories of étale sheaves induced by an isomorphism of schemes. -/
def pullbackEquivOfIso : SmallEtaleAbelianSheaf A ≌ SmallEtaleAbelianSheaf B :=
  CategoryTheory.Equivalence.mk (smallEtalePullback e.inv) (smallEtalePullback e.hom)
    ((smallEtalePullbackId A).symm ≪≫ pullbackCongr e.hom_inv_id.symm ≪≫
      smallEtalePullbackComp e.hom e.inv)
    ((smallEtalePullbackComp e.inv e.hom).symm ≪≫ pullbackCongr e.inv_hom_id ≪≫
      smallEtalePullbackId B)

/-- For an isomorphism `e`, extension by zero along `e.hom` is pullback along `e.inv`. -/
def shriekIsoOfIso : shriek e.hom ≅ smallEtalePullback e.inv :=
  (shriekAdj e.hom).leftAdjointUniq
    ((pullbackEquivOfIso e).toAdjunction.ofNatIsoRight (restrIsoPullback e.hom).symm)

end Iso

/-- Extension by zero along equal étale maps. -/
def shriekEqIso {U X : Scheme.{0}} {j j' : U ⟶ X} [Etale j] [Etale j'] (h : j = j') :
    shriek j ≅ shriek j' := by
  subst h
  exact Iso.refl _

/-- Pullback preserves zero morphisms. Registered as an instance. -/
instance pullback_preservesZero {A B : Scheme.{0}} (f : A ⟶ B) :
    (smallEtalePullback f).PreservesZeroMorphisms :=
  have : (smallEtalePullback f).IsLeftAdjoint :=
    (smallEtalePullbackPushforwardAdjunction f).isLeftAdjoint
  inferInstance

variable {X : Scheme.{0}} (L : LocClosed X) {T₂ : Scheme.{0}} (k₂ : T₂ ⟶ L.Z)
  [IsClosedImmersion k₂]

/-- The locally closed subscheme `T₂ \ T` of `X`, for a closed `T₂ ⊆ Z`. -/
abbrev LocClosed.minus : LocClosed X where
  iZ := k₂ ≫ L.iZ
  k := pullback.snd L.k k₂

/-- Extension by zero from `L.minus k₂` is additive. Registered as an instance. -/
instance minus_extZero_additive : (L.minus k₂).extZero.Additive := by
  unfold LocClosed.extZero; infer_instance

/-- Extension by zero from `L.minus k₂` preserves finite limits. Registered as an instance. -/
instance minus_extZero_pfl : PreservesFiniteLimits (L.minus k₂).extZero := by
  have : PreservesFiniteLimits (shriek (L.minus k₂).j) :=
    shriek_preservesFiniteLimits (L.minus k₂).j (L.minus k₂).k (openCompl_cover _)
  unfold LocClosed.extZero; infer_instance

/-- Extension by zero from `L.minus k₂` preserves finite colimits. Registered as an instance. -/
instance minus_extZero_pfc : PreservesFiniteColimits (L.minus k₂).extZero := by
  unfold LocClosed.extZero; infer_instance

/-- `jMinus` is an open immersion. Registered as an instance. -/
instance jMinus_isOpenImmersion : IsOpenImmersion (jMinus L k₂) :=
  inferInstanceAs (IsOpenImmersion (pullback.snd L.j k₂))

/-- `jMinus` is étale. Registered as an instance. -/
instance jMinus_etale : Etale (jMinus L k₂) := inferInstance

lemma range_minus_j : Set.range (L.minus k₂).j = Set.range (jMinus L k₂) := by
  change Set.range (openCompl (pullback.snd L.k k₂)).ι = Set.range (pullback.snd L.j k₂)
  rw [Scheme.Opens.range_ι, Scheme.Pullback.range_snd, Scheme.Opens.range_ι]
  ext x
  simp only [openCompl, Scheme.Pullback.range_snd, SetLike.mem_coe, Set.mem_preimage]
  exact Iff.rfl

/-- The open part of `L.minus k₂` is `W ×_Z T₂`. -/
def minusIso : (L.minus k₂).W ≅ pullback L.j k₂ :=
  IsOpenImmersion.isoOfRangeEq (L.minus k₂).j (jMinus L k₂) (range_minus_j L k₂)

/-- The map from the open part of `L.minus k₂` to `W`. -/
abbrev rMinus' : (L.minus k₂).W ⟶ L.W := (minusIso L k₂).hom ≫ rMinus L k₂

variable (hk : Set.range L.k ⊆ Set.range k₂)
  (K : CochainComplex (SmallEtaleAbelianSheaf L.W) ℤ) (n : ℤ) [K.IsStrictlyGE n]

/-- Pullback along `rMinus'` preserves strict lower bounds. Registered as an instance. -/
instance rMinus'_isStrictlyGE :
    (mapCx (smallEtalePullback (rMinus' L k₂)) K).IsStrictlyGE n :=
  isStrictlyGE_mapZ _ K n

end WeilConjectures.TraceFormula.Additivity


