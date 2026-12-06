-- Prove2me | Definitions.hex_71.hex_8c.Def_WeilConjectures_CurveTrace_PerfectInjectivePullbackCocycle
-- name    : WeilConjectures_CurveTrace_PerfectInjectivePullbackCocycle
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-05T15:41:25.585563+00:00
-- url     : https://prove2.me/theorems/718c5718-6439-54f8-9afe-ddfd32c60125
-- title:
--   The Hom pullback of a cocycle, computing the Ext pullback
-- statement:
--   Let $f:X\to Y$ be an isomorphism of schemes and $A$ an abelian sheaf on the small étale site of $Y$, with its chosen injective resolution $I^\bullet(A)$. A degree $q$ cocycle $x$ from the constant sheaf $\mathbb Z_Y$ to $I^\bullet(A)$ is sent to a degree $q$ cocycle from $\mathbb Z_X$ to $I^\bullet(f^*A)$: the étale pullback $f^*x$, a cocycle with values in $f^*I^\bullet(A)$ (an injective resolution of $f^*A$, as $f$ is an isomorphism), postcomposed with the comparison map $f^*I^\bullet(A)\to I^\bullet(f^*A)$ lifting the identity of $f^*A$. On cohomology this computes the pullback of Ext classes.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_d9.hex_b8.Def_WeilConjectures_CurveTrace_InjectiveCoefficientMaps
import Definitions.hex_cf.hex_59.Def_WeilConjectures_CurveTrace_InjectiveFunctorResolution
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
import Definitions.hex_ac.hex_b7.Def_WeilConjectures_CurveTrace_PerfectEtalePullbackExtCocycle
import Definitions.hex_6b.hex_9a.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyAcyclic
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Hom pullback of a cocycle, computing the Ext pullback -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open CochainComplex HomComplex WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] pullbackCocyclePreservesInjectives WeilConjectures.Etale.hasDerivedCategorySmallEtale

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (A : SmallEtaleAbelianSheaf Y)
  (q : ℕ) (x : Cocycle ((singleFunctor (SmallEtaleAbelianSheaf Y) 0).obj (integralSheaf Y))
    (CompactSupportModel.resolution A).cochainComplex q)

/-- The pullback along an isomorphism `f : X ⟶ Y` of a degree `q` cocycle from the constant sheaf `ℤ` to the injective resolution of `A`: the étale pullback of the cocycle, postcomposed with the comparison map to the injective resolution of the pulled-back sheaf. -/
def injectiveHomPullbackCocycle :
    Cocycle ((singleFunctor (SmallEtaleAbelianSheaf X) 0).obj (integralSheaf X))
      (CompactSupportModel.resolution ((smallEtalePullback f).obj A)).cochainComplex q :=
  (etalePullbackResolutionCocycle f A q x).postcomp
    (injectiveCoefficientHom
      (exactMappedInjectiveResolution (smallEtalePullback f) (CompactSupportModel.resolution A))
      (CompactSupportModel.resolution ((smallEtalePullback f).obj A)) (𝟙 _)).hom'

end WeilConjectures.CurveTrace.Godement


