-- Prove2me | Definitions.hex_64.hex_5d.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorComponentTransitionHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKGeneratorComponentTransitionHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:39:46.367189+00:00
-- url     : https://prove2.me/theorems/645d5919-5eb2-5713-a6be-28f0b4aa4f2d
-- title:
--   Compactly supported cohomology splits over components
-- statement:
--   Here `compactH j r` $=H^r(P,j_!-)$ is compactly supported cohomology on $U$, and the generator sheaves are $a_!A$ for $a:V\to U$ étale. $H^r_c$ of the generator sheaf of $V$ is the coproduct over the connected components.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5f.hex_57.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorComponentsHeavy
import Definitions.hex_a3.hex_44.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorComponentTransition

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactly supported cohomology splits over components -/

open private WeilConjectures.PoincareDuality.TraceFK.componentInclusion WeilConjectures.PoincareDuality.TraceFK.componentInclusion_etale WeilConjectures.PoincareDuality.TraceFK.generatorEtale_locallyNoetherian from Definitions.hex_a3.hex_44.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorComponentTransition

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.PoincareDuality.TraceFK
open private componentInclusion componentInclusion_etale generatorEtale_locallyNoetherian from Definitions.hex_a3.hex_44.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorComponentTransition

variable {U V : Scheme.{0}} (a : V ⟶ U) [Etale a] [IsLocallyNoetherian V]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- `H^r_c` of the generator sheaf of `V` is the coproduct over its components. -/
def isColimit_compactH_nativeComponents {P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    [CompactSpace P] [QuasiSeparatedSpace P] (r N : ℕ) :
    IsColimit (Cofan.mk ((compactH j r).obj (genSheaf (Scheme.Etale.mk a) N))
      (fun c ↦ (compactH j r).map (generatorComponentTransition a N c))) :=
  isColimit_compactH_generatorComponents j r (Scheme.Etale.mk a) N
    (generatorComponentTransition a N) (fun c ↦ genTransition_eSec a (componentInclusion a c) N)

end WeilConjectures.PoincareDuality.TraceFK


