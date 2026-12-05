-- Prove2me | Definitions.hex_5f.hex_57.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorComponentsHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKGeneratorComponentsHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:33:57.361698+00:00
-- url     : https://prove2.me/theorems/5f57c2f2-a6bf-561a-8bb8-cebb4dadc211
-- title:
--   Compactly supported cohomology of generators over components
-- statement:
--   Here `compactH j r` $=H^r(P,j_!-)$ is compactly supported cohomology on $U$, and the generator sheaves are $a_!A$ for $a:V\to U$ étale. $H^r_c$ of the generator sheaf $(\mathbb Z/N)_V$ is the coproduct over components.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d7.hex_9f.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDisjointCohomologyHeavy
import Definitions.hex_89.hex_8f.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorComponents

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactly supported cohomology of generators over components -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale.TorsionColim
open scoped AlgebraicGeometry

namespace WeilConjectures.PoincareDuality.TraceFK

variable {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] [CompactSpace P]
  [QuasiSeparatedSpace P] (r : ℕ) (V : U.Etale) [IsLocallyNoetherian V.left]

set_option backward.isDefEq.respectTransparency.types false in

/-- `H^r_c` of the generator sheaf of `V` is the coproduct over its components. -/
def isColimit_compactH_generatorComponents (N : ℕ)
    (v : ∀ c, genSheaf (generatorComponent V c) N ⟶ genSheaf V N)
    (hv : ∀ c, (v c).hom.app (op (generatorComponent V c)) (eSec (generatorComponent V c) N) =
      (genSheaf V N).obj.map (generatorComponentι V c).op (eSec V N)) :
    IsColimit (Cofan.mk ((compactH j r).obj (genSheaf V N))
      (fun c ↦ (compactH j r).map (v c))) :=
  isColimit_compactH_genDisjoint j r (generatorComponentι V) (generatorComponent_cover V)
    (generatorComponent_mono V) (generatorComponent_disjoint V) N v hv

end WeilConjectures.PoincareDuality.TraceFK


