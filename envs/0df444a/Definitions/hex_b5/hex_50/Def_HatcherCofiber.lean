-- Prove2me | Definitions.hex_b5.hex_50.Def_HatcherCofiber
-- name    : HatcherCofiber
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-13T14:40:19.356978+00:00
-- url     : https://prove2.me/theorems/b550b653-b61d-58f7-b7b4-684deb8acfb2
-- title:
--   Bundled homotopy cofiber (mapping cone) of a CW map
-- statement:
--   A **homotopy cofiber** (mapping cone) of a continuous map $f:X\to Y$ is the space $C_f = Y\cup_f \mathrm{Cone}(X)$ obtained by gluing the cone on $X$ to $Y$ along $f$. It comes with a cone inclusion $i:Y\to C_f$, and the composite $i\circ f$ is nullhomotopic (the cone point kills $f$).
--
--   In this formalization the cofiber is packaged as a bundled structure `Hatcher.Cofiber` carrying its own `TopologicalSpace`, `T2Space`, and CW-complex instances, together with the cone-inclusion datum `IsHomotopyCofiber`. This is the interface along which the general Whitehead theorem is reduced to the already-proved contractible case: an open child produces a weakly contractible CW cofiber from the bijectivity of $f_*$, `SP4Mission.whitehead_contractible` turns weak contractibility into contractibility, and a second open child turns a contractible cofiber into a homotopy equivalence.
--
--   **Formalization Note** Mathlib 4.33 has `MappingCone` only in the algebraic homological categories; the topological mapping cone and the homotopy-group long exact sequence are not available. Hence the cofiber is recorded abstractly: `IsHomotopyCofiber` asks for a cone inclusion $i$ with $i\circ f$ nullhomotopic, and the full mapping-cone universal property is left to the two open children. The structure is a pure definition (no axioms), so it can be imported by the final solution without triggering an `axioms` violation.
-- source:
--   A. Hatcher, Algebraic Topology, Cambridge University Press (2002), Theorem 4.19 (Whitehead theorem), p. 353–356; see also §4.1 (weak homotopy equivalence) and §4.2 (cellular approximation / mapping cones).

import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.CWComplex.Classical.Basic
import Definitions.hex_a0.hex_0b.Def_Hatcher_HomotopyGroupMap
import Definitions.hex_67.hex_1d.Def_SP4WeakHomotopy

/-!
# Homotopy cofiber of a CW map (Hatcher, Algebraic Topology, §4.1 / §4.2)

This file bundles the data of a **homotopy cofiber** (mapping cone) of a continuous
map `f : X → Y` as a structure that carries its own topological / CW instances.
It is the interface along which the general Whitehead theorem is reduced to the
contractible case `SP4Mission.whitehead_contractible`:

  * `cofiber_of_bijective` (open child): `f_*` bijective on all homotopy groups
    produces a CW model `c` of the homotopy cofiber of `f` that is weakly contractible;
  * `SP4Mission.whitehead_contractible` (already proved) turns that weak
    contractibility into plain contractibility;
  * `homotopyEquiv_of_cofiber_contractible` (open child): a contractible cofiber
    model makes `f` a homotopy equivalence.

Only the structure of the argument is formalized here. The hard geometric input
— that a homotopy cofiber exists, is a CW complex, and has the exact homotopy type
forced by the long exact sequence — is exactly what the two open children assert.

## Formalization note

Mathlib 4.33 has `MappingCone` only in the *algebraic* homological categories; the
topological mapping cone / homotopy cofiber and the homotopy-group long exact
sequence are not available. Consequently the cofiber is packaged abstractly: a
`Cofiber` is a type `space` with a CW structure together with a cone inclusion
`i : Y → space` along which `f` becomes nullhomotopic (`IsHomotopyCofiber`). The
full mapping-cone universal property is the content of the open children.
-/

set_option autoImplicit false

open scoped ContinuousMap

namespace Hatcher

universe u v

/-- A witness that `Z` models the homotopy cofiber of `f : X → Y`: there is a
cone inclusion `i : Y → Z` (the inclusion of the target into the cone) such that
the composite `i ∘ f` is nullhomotopic — the cone on `X` kills `f`.

This records the necessary homotopy-coherent shadow of the mapping cone
`Z ≃ Y ∪_f Cone(X)`. The full universal property (that maps out of `Z` are maps
out of `Y` together with a nullhomotopy on `X`) is part of the open geometric
input. -/
def IsHomotopyCofiber {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X]
    (f : C(X, Y)) (Z : Type (max u v)) [TopologicalSpace Z] : Prop :=
  ∃ i : C(Y, Z),
    (i.comp f).Homotopic
      (ContinuousMap.const X (i (f (Classical.choice (inferInstance : Nonempty X)))))

/-- A bundled CW model of the homotopy cofiber of `f`. The topological and CW
instances travel with the data so that `SP4Mission.whitehead_contractible` can
be applied to `c.space` without any extra construction in the reduction. -/
structure Cofiber (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [Nonempty X] (f : C(X, Y)) : Type (max (u + 1) (v + 1)) where
  space : Type (max u v)
  instTop : TopologicalSpace space
  instT2 : @T2Space space instTop
  instCW : @Topology.CWComplex space instTop (Set.univ : Set space)
  isCofiber : @IsHomotopyCofiber X Y _ _ _ f space instTop

end Hatcher


