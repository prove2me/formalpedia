-- Prove2me | Definitions.hex_d6.hex_cd.Def_Development_DiscreteGroups_GlobalIrreducibility_MassEqZeroOfNotPrimary
-- name    : Development_DiscreteGroups_GlobalIrreducibility_MassEqZeroOfNotPrimary
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:07:56.301345+00:00
-- url     : https://prove2.me/theorems/d6cde208-3d0a-4ba9-81bc-509861327afe
-- title:
--   Mass Eq Zero Of Not Primary
-- statement:
--   Definitions and structural lemmas for Mass Eq Zero Of Not Primary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/MassEqZeroOfNotPrimary.lean

import Mathlib
import Definitions.hex_98.hex_f3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL
noncomputable section
namespace DiscreteGroups.sglob.DzType.Kon
variable {F : Type} [Field F] [Finite F]
def polys (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V] : Finset F[X] := by
  classical
  haveI : Finite V := Module.finite_of_finite F
  haveI : Finite (Module.End F V) := Finite.of_injective _ DFunLike.coe_injective
  exact (Set.finite_range (fun g : Module.End F V => LinearMap.charpoly g)).toFinset.filter
    (fun P => P ∈ {P : F[X] | P.Monic ∧ P.natDegree = Module.finrank F V ∧ P.coeff 0 ≠ 0})
end DiscreteGroups.sglob.DzType.Kon


