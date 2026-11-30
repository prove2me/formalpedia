-- Prove2me | Definitions.hex_24.hex_37.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SelfDualLatticeIsSelfDual
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SelfDualLatticeIsSelfDual
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:34:53.897893+00:00
-- url     : https://prove2.me/theorems/243763be-31b9-5798-b444-c5d207d940b3
-- title:
--   Self Dual Lattice Is Self Dual
-- statement:
--   Definitions and structural lemmas for Self Dual Lattice Is Self Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SelfDualLatticeIsSelfDual.lean

import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField
namespace Formalism.IndefR.Fin.SelfDualLatticeFinitePlaces
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def crd (V : HSp D) : (Fin V.rank → D.host.E) ≃ₗ[D.host.E] V.V := V.frame.equivFun.symm
def l0s (V : HSp D) : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E) :=
  V.L0.comap ((crd V).toLinearMap.restrictScalars (𝓞 D.host.E))
end Formalism.IndefR.Fin.SelfDualLatticeFinitePlaces


