-- Prove2me | Definitions.hex_29.hex_8b.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsNatSmulSingle
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsNatSmulSingle
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:10:57.64776+00:00
-- url     : https://prove2.me/theorems/298b6f48-d2b0-5e7f-ae74-45e7cf0a4ed5
-- title:
--   Exists Nat Smul Single
-- statement:
--   Definitions and structural lemmas for Exists Nat Smul Single, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsNatSmulSingle.lean

import Definitions.hex_2f.hex_60.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PairingRankOneMemInverseDifferent
import Definitions.hex_89.hex_b6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsNatSmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
namespace Formalism.IndefR.Fin.PDA
open Formalism.IndefR.Fin Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def repV (S : HSp D) (w : Fin S.rank → D.host.E) : Fin S.rank → D.host.E :=
  fun k => star ((w ᵥ* S.gram⁻¹) k)
end Formalism.IndefR.Fin.PDA
end


