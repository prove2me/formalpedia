-- Prove2me | Definitions.hex_c8.hex_a8.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_HasStrictFDerivAtCay
-- name    : Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_HasStrictFDerivAtCay
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T20:09:39.75995+00:00
-- url     : https://prove2.me/theorems/c8a84c90-49aa-5035-9562-d98798a14b0e
-- title:
--   Has Strict FDeriv At Cay
-- statement:
--   Definitions and structural lemmas for Has Strict FDeriv At Cay, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/HasStrictFDerivAtCay.lean

import Definitions.hex_88.hex_8d.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
namespace Formalism.IndefR.Tow.SobPf
namespace Chart
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
def cay (g : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := (1 + 1) * Ring.inverse (g + 1) * (g - 1)
end Chart
end Formalism.IndefR.Tow.SobPf
end


