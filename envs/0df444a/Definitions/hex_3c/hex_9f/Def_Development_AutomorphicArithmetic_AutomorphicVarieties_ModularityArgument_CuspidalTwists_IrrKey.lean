-- Prove2me | Definitions.hex_3c.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_IrrKey
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_IrrKey
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:11:04.900249+00:00
-- url     : https://prove2.me/theorems/3c9f1f91-8c36-522f-9eed-59009b30d7fc
-- title:
--   Irr Key
-- statement:
--   Definitions and structural lemmas for Irr Key, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/IrrKey.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace UpperTheory.V.Cu.IrrKey
variable {K : Type} [Field K]
def tn (g t : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 4) (Fin 4) K :=
  !![g 0 0 * t 0 0, g 0 0 * t 0 1, -(g 0 1 * t 0 1), g 0 1 * t 0 0;
    g 0 0 * t 1 0, g 0 0 * t 1 1, -(g 0 1 * t 1 1), g 0 1 * t 1 0;
    -(g 1 0 * t 1 0), -(g 1 0 * t 1 1), g 1 1 * t 1 1, -(g 1 1 * t 1 0);
    g 1 0 * t 0 0, g 1 0 * t 0 1, -(g 1 1 * t 0 1), g 1 1 * t 0 0]
def Pm : Matrix (Fin 4) (Fin 2) K := !![1, 0; 1, 0; 0, -1; 0, 1]
def Mm : Matrix (Fin 4) (Fin 2) K := !![1, 0; -1, 0; 0, 1; 0, 1]
def Qp : Matrix (Fin 2) (Fin 4) K := !![(2 : K)⁻¹, (2 : K)⁻¹, 0, 0; 0, 0, -(2 : K)⁻¹, (2 : K)⁻¹]
def Qm : Matrix (Fin 2) (Fin 4) K := !![(2 : K)⁻¹, -(2 : K)⁻¹, 0, 0; 0, 0, (2 : K)⁻¹, (2 : K)⁻¹]
end UpperTheory.V.Cu.IrrKey
end


