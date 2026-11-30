-- Prove2me | Definitions.hex_c3.hex_71.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SemiCharImg
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SemiCharImg
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T06:14:21.68412+00:00
-- url     : https://prove2.me/theorems/c3717d61-7a2d-40c0-aaaa-4b6f0eb3800e
-- title:
--   Semi Char Img
-- statement:
--   Definitions and structural lemmas for Semi Char Img, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SemiCharImg.lean

import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
namespace Formalism.L2.PairingIndexBounds.Eq
open Formalism.L2.Th1.H
section
variable {V : Type} [AddCommGroup V] [Module ℂ V] (H : Sesq V) (α : V → ℂ) (δ : V ≃ₗ[ℂ] V)
end
end Formalism.L2.PairingIndexBounds.Eq


