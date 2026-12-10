-- Prove2me | Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatAdXMulLev
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatAdXMulLev
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T16:58:00.20369+00:00
-- url     : https://prove2.me/theorems/afe7c959-72d4-5729-9820-2f0f1f947107
-- title:
--   Lat Ad XMul Lev
-- statement:
--   Definitions and structural lemmas for Lat Ad XMul Lev, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatAdXMulLev.lean

import Mathlib
import Definitions.hex_d4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemLatBack
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.TwU
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.TwU


