-- Prove2me | Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InsP
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InsP
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:35:54.385831+00:00
-- url     : https://prove2.me/theorems/adcb9a6e-afe6-5f8d-a988-b29478b28c30
-- title:
--   Ins P
-- statement:
--   Definitions and structural lemmas for Ins P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InsP.lean

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace GlobalTheory.EvZeroStd
def insP (k : Type) [Field k] (b a' : ℕ) : Matrix (Fin (b + 2 + a')) (Fin (b + a')) k :=
  Matrix.of fun i j => if (i : ℕ) = skip 0 (b + 1) j then 1 else 0
end GlobalTheory.EvZeroStd


