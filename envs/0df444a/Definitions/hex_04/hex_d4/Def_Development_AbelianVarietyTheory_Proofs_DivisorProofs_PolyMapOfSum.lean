-- Prove2me | Definitions.hex_04.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyMapOfSum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyMapOfSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:34:41.683081+00:00
-- url     : https://prove2.me/theorems/04d48b19-6d51-5567-862a-38fda0f8a8ba
-- title:
--   Poly Map Of Sum
-- statement:
--   Definitions and structural lemmas for Poly Map Of Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolyMapOfSum.lean

import Mathlib
import Definitions.hex_c1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneFormSkew
import Definitions.hex_7c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteModuleGradedQuantumDet
import Definitions.hex_60.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingMonicOperatorPolynomials
import Theorems.hex_07.hex_6f.Thm_GlobalTheory_LeviHC_MidBlock_comm_qdet
import Theorems.hex_58.hex_b4.Thm_GlobalTheory_LeviHC_MidBlock_glComm
import Theorems.hex_4e.hex_12.Thm_GlobalTheory_LeviHC_MidBlock_mem_stab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LeviHC
open Formalism.REAL (GlRel qdet)
noncomputable section
namespace GlobalTheory.LeviHC.MidThree
open GlobalTheory.LeviHC.MidBlock (stab mem_stab glComm comm_qdet)
open Polynomial
section Alg
variable {A : Type} [Ring A] [Algebra ℂ A]
end Alg
end GlobalTheory.LeviHC.MidThree
end


