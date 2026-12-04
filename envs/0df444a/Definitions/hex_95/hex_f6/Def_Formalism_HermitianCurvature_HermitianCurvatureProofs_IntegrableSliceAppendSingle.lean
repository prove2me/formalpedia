-- Prove2me | Definitions.hex_95.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableSliceAppendSingle
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableSliceAppendSingle
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T15:24:16.735477+00:00
-- url     : https://prove2.me/theorems/95f6b6e8-5e50-58d6-a7cd-f0db5dfc62f9
-- title:
--   Integrable Slice Append Single
-- statement:
--   Definitions and structural lemmas for Integrable Slice Append Single, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegrableSliceAppendSingle.lean

import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Theorems.hex_ac.hex_1b.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_ptSize_append
import Theorems.hex_fc.hex_e2.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_ptSize_append

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBH
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
theorem point_size_append_single (h : C.LPt) (c : ℂ) : D.ptSize (h ++ [(1, c)]) = D.ptSize h + (0 + 1) := by
  rw [Dx2.SL.ptSize_append]
end Formalism.FourierDecayAlt.P.PBH


