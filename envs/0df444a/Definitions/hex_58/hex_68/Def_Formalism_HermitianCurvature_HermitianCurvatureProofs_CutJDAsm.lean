-- Prove2me | Definitions.hex_58.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDAsm
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDAsm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T18:07:45.855771+00:00
-- url     : https://prove2.me/theorems/5868bf0a-ee66-553c-baf4-7f3cc90f45ae
-- title:
--   Cut JDAsm
-- statement:
--   Definitions and structural lemmas for Cut JDAsm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDAsm.lean

import Definitions.hex_9a.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJD
import Definitions.hex_e3.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutAsm
import Theorems.hex_33.hex_58.Thm_Formalism_FourierDecayAlt_P_ClosureOperators_gen
import Theorems.hex_bf.hex_c2.Thm_Formalism_FourierDecayAlt_P_G9_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt MeasureTheory
namespace Formalism.FourierDecayAlt.P.CutMP
open NumberField
noncomputable section
section gen
variable (P : M.Par)
variable {P}
variable (P)
def componentwiseL2 (u : M.Ty P → MA.SmQ P.r P.TT) : Prop := ∀ π, MemLp (MA.evQ P (u π)) 2 (MA.mu0 P.r P.TT)
end gen
end
end Formalism.FourierDecayAlt.P.CutMP


