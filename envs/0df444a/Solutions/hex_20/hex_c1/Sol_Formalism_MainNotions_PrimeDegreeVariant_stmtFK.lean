-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.stmtFK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:34:15.246329+00:00
-- url     : https://prove2.me/submissions/0159487c-5639-4fef-9ffd-a66449668d1d

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_c2.hex_22.Thm_Formalism_MainNotions_PrimeDegreeVariant_stmtAtK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open Formalism.MainNotions
variable {ε : ℝ}
namespace Formalism.MainNotions.PrimeDegreeVariant
theorem _root_.solution (Fm : FamP ε) (CH : ℝ) : PacketAlongFamilyInClass Fm CH := by
  intro YF
  exact stmtAtK Fm YF
end Formalism.MainNotions.PrimeDegreeVariant
