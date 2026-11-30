-- Prove2me | solution 1 for GlobalTheory.ResidueCharacterDense.exp_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:36:22.193517+00:00
-- url     : https://prove2.me/submissions/d7c54b86-d1f9-4681-ba98-77905281b609

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_92.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_T2SpaceIsNonarchimedeanLocalFieldSingleBlock

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel IsDedekindDomain NumberField Filter Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.ResidueCharacterDense
open Formalism.MainNotions.S.Loc
namespace GlobalTheory.ResidueCharacterDense
theorem _root_.solution (c : ℤ) : Complex.exp (2 * Real.pi * Complex.I * ((c : ℚ) : ℂ)) = 1 := by
  rw [← Complex.exp_int_mul_two_pi_mul_I c]
  congr 1
  push_cast
  ring
end GlobalTheory.ResidueCharacterDense
