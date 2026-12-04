-- Prove2me | solution 1 for GlobalTheory.UnitLemma.ShiftRes.natDegree_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:29:07.181059+00:00
-- url     : https://prove2.me/submissions/6616290f-0031-484c-a891-66baa4bcaff7

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_53.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValResultantCharpolyShiftedUnitAdjoinRoot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.ShiftRes
namespace GlobalTheory.UnitLemma.ShiftRes
theorem _root_.solution {F : Type} [Field F] (t s : F) (ht : t ≠ 0) : (C t * X + C s).natDegree = 1 := by
  rw [natDegree_add_C, natDegree_C_mul_X t ht]
end GlobalTheory.UnitLemma.ShiftRes
