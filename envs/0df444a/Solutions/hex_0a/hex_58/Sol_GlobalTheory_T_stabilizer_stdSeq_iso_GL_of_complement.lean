-- Prove2me | solution 1 for GlobalTheory.T.stabilizer_stdSeq_iso_GL_of_complement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:41:30.977132+00:00
-- url     : https://prove2.me/submissions/166d15e9-8e95-450b-ba0d-32c0bb76257a

import Mathlib
import Definitions.hex_7b.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_MemSplitSeqIff
import Definitions.hex_75.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KAcyclicHomology
import Definitions.hex_2b.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_StabilizerStdSeqIsoGLOfComplement
import Theorems.hex_cc.hex_c3.Thm_GlobalTheory_StabSeq_padMat_castLE
import Theorems.hex_b3.hex_91.Thm_GlobalTheory_StabSeq_stab_injective
import Theorems.hex_43.hex_30.Thm_GlobalTheory_StabSeq_padMat_of_isPad
import Theorems.hex_91.hex_dd.Thm_GlobalTheory_StabSeq_mem_range_of_isPad
import Theorems.hex_6f.hex_1d.Thm_GlobalTheory_StabSeq_isPad_stab
import Theorems.hex_1f.hex_7d.Thm_GlobalTheory_StabSeq_stdSeq_fixed_iff
import Theorems.hex_96.hex_97.Thm_GlobalTheory_StabSeq_isPad_of_mem
import Theorems.hex_9d.hex_6f.Thm_GlobalTheory_StabSeq_range_eq
import Theorems.hex_09.hex_54.Thm_GlobalTheory_StabSeq_stab_injective_range_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab GlobalTheory.SeqCx UpperTheory.V.KL
open GlobalTheory GlobalTheory.StabSeq
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab GlobalTheory.SeqCx UpperTheory.V.KL
namespace GlobalTheory.StabSeq
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (n p : ℕ) (h : p ≤ n), Function.Injective (stab R (n - p) n (Nat.sub_le n p)) ∧ (stab R (n - p) n (Nat.sub_le n p)).range = MulAction.stabilizer (GL (Fin n) R) (stdSeq R n p h) := by
  first
  | exact @GlobalTheory.StabSeq.stab_injective_range_eq
  | exact @GlobalTheory.StabSeq.range_eq
  | exact @GlobalTheory.StabSeq.isPad_of_mem
  | exact @GlobalTheory.StabSeq.stdSeq_fixed_iff
  | exact @GlobalTheory.StabSeq.isPad_stab
  | exact @GlobalTheory.StabSeq.mem_range_of_isPad
  | exact @GlobalTheory.StabSeq.padMat_of_isPad
  | exact @GlobalTheory.StabSeq.stab_injective
  | exact @GlobalTheory.StabSeq.padMat_castLE
end _root_.GlobalTheory.T
end GlobalTheory.StabSeq
