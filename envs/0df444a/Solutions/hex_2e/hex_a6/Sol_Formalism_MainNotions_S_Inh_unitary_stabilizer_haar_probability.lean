-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.unitary_stabilizer_haar_probability
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:47:23.2715+00:00
-- url     : https://prove2.me/submissions/11c3e2c6-a4ce-4322-a87f-ddb44ef47427

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_8a.hex_4f.Thm_Formalism_MainNotions_S_Inh_haar_probability_compact_subgroup
import Theorems.hex_c6.hex_83.Thm_Formalism_MainNotions_S_Inh_one_mem_unitary_stabilizer_set
import Theorems.hex_84.hex_d7.Thm_Formalism_MainNotions_S_Inh_unitary_stabilizer_mul_mem
import Theorems.hex_a5.hex_fe.Thm_Formalism_MainNotions_S_Inh_unitary_stabilizer_inv_mem
import Theorems.hex_58.hex_3c.Thm_Formalism_MainNotions_S_Inh_unitary_stabilizer_compact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
variable (k r : ℕ)
variable {k r}
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution : ∃ μ : Measure (Mt k r), Formalism.MainNotions.S.IsHaarOn (UWset k r (bvec (wI k r (Fin.last k)))) μ ∧
    μ Set.univ = 1 :=
  haar_probability_compact_subgroup _ (one_mem_unitary_stabilizer_set _) (unitary_stabilizer_mul_mem _) (fun a => Hpk k r * aᴴ * Hpk k r)
    ((continuous_const.matrix_mul continuous_id.matrix_conjTranspose).matrix_mul continuous_const)
    (unitary_stabilizer_inv_mem _) unitary_stabilizer_compact
end Formalism.MainNotions.S.Inh
