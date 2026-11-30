-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.haar_measure_ok_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:57:28.522128+00:00
-- url     : https://prove2.me/submissions/a268ce3c-2cab-45bc-bc73-59e35d06e993

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_e0.hex_89.Thm_Formalism_MainNotions_S_Inh_unipotent_radical_haar_exists
import Theorems.hex_53.hex_c5.Thm_Formalism_MainNotions_S_Inh_unitary_stabilizer_haar_exists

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
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (L : Lev) : ∃ h : L.Haar, h.Ok := by
  obtain ⟨μW, hW⟩ := unitary_stabilizer_haar_exists (k := L.k0 + 1) (r := L.r) L.z
  obtain ⟨μN, hN⟩ := unipotent_radical_haar_exists (L.k0 + 1) L.r
  obtain ⟨μW', hW'⟩ := unitary_stabilizer_haar_exists (k := L.k0 + 1) (r := L.r) L.z'
  exact ⟨⟨μW, μN, μW'⟩, hW, hN, hW'⟩
end Formalism.MainNotions.S.Inh
