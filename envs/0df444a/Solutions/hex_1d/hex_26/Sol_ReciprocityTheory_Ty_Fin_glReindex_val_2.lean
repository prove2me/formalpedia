-- Prove2me | solution 2 for ReciprocityTheory.Ty.Fin.glReindex_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:56:39.129603+00:00
-- url     : https://prove2.me/submissions/2450232b-c5ce-4a97-8f4b-ff2da2debc67

import Mathlib
import Definitions.hex_3a.hex_4f.Def_Formalism_PadicSubsetSums_CentralIdempotents_HCDisjointO
import Definitions.hex_de.hex_3c.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_FiniteDimensionalHcSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial CategoryTheory
open Formalism.IrreducibleCountingLemmas.TYPES hiding zIdem IsCuspidal
noncomputable section
open ReciprocityTheory ReciprocityTheory.Ty ReciprocityTheory.Ty.Fin
variable (K : Type) [Field K] [Fintype K] [DecidableEq K]
omit [Fintype K] [DecidableEq K]
theorem solution {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (e : α ≃ β)
    (g : GL α K) : ((glReindex K e g : GL β K) : Matrix β β K) = (g : Matrix α α K).submatrix e.symm e.symm := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
