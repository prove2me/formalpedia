-- Prove2me | solution 2 for QEC.Semantics.FiniteKrausFamily.mem_errorImageSubspace_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T04:28:50.54896+00:00
-- url     : https://prove2.me/submissions/0b134693-3bcd-45b3-82cc-175c9329a6e9

import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_0b.hex_6c.Def_QEC_Semantics_ErrorCorrection_KnillLaflamme
import Definitions.hex_f9.hex_e0.Def_QEC_Semantics_Channels_KrausKnillLaflamme
set_option autoImplicit false
universe u v
open QEC
open QEC.Semantics
noncomputable section
open QEC.Semantics.FiniteKrausFamily
variable {ι : Type v} [Fintype ι]
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace Complex H]
    [FiniteQuantumSystem H]
theorem solution
    (E : FiniteKrausFamily ι H H) (C : QuantumCode H) (i : ι) (x : H) :
    x ∈ E.errorImageSubspace C i ↔
      ∃ y : H, y ∈ C.carrier ∧ E.operator i y = x := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
