-- Prove2me | solution 1 for QEC.Semantics.traceNorm_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T09:44:48.465922+00:00
-- url     : https://prove2.me/submissions/7406ac85-3089-4086-889f-464633c8d5df

import Definitions.hex_6d.hex_0b.Def_QEC_Semantics_Core_Definitions
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Definitions.hex_ed.hex_ad.Def_QEC_Semantics_Core_OperatorTraceNorm
import Theorems.hex_33.hex_98.Thm_QEC_Semantics_traceNorm_smul
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator



set_option autoImplicit false
universe u
open QEC
open QEC.Semantics
open scoped BigOperators ComplexOrder
noncomputable section
variable {H : Type u}
variable [NormedAddCommGroup H] [InnerProductSpace Complex H] [FiniteQuantumSystem H]
namespace QEC.Semantics
theorem _root_.solution (A : Operator H) : traceNorm (-A) = traceNorm A := by
  simpa using traceNorm_smul (-1 : Complex) A
end QEC.Semantics
