-- Prove2me | solution 1 for Formalism.L2.Ker.lrep_mk_sub
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:16:33.070992+00:00
-- url     : https://prove2.me/submissions/e749285b-16bd-4f4b-bf05-cd162f6d94f9

import Definitions.hex_9b.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_EntryG
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_69.hex_49.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_EntryG
import Theorems.hex_d6.hex_cf.Thm_Formalism_L2_Ker_mk_lrep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField IsDedekindDomain MvPolynomial
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H
open Formalism.L2.AlgTh (KerStd SplitS)
open Formalism.L2.AtG.EntryG (IsEntryG Term isEntryG_zero)
open Formalism.DivisionValues (vw)
variable {E : Type} [Field E] [NumberField E] {H M : Type} [AddCommGroup H] [Module (𝓞 E) H] [AddCommMonoid M]
theorem solution (A B : Submodule (𝓞 E) H) (a : ↥A) :
    ((lrep A B (Submodule.Quotient.mk a) : ↥A) : H) - (a : H) ∈ B := by
  have h := mk_lrep A B (Submodule.Quotient.mk a)
  rw [Submodule.Quotient.eq] at h
  simpa using h
