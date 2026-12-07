-- Prove2me | solution 2 for PI.TermsAtPtFiniteW.CellW.nat_lt_nat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:06.591114+00:00
-- url     : https://prove2.me/submissions/50b4a091-694a-493d-8fc2-fb5e13630db0

import Mathlib
import Definitions.hex_c8.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CellBase
import Definitions.hex_0a.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CellBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermsAtPtFiniteW PI.TermsAtPtFiniteW.CellW
open NumberField Formalism.MainNotions.S Matrix
variable {E : Type} [Field E] [NumberField E]
variable {K : Type*} {s n : ℕ}
variable [CommRing K]
theorem solution {i j : Fin n} : Fin.natAdd s i < Fin.natAdd s j ↔ i < j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
