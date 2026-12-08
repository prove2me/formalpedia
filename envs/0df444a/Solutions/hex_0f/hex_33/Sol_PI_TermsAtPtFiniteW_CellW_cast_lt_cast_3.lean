-- Prove2me | solution 3 for PI.TermsAtPtFiniteW.CellW.cast_lt_cast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:47:51.544483+00:00
-- url     : https://prove2.me/submissions/4c3e923f-8206-4760-b2fb-da68555eb0dc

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
theorem solution {i j : Fin s} : Fin.castAdd n i < Fin.castAdd n j ↔ i < j := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Fin.castAdd; first | tauto | simp_all | grind | aesop)
