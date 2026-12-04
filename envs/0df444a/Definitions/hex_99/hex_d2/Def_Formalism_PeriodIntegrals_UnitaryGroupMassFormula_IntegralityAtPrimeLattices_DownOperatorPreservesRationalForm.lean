-- Prove2me | Definitions.hex_99.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_DownOperatorPreservesRationalForm
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_DownOperatorPreservesRationalForm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T21:57:37.835583+00:00
-- url     : https://prove2.me/theorems/99d299ab-b69e-5b72-a0f5-f05128da31f9
-- title:
--   Down Operator Preserves Rational Form
-- statement:
--   Definitions and structural lemmas for Down Operator Preserves Rational Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/DownOperatorPreservesRationalForm.lean

import Definitions.hex_c3.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntegralityAtFormsOfIncrements
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField Classical IsDedekindDomain Formalism.UG
def ratO (D : D7) : Subring ℂ := (⊤ : Subring D.what₂.LL).map D.what₂.embLL
variable {D : D7} {u : D.what₂.Word}
def RatC (T : Forms0 D u) (h : (D.mem u).C.Y 0 → ℂ) : Prop :=
  ∃ P ∈ Formalism.L2.Forms.RatSpan D ((D.fm u).lam 0), ∀ z, h z = fnOf _ (shiftOf (lamT u 0)) 1 P (T.val0.eY z)
end PI.UnitaryGroupMassFormula.IAT
end


