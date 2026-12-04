-- Prove2me | solution 1 for GlobalTheory.TopStep.redP_eq_zero_of_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:09:02.917661+00:00
-- url     : https://prove2.me/submissions/24676912-471f-4aaf-9372-f404c8494595

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Theorems.hex_16.hex_70.Thm_GlobalTheory_TopStep_intAt_nat
import Theorems.hex_f3.hex_ae.Thm_GlobalTheory_TopStep_qOf_ne_zero
import Theorems.hex_ca.hex_2b.Thm_GlobalTheory_TopStep_reduction_absNorm_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.TopStep
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
variable {P}
namespace GlobalTheory.TopStep
theorem _root_.solution {a : E} (h : IntAt P (a / (qOf P : E))) : redP P a = 0 := by
  have e : a = (qOf P : E) * (a / (qOf P : E)) := by field_simp [qOf_ne_zero (P := P)]
  rw [e, reduction_mul (intAt_nat _) h, reduction_absNorm_eq_zero, zero_mul]
end GlobalTheory.TopStep
