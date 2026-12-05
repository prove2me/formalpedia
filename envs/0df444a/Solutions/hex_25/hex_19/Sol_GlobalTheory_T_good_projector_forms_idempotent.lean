-- Prove2me | solution 1 for GlobalTheory.T.good_projector_forms_idempotent
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:08:58.25077+00:00
-- url     : https://prove2.me/submissions/1522a326-022a-4a42-8aa1-676b4b2f7edd

import Mathlib
import Definitions.hex_1a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorFormsIdempotent
import Mathlib
import Definitions.hex_bf.hex_f9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NHkRow
import Definitions.hex_5d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorFormsIdempotentStatement
import Theorems.hex_ee.hex_52.Thm_GlobalTheory_GoodSS_Idem_goodProjW_idem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms NumberField Polynomial Formalism.IndefR.NX
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (S : RatDat D.ntw) (j : ℕ), D.ntw.Tw →
    goodProjW S j D.nexp.eLL0 * goodProjW S j D.nexp.eLL0 = goodProjW S j D.nexp.eLL0 := by
  first | exact @GlobalTheory.GoodSS.Idem.goodProjW_idem | exact GlobalTheory.GoodSS.Idem.goodProjW_idem | (intros; apply GlobalTheory.GoodSS.Idem.goodProjW_idem <;> assumption)
