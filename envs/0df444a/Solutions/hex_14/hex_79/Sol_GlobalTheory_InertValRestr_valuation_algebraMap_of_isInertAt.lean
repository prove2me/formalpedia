-- Prove2me | solution 1 for GlobalTheory.InertValRestr.valuation_algebraMap_of_isInertAt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:41:45.094882+00:00
-- url     : https://prove2.me/submissions/751140fb-63f2-402f-bb26-0583e7fe50b5

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_c5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationAlgebraMapEqOfInertPlace
import Theorems.hex_b8.hex_0c.Thm_GlobalTheory_InertValRestr_liesOver_of_isInertAt
import Theorems.hex_2f.hex_34.Thm_P2M_GlobalTheory_InertValRestr_ramificationIdx__eq_one_of_isInertAt_fadf5d97e904

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix
open GlobalTheory GlobalTheory.InertValRestr
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E)),
    Formalism.UG.IsInertAt F E v w → ∀ x : F, w.valuation E (algebraMap F E x) = v.valuation F x := by
  intro F E _ _ _ _ _ v w hin x
  have := liesOver_of_isInertAt v w hin
  rw [← HeightOneSpectrum.valuation_liesOver (K := F) E v w x,
    ramificationIdx'_eq_one_of_isInertAt v w hin, pow_one]
