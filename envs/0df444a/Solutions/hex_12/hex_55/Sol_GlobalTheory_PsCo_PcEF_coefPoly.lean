-- Prove2me | solution 1 for GlobalTheory.PsCo.PcEF.coefPoly
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:24:53.102479+00:00
-- url     : https://prove2.me/submissions/c2f25c6e-d080-4005-8a1c-bf587bd61a5f

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_a0.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvConjTransposeMem
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_PsCo_PcEF_CoefPolyPf_coef_avgSpan
import Theorems.hex_fe.hex_a4.Thm_GlobalTheory_PsCo_PcEF_CoefPolyPf_mem_avgSpan
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Pointwise Matrix
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1 (Mat Poly ev)
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF
theorem solution : CoefPoly := by
  intro n ε W _ _ _ T hT v w
  obtain ⟨Q, hQ⟩ := CoefPolyPf.coef_avgSpan hT v w (CoefPolyPf.mem_avgSpan hT v)
  exact ⟨Q, hQ⟩
