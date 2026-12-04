-- Prove2me | solution 1 for GlobalTheory.PsCo.PcEF.PhysicalMatrixDeterminant.physDet_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:24:37.068918+00:00
-- url     : https://prove2.me/submissions/b56658d6-ce99-4e43-95d7-30c101b87d54

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
import Definitions.hex_de.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointDetTraceClassFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
noncomputable section
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap Matrix
open Formalism.REAL (KG toMK)
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.PhysicalMatrixDeterminant
variable {n : ℕ} {ε : Fin n → Bool}
theorem solution (k : Matrix (Fin n) (Fin n) ℂ) : physDet ε k = (1 - physM ε k).det := by
  unfold physDet
  congr 1
