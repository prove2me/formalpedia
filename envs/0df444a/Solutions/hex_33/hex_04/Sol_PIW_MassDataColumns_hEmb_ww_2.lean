-- Prove2me | solution 2 for PIW.MassDataColumns.hEmb_ww
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:18:53.840648+00:00
-- url     : https://prove2.me/submissions/ad3cc77b-3e48-47c3-bd0e-73164958e4b2

import Definitions.hex_f7.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HBlock
import Definitions.hex_d0.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Matrix Formalism.FourierDecayAlt.S3
variable {A : Type} [CommRing A] {r k : ℕ}
theorem solution (B : Matrix (Fin k) (Fin k) A) (i j : Fin k) : hEmb r B (wI i) (wI j) = B i j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
