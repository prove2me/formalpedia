-- Prove2me | solution 1 for GlobalTheory.PMon.evHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T17:37:37.682693+00:00
-- url     : https://prove2.me/submissions/0a373d80-3e06-4505-9738-b2c4549c0d5d

import Mathlib
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmSt
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst TensorProduct
open GlobalTheory GlobalTheory.PMon
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {P}
variable (P)
theorem solution (m : ℕ) (b : P.R.B) : evHom P m b = ev P m b := by
  unfold evHom ev
  change P.ιB ((P.φB ^ m) b) = P.ιB (P.φB^[m] b)
  rw [AlgHom.coe_pow]
