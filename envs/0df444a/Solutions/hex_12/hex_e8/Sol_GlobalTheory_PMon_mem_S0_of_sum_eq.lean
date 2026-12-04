-- Prove2me | solution 1 for GlobalTheory.PMon.mem_S0_of_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:59:32.559582+00:00
-- url     : https://prove2.me/submissions/f3c7bea1-713c-41aa-99fa-b48c0ae28f06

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
theorem solution {x : P.R.BdR} : x ∈ S0 P ↔ x ∈ Fil P 0 := by
  exact Iff.rfl
