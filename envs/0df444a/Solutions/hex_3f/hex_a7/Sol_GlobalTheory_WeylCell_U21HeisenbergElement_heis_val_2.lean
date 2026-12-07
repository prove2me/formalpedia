-- Prove2me | solution 2 for GlobalTheory.WeylCell.U21HeisenbergElement.heis_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:29:08.383968+00:00
-- url     : https://prove2.me/submissions/b52a7c69-752f-421d-8b11-09a125d3997e

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_b9.hex_85.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FIwasawa
import Definitions.hex_88.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryThreeRankOneSphericalVectorCellValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
open GlobalTheory GlobalTheory.WeylCell GlobalTheory.WeylCell.U21HeisenbergElement
variable {L : Type} [Field L]
theorem solution {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (p q r : L) :
    ((Heisenberg₂ hij hjk hik p q r : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) = heisM i j k p q r := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
