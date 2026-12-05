-- Prove2me | solution 1 for GlobalTheory.VolMaxK.blk_inj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:02:45.011497+00:00
-- url     : https://prove2.me/submissions/0ab0d695-8669-47e7-aa6f-38b170be1ddf

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_a7.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoOfSqueeze
import Definitions.hex_45.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeExistsPosUnique
import Definitions.hex_2d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebrasMaxCompactAndLeviInterStatement
import Definitions.hex_83.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeWholeGroupStatement
import Definitions.hex_cb.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeMeasureMatrixAlgebraSubgroupLocalAsymptoticStatement
import Definitions.hex_d1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeVolumeUnitaryGroupEqStatement
import Definitions.hex_9b.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeUnitaryMaximalCompactEqProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.VolMaxK
open Formalism.REAL hiding volU
open GlobalTheory.GaugeProd
variable {n p q : ℕ}
theorem solution (e : Fin p ⊕ Fin q ≃ Fin n) {g g' : Matrix (Fin p) (Fin p) ℂ} {h h' : Matrix (Fin q) (Fin q) ℂ}
    (H : blk e g h = blk e g' h') : g = g' ∧ h = h' := by
  have H' := congrArg (fun M => M.submatrix e e) H
  simp only [blk, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] at H'
  rw [fromBlocks_inj] at H'
  exact ⟨H'.1, H'.2.2.2⟩
