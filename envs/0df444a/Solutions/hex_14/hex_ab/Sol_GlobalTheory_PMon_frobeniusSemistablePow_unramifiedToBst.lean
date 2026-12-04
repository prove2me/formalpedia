-- Prove2me | solution 1 for GlobalTheory.PMon.frobeniusSemistablePow_unramifiedToBst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:31:58.640558+00:00
-- url     : https://prove2.me/submissions/46b49595-903a-4f2d-aa08-70be3ee29e9d

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_05.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToMatrixRepOf
import Definitions.hex_95.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodMatrixRestrictionScalarsBlockDiagonal
import Theorems.hex_14.hex_7f.Thm_GlobalTheory_PMon_fr_add
import Theorems.hex_c1.hex_18.Thm_GlobalTheory_PMon_fr_one
import Theorems.hex_01.hex_90.Thm_GlobalTheory_Pst_phiSt_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.PMon
namespace GlobalTheory.PMon
theorem _root_.solution {l : ℕ} [Fact l.Prime] (P : LocPrime l) (m : ℕ) (c : ↥(MaximalUnramifiedExtension l)) :
    (phiSt P ^ m) (ks P c) = ks P (fr l m c) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', AlgHom.mul_apply, ih, add_comm, fr_add, fr_one]
    have := phiSt_algebraMap P (fr l m c)
    rw [Polynomial.algebraMap_apply, Polynomial.algebraMap_apply] at this
    exact this
end GlobalTheory.PMon
