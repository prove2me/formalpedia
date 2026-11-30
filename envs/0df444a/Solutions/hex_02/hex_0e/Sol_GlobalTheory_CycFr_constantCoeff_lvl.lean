-- Prove2me | solution 1 for GlobalTheory.CycFr.constantCoeff_lvl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:58:36.621389+00:00
-- url     : https://prove2.me/submissions/62ed1d29-2a61-4456-8aea-9afc31d14d0b

import Mathlib
import Definitions.hex_6b.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MapCSmulMulVec
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_4f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdSubOfDvdSubX
import Definitions.hex_11.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgEquivXAddC
import Definitions.hex_c2.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CDvdOfDvdXPowMul
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdicCompletionExtension
import Definitions.hex_8c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntAlgebraMapInjectiveOfCharZero
import Definitions.hex_27.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoprimeVal
import Definitions.hex_e5.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LvlPolyDistinguished
import Definitions.hex_bd.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConstOfLvlInvariant
import Definitions.hex_a6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRootMulPowApprox
import Definitions.hex_3f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedRootSubOnePow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.NB
open GlobalTheory GlobalTheory.CycFr
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [CharZero O] [Algebra ℤ_[l] O]
open PowerSeries
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [CharZero O] [Algebra ℤ_[l] O]
omit [Algebra ℤ_[l] O] [IsDomain O] [CharZero O] [Fact l.Prime]
namespace GlobalTheory.CycFr
namespace _root_.GlobalTheory.CycFr
theorem _root_.solution (k : ℕ) :
    constantCoeff (_root_.GlobalTheory.CycFr.lvl l O k) = (l : O) := by
  unfold _root_.GlobalTheory.CycFr.lvl
  simp [map_sum]
end _root_.GlobalTheory.CycFr
end GlobalTheory.CycFr
