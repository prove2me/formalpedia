-- Prove2me | solution 1 for GlobalTheory.CrysPrism.ShMem.charZero_of_ql
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:20:46.643392+00:00
-- url     : https://prove2.me/submissions/5ef82a8c-6469-459c-98a2-99fbf7043c53

import Definitions.hex_be.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastNeZeroPs
import Definitions.hex_ce.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TaylorShiftFrobeniusMemDividedTwoVariableGenerat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.CrysPrism GlobalTheory.CrysPrism.ShMem
namespace GlobalTheory.CrysPrism.ShMem
theorem _root_.solution {l : ℕ} [Fact l.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[l] K] : CharZero K :=
  charZero_of_injective_algebraMap (algebraMap ℚ_[l] K).injective
end GlobalTheory.CrysPrism.ShMem
