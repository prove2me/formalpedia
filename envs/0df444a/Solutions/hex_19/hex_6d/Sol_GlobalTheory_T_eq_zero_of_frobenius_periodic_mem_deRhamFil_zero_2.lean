-- Prove2me | solution 2 for GlobalTheory.T.eq_zero_of_frobenius_periodic_mem_deRhamFil_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:44:36.917168+00:00
-- url     : https://prove2.me/submissions/d3b2f7e5-0dd4-468f-a880-be7957ea2c73

import Mathlib
import Definitions.hex_cf.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfFrobeniusPeriodicMemDeRhamFilZero
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_da.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfFrobeniusPeriodicMemDeRhamFilZeroStatement
import Theorems.hex_7d.hex_75.Thm_GlobalTheory_PMon_no_fil_zero_neg_slope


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI) (h d : ℕ), 0 < h → 0 < d → ∀ c : P.R.B, (l : P.R.B) ^ d * P.φB^[h] c = c → (∀ j < h, ev P j c ∈ Fil P 0) → c = 0 := by
  first | exact @GlobalTheory.PMon.no_fil_zero_neg_slope | exact GlobalTheory.PMon.no_fil_zero_neg_slope | (intros; apply GlobalTheory.PMon.no_fil_zero_neg_slope <;> assumption)
end _root_.GlobalTheory.T
