-- Prove2me | solution 1 for GlobalTheory.T.isUnit_of_frobenius_dvd_eisenstein_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:38:03.501185+00:00
-- url     : https://prove2.me/submissions/c4fb1076-281c-40f2-a888-900c5ca00aae

import Mathlib
import Definitions.hex_8d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitOfFrobeniusDvdEisensteinPowMul
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_cc.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitOfFrobeniusDvdEisensteinPowMulStatement
import Theorems.hex_64.hex_4c.Thm_GlobalTheory_LemZ_isUnit_of_frob_dvd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K), ∀ g : bk.S, ¬ (l : bk.S) ∣ g → ∀ M : ℕ, frobS l bk.a g ∣ bk.E ^ M * g → IsUnit g := by
  first | exact @GlobalTheory.LemZ.isUnit_of_frob_dvd | exact GlobalTheory.LemZ.isUnit_of_frob_dvd | (intros; apply GlobalTheory.LemZ.isUnit_of_frob_dvd <;> assumption)
end _root_.GlobalTheory.T
