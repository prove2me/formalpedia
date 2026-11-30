-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.s_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:16:16.893037+00:00
-- url     : https://prove2.me/submissions/ca2c6b4d-0df3-4081-bca2-264de05d1663

import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
import Definitions.hex_9b.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_SMulVec
import Theorems.hex_48.hex_84.Thm_PI_UnitaryGroupMassFormula_GsFr_sv_iff
import Theorems.hex_76.hex_ee.Thm_PI_UnitaryGroupMassFormula_GsFr_s_star
import Theorems.hex_64.hex_af.Thm_PI_UnitaryGroupMassFormula_GsFr_s_mulVec
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_89.hex_15.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sum
import Theorems.hex_ac.hex_cd.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sum
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) {v w : E → Fin m → ℂ} (hv : Sm v s) (hw : Sm w s) :
    Sm (fun x => herm H (v x) (w x)) s := by
  have hH : Sm (fun x => H *ᵥ v x) s := s_mulVec contDiffOn_const hv
  simp only [herm, dotProduct, Pi.star_apply]
  exact ContDiffOn.sum fun i _ => (s_star (sv_iff.1 hw i)).mul (sv_iff.1 hH i)
end PI.UnitaryGroupMassFormula.GsFr
