-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.Qi_mulVec_eI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:13:30.964884+00:00
-- url     : https://prove2.me/submissions/86bd3a93-6de0-47be-95c6-b0cebb7dc368

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Theorems.hex_45.hex_22.Thm_Formalism_L2_SG_Pf_WFL_colQ_esI
import Theorems.hex_5f.hex_4c.Thm_Formalism_L2_SG_Pf_WFL_sgn_eI
import Theorems.hex_6b.hex_1d.Thm_Formalism_L2_SG_Pf_WFL_Qi_mulVec
import Theorems.hex_47.hex_9f.Thm_Formalism_L2_SG_Pf_WFL_sig_eI_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.L2.SG.HidaSetting Formalism.QuantumDeterminants
open scoped InnerProductSpace
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}
variable {ε : Fin (2 * r + k + 1) → Bool} {e f : Fin r → Fin (2 * r + k + 1) → ℂ}
  {wf : Fin k → Fin (2 * r + k + 1) → ℂ} {z0 : Fin (2 * r + k + 1) → ℂ}
namespace Formalism.L2.SG.Pf.WFL
theorem _root_.solution (y : Fin (2 * r + k + 1) → ℂ) (a : Fin r) :
    (Qi ε e f wf z0 *ᵥ y) (eI k r a) = hJ ε (f a) y := by
  rw [Qi_mulVec, sgn_eI, sig_eI_eq, colQ_esI, one_mul]
end Formalism.L2.SG.Pf.WFL
