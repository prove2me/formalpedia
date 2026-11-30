-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.Setup.rep_vvV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:04:02.161042+00:00
-- url     : https://prove2.me/submissions/d95f5919-0b33-4130-b3da-15cc24670f99

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Theorems.hex_09.hex_11.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_add
import Theorems.hex_75.hex_07.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_zero
import Theorems.hex_87.hex_f4.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_rep_TmatV
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
open Filter
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LevelRaisingOperators
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WirtingerDerivatives Formalism.MainNotions.S.LevR
open Formalism.MainNotions.LevelRaisingOperators.Setup
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (S : Setup r E)
open Formalism.FourierDecayAlt.R
namespace Formalism.MainNotions.LevelRaisingOperators.Setup
theorem _root_.solution (Y : ℂ) : ∀ (i : ℕ) (h : i ≤ r) (a : Fin 2),
    Rep S.U (vvV (E := E) Y i h a) (pp (S.lev.Tvl Y) i h a 0)
  | 0, _, a => by
    fin_cases a
    · exact Rep.one
    · exact Rep.zero
  | i + 1, h, a => by
    have h0 := solution Y i (by omega)
    have : pp (S.lev.Tvl Y) (i + 1) h a 0 =
        S.lev.Tvl Y ⟨i, h⟩ a 0 * pp (S.lev.Tvl Y) i (by omega) 0 0 +
        S.lev.Tvl Y ⟨i, h⟩ a 1 * pp (S.lev.Tvl Y) i (by omega) 1 0 := by
      rw [pp, Matrix.mul_apply, Fin.sum_univ_two]
    rw [this]
    have e : vvV (E := E) Y (i + 1) h a =
        TmatV (⟨i, by omega⟩ : Fin (r + 1)) Y a 0 ∘ vvV Y i (by omega) 0 +
        TmatV (⟨i, by omega⟩ : Fin (r + 1)) Y a 1 ∘ vvV Y i (by omega) 1 := by
      rw [vvV, vecT, Fin.sum_univ_two]
    rw [e]
    exact ((S.rep_TmatV ⟨i, h⟩ Y a 0).comp (h0 0)).add ((S.rep_TmatV ⟨i, h⟩ Y a 1).comp (h0 1))
end Formalism.MainNotions.LevelRaisingOperators.Setup
