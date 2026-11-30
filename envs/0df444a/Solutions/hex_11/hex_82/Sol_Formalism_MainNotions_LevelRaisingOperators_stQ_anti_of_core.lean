-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.stQ_anti_of_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:01:48.282055+00:00
-- url     : https://prove2.me/submissions/30ff8d5f-c572-414c-97ac-f7f6850f80f6

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Theorems.hex_28.hex_ce.Thm_Formalism_QuantumDeterminants_glRelAd
import Theorems.hex_95.hex_99.Thm_Formalism_QuantumDeterminants_io_rep_mk
import Theorems.hex_6c.hex_fe.Thm_Formalism_QuantumDeterminants_ioh_gl
import Theorems.hex_48.hex_3d.Thm_Formalism_QuantumDeterminants_ioh_inUJ
import Theorems.hex_00.hex_02.Thm_Formalism_QuantumDeterminants_ioh_qminor
import Theorems.hex_be.hex_aa.Thm_Formalism_QuantumDeterminants_ioh_qminor_rep
import Theorems.hex_83.hex_e6.Thm_Formalism_QuantumDeterminants_ioh_repr
import Theorems.hex_c2.hex_30.Thm_Formalism_QuantumDeterminants_ioh_smooth
import Theorems.hex_cf.hex_c2.Thm_Formalism_REAL_qSkewCol
import Theorems.hex_be.hex_71.Thm_Formalism_REAL_qSkewRow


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
open Formalism.REAL Formalism.QuantumDeterminants
namespace Formalism.MainNotions.LevelRaisingOperators
theorem _root_.solution : Formalism.MainNotions.S.UnitaryLevelOperators.stQ_anti := by
  intro n t ε E _ _ H P Q f a b σ u g hQP hPQ hH hf hg
  have hsm := ioh_smooth ε H P Q f hPQ hH hf
  have hg' := ioh_inUJ ε H P Q g hPQ hH hg
  obtain ⟨x, hx⟩ := io_rep_mk hsm
  have hR := ioh_repr (ε := ε) (E := E) P Q
  have key : ∀ α β : Fin t → Fin n,
      qminorOp (EabH H) α β u f g = (qminor (iohE ε E P Q) α β u x).1 ⟨_, hg'⟩ := by
    intro α β
    rw [ioh_qminor ε H P Q hQP hPQ hH]
    exact ioh_qminor_rep hR α β u hx _ hg'
  constructor
  · rw [key, key, qSkewRow (Module.End ℂ (ioS ε E)) n t (iohE ε E P Q) a b σ u, Module.End.mul_apply,
      Module.End.intCast_apply, ← Int.cast_smul_eq_zsmul ℂ]
    rfl
  · rw [key, key, qSkewCol (Module.End ℂ (ioS ε E)) n t (iohE ε E P Q) (ioh_gl glRelAd P Q hQP) a b σ u,
      Module.End.mul_apply, Module.End.intCast_apply, ← Int.cast_smul_eq_zsmul ℂ]
    rfl
end Formalism.MainNotions.LevelRaisingOperators
