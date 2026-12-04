-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SliceIntegralLemmas.rn_zero0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:12:15.789407+00:00
-- url     : https://prove2.me/submissions/9cae939c-8a0b-42be-ba09-09a5f5169f28

import Definitions.hex_ad.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProperLeftVariablesDomain
import Definitions.hex_94.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbSplitPt
import Definitions.hex_a3.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhsInt
import Definitions.hex_6a.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentRankOne
import Definitions.hex_05.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AsmCastVCastV
import Definitions.hex_47.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceCompactSupportCoefficient
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
import Definitions.hex_f6.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBlockActionInvariant
import Definitions.hex_ba.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiNormalization
import Definitions.hex_c1.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointLevelZeroEqEmbedding
import Theorems.hex_4f.hex_4d.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_block_three_zero_size_eq
import Theorems.hex_4f.hex_3f.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_castM_one
import Theorems.hex_dc.hex_09.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_block_three_zero_size_eq
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_74.hex_ee.Thm_Formalism_FourierDecayAlt_P_PBH_asm_castM_symm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c1.hex_7b.Thm_Formalism_FourierDecayAlt_P_Ux4_block_three_zero_size_eq
import Theorems.hex_de.hex_0c.Thm_Formalism_FourierDecayAlt_P_Ux6_block_three_zero_size_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SliceIntegralLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.SliceIntegralLemmas
theorem _root_.solution (x : U.RC k 0 ρ) : U.Rn k 0 ρ x = 1 := by
  have h1 : D.castM (Nat.zero_add ρ) (U.Rn k 0 ρ x) = 1 := by
    unfold U.Rn
    rw [block_three_zero_size_eq]
    exact castM_one _
  have h2 := Formalism.FourierDecayAlt.P.PBH.asm_castM_symm (Nat.zero_add ρ) (U.Rn k 0 ρ x)
  rw [h1, castM_one] at h2
  exact h2.symm
end Formalism.FourierDecayAlt.P.SliceIntegralLemmas
