-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Ux6.hpkBlocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T16:53:54.27048+00:00
-- url     : https://prove2.me/submissions/0054ebde-ff86-4475-98a1-daabebe171eb

import Definitions.hex_54.hex_af.Def_Formalism_HermitianCurvature_StatementU
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_33.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSizesOfHypotheses
import Theorems.hex_4c.hex_37.Thm_Formalism_FourierDecayAlt_P_Ux6_block_index_first_val_eq
import Theorems.hex_5a.hex_62.Thm_Formalism_FourierDecayAlt_P_Ux6_block_index_middle_val_eq
import Theorems.hex_8f.hex_21.Thm_Formalism_FourierDecayAlt_P_Ux6_block_index_last_val_eq
import Theorems.hex_cf.hex_90.Thm_Formalism_FourierDecayAlt_P_Ux6_block3_apply
import Theorems.hex_85.hex_7f.Thm_Formalism_FourierDecayAlt_P_Ux6_ext_eB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.QuantumDeterminants
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Ux6
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.Ux6
theorem _root_.solution : HpkBlocks := by
  intro k j ρ
  apply ext_eB
  rintro (((a | a) | a)) (((b | b) | b)) <;>
    simp only [block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Matrix.zero_apply, G.wMat, Matrix.of_apply, Hpk, Fin.ext_iff, block_index_first_val_eq, block_index_middle_val_eq, block_index_last_val_eq,
      Fin.val_rev] <;>
    split_ifs <;> first | rfl | omega
end Formalism.FourierDecayAlt.P.Ux6
