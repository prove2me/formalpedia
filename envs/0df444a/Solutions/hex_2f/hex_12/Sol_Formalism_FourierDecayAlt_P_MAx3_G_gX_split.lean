-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.G.gX_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:24:19.627363+00:00
-- url     : https://prove2.me/submissions/ad7a4fcc-3219-46e8-b436-968553d9e718

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_b3.hex_02.Thm_Formalism_FourierDecayAlt_P_MAx3_G_apply_matrix_add
import Theorems.hex_65.hex_90.Thm_Formalism_FourierDecayAlt_P_MAx3_G_apply_matrix_smooth
import Theorems.hex_8c.hex_6e.Thm_Formalism_FourierDecayAlt_P_MAx3_G_apply_matrix_mul
import Theorems.hex_68.hex_41.Thm_Formalism_FourierDecayAlt_P_MAx3_G_frame_mem_base
import Theorems.hex_21.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx3_G_apply_matrix_pointwise

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.G
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.MAx3.G
theorem _root_.solution {l : ℕ} {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (w : List ℝ) (Y : ℝ)
    (X : Qp P.r P.TT → Iota P w.length → ℂ) (q : Qp P.r P.TT) (i : Iota P w.length) :
    gL P l L w Y X q (true, i) = wordModuleApply P (io (L.Dbi * L.R0 (Y : ℂ))) X q i +
      ∑ j, ptMat P ((frW P l L w).ee (Y : ℂ)) q i j * gL P l L w Y X q (false, j) := by
  show wordModuleApply P (g2 P l L w Y) X q i = _
  rw [g2, apply_matrix_add, apply_matrix_mul,
    apply_matrix_pointwise P ((frW P l L w).ee (Y : ℂ)) ((frame_mem_base P l hL (wordP w)).1 (Y : ℂ)) (wordModuleApply P (io (L.Di * L.Ahat (Y : ℂ))) X)
      (fun i => apply_matrix_smooth P _ X i)]
  rfl
end Formalism.FourierDecayAlt.P.MAx3.G
