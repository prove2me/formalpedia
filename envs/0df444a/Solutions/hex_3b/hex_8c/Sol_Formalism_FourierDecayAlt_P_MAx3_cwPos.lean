-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.cwPos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T12:09:49.912918+00:00
-- url     : https://prove2.me/submissions/6263371b-86d9-4a5e-874c-c2022e1ad077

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
import Theorems.hex_3e.hex_37.Thm_Formalism_FourierDecayAlt_P_MAx2_mem_wordP
import Theorems.hex_15.hex_c0.Thm_Formalism_FourierDecayAlt_P_MAx2_pairwise_wordP
import Theorems.hex_4b.hex_6c.Thm_Formalism_FourierDecayAlt_P_boxes_fit
import Theorems.hex_12.hex_f1.Thm_Formalism_FourierDecayAlt_P_cPos_true
import Theorems.hex_19.hex_0d.Thm_Formalism_FourierDecayAlt_P_c_pos_truncated
import Theorems.hex_aa.hex_91.Thm_Formalism_FourierDecayAlt_P_interlacing_sign
import Theorems.hex_d2.hex_a7.Thm_Formalism_FourierDecayAlt_P_q_positive_interlacing
import Theorems.hex_d4.hex_ca.Thm_Formalism_FourierDecayAlt_P_q_positive_shift
import Theorems.hex_2b.hex_8f.Thm_Formalism_FourierDecayAlt_P_types_interlace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA MeasureTheory Formalism.FourierDecayAlt.Fr
namespace Formalism.FourierDecayAlt.P.MAx3
theorem _root_.solution (P : M.Par) (l : ℕ) (L : R.LevelData (A P (DQ P)) P.r) (j : M.Ty P → SmQ P.r P.TT)
    (lam : Fin (P.k + 2 * P.r + 1) → ℝ) (α β Lb : ℝ) (c : LE.Cut) (Ntot : ℕ)
    (hH : Hyps P l L j lam α β Lb Ntot) (w : List ℝ) (hw : (sysQ P l L j lam α β Lb c Ntot).OnBoxes w)
    (hlen : w.length ≤ Ntot) (i : Iota P w.length) :
    0 < (cs (M.x0 P l (ixOf P w.length i).2) (M.qC P) (wordP w) (ixOf P w.length i).1).re := by
  obtain ⟨⟨hOK, hl1, hlk, _, hu, hu', hαβ, hcut⟩, _, _, _, _, _, hL2, _, h6⟩ := hH
  have hBF := Formalism.FourierDecayAlt.P.boxes_fit (sysQ P l L j lam α β Lb c Ntot) hL2 h6
  have hAdm := hBF.2.2 w hw hlen
  have hYI : ∀ Y ∈ w, Y ∈ Set.Icc α β := fun Y hY => hAdm.1 (true, Y) (List.mem_map.2 ⟨Y, hY, rfl⟩)
  have hpw : w.Pairwise fun Y Y' => 2 < |Y - Y'| := by
    have h2 := hAdm.2
    unfold LE.plus at h2
    rw [List.pairwise_map] at h2
    exact h2
  have hcutw : ∀ a ∈ wordP w, a.pt.im = 0 ∧ I.OnCut P.u P.u' l a.pt.re := by
    intro a ha
    obtain ⟨Y', hY', e⟩ := MAx2.mem_wordP ha
    rw [e]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact hcut _ (hYI _ hY')⟩
  have hπ := Formalism.FourierDecayAlt.P.types_interlace P hOK (ixOf P w.length i).2
  have hpos := Formalism.FourierDecayAlt.P.c_pos_truncated Formalism.FourierDecayAlt.P.interlacing_sign Formalism.FourierDecayAlt.P.q_positive_interlacing
    Formalism.FourierDecayAlt.P.q_positive_shift Formalism.FourierDecayAlt.P.cPos_true (Fin w.length) P.k P.u P.u'
    (M.rho P (ixOf P w.length i).2) l P.T P.T' (wordP w) hl1 hlk hπ hOK.T_pos hOK.T'_pos hcutw
    (MAx2.pairwise_wordP hpw) (ixOf P w.length i).1
  exact hpos.1
end Formalism.FourierDecayAlt.P.MAx3
