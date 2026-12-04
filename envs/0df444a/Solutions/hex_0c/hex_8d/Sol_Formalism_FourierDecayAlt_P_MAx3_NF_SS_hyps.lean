-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.NF.SS_hyps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T12:10:50.06143+00:00
-- url     : https://prove2.me/submissions/4e36da60-a9d1-4abe-8409-df96c9c9163a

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
import Theorems.hex_29.hex_64.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_fns_sc
import Theorems.hex_9d.hex_9c.Thm_Formalism_FourierDecayAlt_P_MAx1_hgi
import Theorems.hex_81.hex_0d.Thm_Formalism_FourierDecayAlt_P_MAx1_nabSS
import Theorems.hex_5a.hex_8b.Thm_Formalism_FourierDecayAlt_P_MAx1_sSScalar
import Theorems.hex_bc.hex_01.Thm_Formalism_FourierDecayAlt_P_analytic_laws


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.NF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable (P : M.Par) (L : LevelData (A P (DQ P)) P.r)
variable {P L} (hTT : 0 ≤ P.TT) (hL : IsModelLevel P (DQ P) L)
include hL
include hTT
namespace Formalism.FourierDecayAlt.P.MAx3.NF
theorem _root_.solution (i : ℕ) (hi : i ∈ Set.Icc 1 (P.k - 1)) :
    (∀ x ∈ L.fns, x * SS P (DQ P) i = SS P (DQ P) i * x) ∧ (∀ m, L.p m * SS P (DQ P) i = SS P (DQ P) i * L.p m) ∧
    (∀ m, L.pb m * SS P (DQ P) i = SS P (DQ P) i * L.pb m) ∧
    L.nab * SS P (DQ P) i = SS P (DQ P) i * L.nab - L.ζb * L.GGi * SS P (DQ P) i ∧
    L.nabs * SS P (DQ P) i = SS P (DQ P) i * L.nabs - L.ζ * L.GGi * SS P (DQ P) i := by
  have : Fact ((DQ P).Laws P.TT) := ⟨Formalism.FourierDecayAlt.P.analytic_laws P.r P.TT hTT⟩
  have hL' := hL
  obtain ⟨hp, hpb, hc, hci, hcb, hcbi, hz, hzi, hzb, hzbi, hg, hgi, hn, hns, -⟩ := hL'
  have hsc : ∀ w, sc P (DQ P) w * SS P (DQ P) i = SS P (DQ P) i * sc P (DQ P) w := fun w =>
    (Formalism.FourierDecayAlt.P.MAx1.sSScalar P (DQ P) i w).symm.eq
  have hi' : i ∈ Finset.Icc 1 (P.k - 1) := by simpa using hi
  obtain ⟨h1, h2⟩ := Formalism.FourierDecayAlt.P.MAx1.nabSS P (DQ P) i hi'
  refine ⟨fun x hx => ?_, fun m => ?_, fun m => ?_, ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := fns_sc hL x hx; exact hsc w
  · rw [hp]; exact hsc _
  · rw [hpb]; exact hsc _
  · rw [hn, hzb, hgi]; exact h1
  · rw [hns, hz, hgi]; exact h2
end Formalism.FourierDecayAlt.P.MAx3.NF
