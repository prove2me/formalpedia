-- Prove2me | solution 2 for GlobalTheory.MirrorToda.pbOp_csmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:27:46.094977+00:00
-- url     : https://prove2.me/submissions/fe0490d8-83f8-4f7a-9b41-d22a7a3c4d2d

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_03.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumMinorSumPolynomialOperator
import Definitions.hex_62.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RootVectorActionCutoff
import Definitions.hex_e0.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellMulVecBasis
import Definitions.hex_67.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGHeadV
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseIndexConstantInjective
import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Definitions.hex_68.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVOfEq
import Definitions.hex_db.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLFrozen
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_b7.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftClosedUnderOperations
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_05.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MirrorTodaRadialOperatorPolynomialCoefficientLif
import Theorems.hex_c8.hex_fd.Thm_Formalism_FourierDecayAlt_P_Qx6_opL_dir
import Theorems.hex_05.hex_be.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_const_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.MirrorToda
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.PBN Formalism.FourierDecayAlt.P.PBN.MC Formalism.FourierDecayAlt.C3
open Formalism.FourierDecayAlt.P.PBG (Emir ep rv)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {D : Set (Mx k r)}
namespace GlobalTheory.MirrorToda
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : ℂ) (l : Fin r) {H : (Fin r → ℂ) → E}
    {c : Fin r → ℂ} (hH : DifferentiableAt ℝ H c) : pbOp l (fun c' => s • H c') c = s • pbOp l H c :=
  Formalism.FourierDecayAlt.P.Qx6.opL_dir l 3 s (hH.const_smul s) hH (Filter.Eventually.of_forall fun _ => rfl)
end GlobalTheory.MirrorToda
