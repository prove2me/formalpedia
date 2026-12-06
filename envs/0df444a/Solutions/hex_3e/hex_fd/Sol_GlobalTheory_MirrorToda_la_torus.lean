-- Prove2me | solution 1 for GlobalTheory.MirrorToda.la_torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:46:33.160523+00:00
-- url     : https://prove2.me/submissions/04dbdf2d-c5c8-44d7-a0d3-35b2a3583bbe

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
import Theorems.hex_21.hex_e3.Thm_GlobalTheory_MirrorToda_wCell_glev
import Theorems.hex_93.hex_6f.Thm_GlobalTheory_MirrorToda_torus_star
import Theorems.hex_db.hex_b5.Thm_Formalism_FourierDecayAlt_P_PBN_MC_La_apply
import Theorems.hex_ab.hex_ec.Thm_Formalism_FourierDecayAlt_P_PBN_MC_posL_cI
import Theorems.hex_db.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx5_ev_E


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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k r : ℕ} {D : Set (Mx k r)}
namespace GlobalTheory.MirrorToda
theorem _root_.solution (hD : IsOpen D) (v : VS k r 0 D E) {g : Mx k r} (hg : g ∈ Glev k r (Fin.last r))
    {c : Fin r → ℂ} (hc : c ∈ OmX r) (hW : wCell k r (Fin.last r) c * g ∈ D) (l : Fin r) (x : SA E hD) :
    La hD v (wCell k r (Fin.last r) c * g) (EA hD (esI k r l) (esI k r l) * x) =
      -pbOp l (fun c' => La hD v (wCell k r (Fin.last r) c' * g) x) c := by
  rw [La_apply]
  change ((Eh hD (cI (esI k r l)) (cI (esI k r l)) ((x : Module.End ℂ (VS k r 0 D E)) v) : VS k r 0 D E) :
    Mx k r → E) _ = _
  rw [ev_E hD _ _ _ ⟨wCell_glev hc hg, hW⟩, posL_cI]
  exact torus_star D _ hD ((x : Module.End ℂ (VS k r 0 D E)) v).2.1 c hc g hg hW l
end GlobalTheory.MirrorToda
