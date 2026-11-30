-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.EtaleIntegralityFacts.DB.prodQ
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T22:00:27.751709+00:00
-- url     : https://prove2.me/submissions/e860f254-d9cb-4591-801d-9ecd6410ef90

import Definitions.hex_52.hex_3f.Def_Formalism_HermitianCurvature_StatementG
import Definitions.hex_fa.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhaseFunctionCriticalPoints
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_6e.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AffineChangeOfVariables
import Definitions.hex_75.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RemainderNormLeStrictUpper
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_bd.hex_ef.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardCharacterExists
import Definitions.hex_ff.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FourierUniquenessMirabolic
import Definitions.hex_db.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeakApproximationGL
import Definitions.hex_89.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WhittakerVanishingImpliesZero
import Definitions.hex_d3.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CuspidalIrreducibleSubrep
import Definitions.hex_69.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhaseFunctionDerivatives
import Definitions.hex_fc.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EtaleIntegralityFacts
import Theorems.hex_67.hex_1a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_const
import Theorems.hex_b7.hex_f0.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mulQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.EtaleIntegralityFacts
open Formalism.FourierDecayAlt.G Matrix Filter Topology
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
namespace Formalism.FourierDecayAlt.P.EtaleIntegralityFacts
namespace DB
theorem _root_.solution {ι : Type*} [DecidableEq ι] {q : ℕ} {f : ι → E → ℂ} {u : E} {Q P : ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, DB q (f i) u (Q ^ 1) P) (hP : 0 ≤ P) (h2 : (2 : ℝ) ^ q ≤ Q) :
    DB q (fun v => ∏ i ∈ s, f i v) u (Q ^ (2 * s.card)) P := by
  induction s using Finset.induction_on with
  | empty => simpa using DB.const q (1 : ℂ) u (S := 1) (by simp) hP
  | insert a s ha ih =>
    have h1 := (h a (Finset.mem_insert_self a s)).mulQ (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) hP h2
    have e : 1 + 2 * s.card + 1 = 2 * (insert a s).card := by
      rw [Finset.card_insert_of_notMem ha]; ring
    rw [e] at h1
    simpa [Finset.prod_insert ha] using h1
end DB
end Formalism.FourierDecayAlt.P.EtaleIntegralityFacts
