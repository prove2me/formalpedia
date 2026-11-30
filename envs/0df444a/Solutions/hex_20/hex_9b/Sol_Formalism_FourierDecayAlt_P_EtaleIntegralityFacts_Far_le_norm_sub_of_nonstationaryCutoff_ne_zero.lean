-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.EtaleIntegralityFacts.Far.le_norm_sub_of_nonstationaryCutoff_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T22:10:09.095059+00:00
-- url     : https://prove2.me/submissions/768186fa-b688-4631-8443-f4f288f79084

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
import Theorems.hex_a4.hex_69.Thm_Formalism_FourierDecayAlt_P_critical_cutoff_spec
import Theorems.hex_be.hex_6a.Thm_Formalism_FourierDecayAlt_P_root_set_characterization


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.EtaleIntegralityFacts Formalism.FourierDecayAlt.P.EtaleIntegralityFacts.Far
open Formalism.FourierDecayAlt.G Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.EtaleIntegralityFacts Matrix Filter Topology
noncomputable section
namespace Formalism.FourierDecayAlt.P.EtaleIntegralityFacts.Far
theorem _root_.solution (m : ℕ) (Kc : Set ℂ) (δ : ℝ) (hδ : SmallDelta m Kc δ) (D : ℂ) (hD : D ∈ Kc)
    (x : Fin (m + 1) → ℂ) (h : farCut m δ D x ≠ 0) (z : ℂ) (hz : z ^ (m + 2) = (-1) ^ (m + 3) * D) :
    δ ≤ ‖x - fun _ => z‖ := by
  by_contra hlt
  have hlt' := not_le.1 hlt
  apply h
  have hspec := critical_cutoff_spec m δ hδ.1
  have h1 : critCut δ z x = 1 := (hspec.1 z x).2.2.1 hlt'.le
  have hzmem : z ∈ rootSet (m + 2) ((-1) ^ (m + 3) * D) :=
    ((root_set_characterization (m + 2) _ (by omega)).1 z).2 hz
  have hsum : ∑ z' ∈ rootSet (m + 2) ((-1) ^ (m + 3) * D), critCut δ z' x = critCut δ z x := by
    refine Finset.sum_eq_single z (fun z' hz' hne => ?_) (fun hn => absurd hzmem hn)
    have hz'' := ((root_set_characterization (m + 2) _ (by omega)).1 z').1 hz'
    exact hspec.2.2 z z' x (by rw [hz, hz'']) (Ne.symm hne) (hδ.2 D hD z hz) (by rw [h1]; exact one_ne_zero)
  unfold farCut
  rw [hsum, h1, sub_self]
end Formalism.FourierDecayAlt.P.EtaleIntegralityFacts.Far
