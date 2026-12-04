-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.LT.thetaJ_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:42:00.796815+00:00
-- url     : https://prove2.me/submissions/98225f36-09e1-4670-8774-416553eb7c8d

import Definitions.hex_67.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_JA_LocLemmas
import Definitions.hex_b7.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStable2
import Definitions.hex_8c.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjCont
import Definitions.hex_04.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointLeibnizExpansion
import Definitions.hex_6a.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfExhaustOfAvgCutoff
import Definitions.hex_a9.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableGerm
import Definitions.hex_61.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGCut
import Definitions.hex_50.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocToolsTheta
import Theorems.hex_cb.hex_3c.Thm_Formalism_FourierDecayAlt_P_CutMP_jdc_om_sub_gpos
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e0.hex_6b.Thm_Formalism_FourierDecayAlt_P_orbital_commutes_on_open_set


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.LT
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.JA.LT
theorem _root_.solution {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq)
    (Θ : B.DiffOp k r Wp Wq) (A : ℝ) (F : B.Mat k r → (Wq →L[ℂ] Wp))
    (hT : Formalism.FourierDecayAlt.P.WeakThresholdClauses.WeakDominationThreshold k r A (B.opOrder Θ)) (hC : B.Commutes Bs (B.GPos Bs) Θ) (hFA : B.InCC A (B.opOrder Θ) F) :
    ∀ g ∈ JF.Om k r Bs.z Bs.z', B.opApply Θ (B.JF Bs F) g = B.JF Bs (B.opApply Θ F) g := by
  have hOmG : JF.Om k r Bs.z Bs.z' ⊆ B.GPos Bs := jdc_om_sub_gpos Bs
  have hCOm : B.Commutes Bs (JF.Om k r Bs.z Bs.z') Θ := fun p hp f' hf' g hg => hC p hp f' hf' g (hOmG hg)
  exact fun g hg => Formalism.FourierDecayAlt.P.orbital_commutes_on_open_set _ _ _ _ Bs A (B.opOrder Θ) F Θ _ subset_rfl le_rfl hT hFA hCOm g hg
end Formalism.FourierDecayAlt.P.CutMP.JA.LT
