-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RadAdj.int_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:15:28.657842+00:00
-- url     : https://prove2.me/submissions/3444c7f9-1184-49f9-99af-fa8ee627fef0

import Definitions.hex_21.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSCut
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_cf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RankOneEmbeddings
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_90.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedS
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_2f.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRadAdj
import Theorems.hex_d5.hex_af.Thm_Formalism_FourierDecayAlt_P_Qx5_integrable_cpt
import Theorems.hex_e4.hex_44.Thm_Formalism_FourierDecayAlt_P_Qx5_smoothLev_continuousOn
import Theorems.hex_79.hex_b9.Thm_Formalism_FourierDecayAlt_P_Qx8_slice_smooth
import Theorems.hex_65.hex_62.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_clm_apply
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RadAdj
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] {π : Q.Mx k r → (Wp →L[ℂ] Wp)} {π' : Q.Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RadAdj
theorem _root_.solution {μ : Measure (Mt k r)} (hμ : B.IsHaarOn (Q.Glev k r (Fin.last r)) μ)
    (Θ₁ Θ₂ : Q.RadSp k r z z' π π') {c : Fin r → ℂ} (hc : c ∈ OmX r) {K : Set (Q.Mx k r)} (hK : IsCompact K)
    (hKD : K ⊆ Qx5.Dp k r z z') (v : Wq)
    (h0 : ∀ g ∈ Q.Glev k r (Fin.last r), g ∉ K →
      inner ℂ ((Θ₁ : Q.Fn k r (Wq →L[ℂ] Wp)) c g v) ((Θ₂ : Q.Fn k r (Wq →L[ℂ] Wp)) c g v) = 0) :
    Integrable (fun x : Mt k r => inner ℂ ((Θ₁ : Q.Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x) v)
      ((Θ₂ : Q.Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x) v)) μ := by
  have c1 := Qx5.smoothLev_continuousOn (Qx5.slice_smooth Θ₁.2 hc)
  have c2 := Qx5.smoothLev_continuousOn (Qx5.slice_smooth Θ₂.2 hc)
  exact Qx5.integrable_cpt hμ (p := fun g => inner ℂ ((Θ₁ : Q.Fn k r (Wq →L[ℂ] Wp)) c g v)
    ((Θ₂ : Q.Fn k r (Wq →L[ℂ] Wp)) c g v)) hK hKD
    ((c1.clm_apply continuousOn_const).inner (c2.clm_apply continuousOn_const)) h0
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RadAdj
