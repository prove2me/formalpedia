-- Prove2me | Definitions.hex_66.hex_d9.Def_CompanionTheory_AutomorphicTheory_DiscreteGroupWaves_NFTopSq
-- name    : CompanionTheory_AutomorphicTheory_DiscreteGroupWaves_NFTopSq
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T15:16:29.007953+00:00
-- url     : https://prove2.me/theorems/66d91355-51b1-52b7-bc21-8e093a8d1ea2
-- title:
--   NFTop Sq
-- statement:
--   Definitions and structural lemmas for NFTop Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/DiscreteGroupWaves/NFTopSq.lean

import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_03.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLemB
import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_14.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaCompactSupport
import Definitions.hex_ba.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBTAsm
import Definitions.hex_75.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceContOn
import Definitions.hex_2a.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCellsOfParts
import Definitions.hex_39.hex_58.Def_CompanionTheory_AutomorphicTheory_DiscreteGroupWaves_IntegralEqOfSqrtCauchy
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_3b.hex_27.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace CompanionTheory.NFCpt
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Filter Topology MeasureTheory
noncomputable section
open Classical
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
abbrev SqIx (P : M.Par) (w : List C.Letter) : Type := Option (Wd.Ix (Fin w.length) × M.Ty P)
def sqW (p : KB.Pl P Wp Wq) (w : List C.Letter) (γ : C.LPt) : SqIx P w → ℝ
  | none => if w = [] then Real.sqrt (TBB.nPt P.k P.r (TBB.TTp p) γ) else 0
  | some q => if w = [] then 0 else
      Real.sqrt (TBB.nPt P.k P.r (TBB.TTp p) γ) * Top.dH P p.l0 (TBB.TTp p) w γ q.1 q.2
def sqX (p : KB.Pl P Wp Wq) (H : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (w : List C.Letter) (γ : C.LPt) :
    SqIx P w → (Wq →L[ℂ] Wp)
  | none => p.V H γ
  | some q => (p.TP.E q.2).comp (p.V (p.Θ.Θ w q.1 H) γ)
end
end CompanionTheory.NFCpt


