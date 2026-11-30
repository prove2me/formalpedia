-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx7.upper_from_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:29:10.180963+00:00
-- url     : https://prove2.me/submissions/c6bd2dc2-9ab8-4b02-93d7-378b5df37806

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_31.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RttUpperRelationsFromDescent
import Theorems.hex_bd.hex_19.Thm_Formalism_FourierDecayAlt_P_Qx7_rtt_generic
import Theorems.hex_c8.hex_7c.Thm_Formalism_FourierDecayAlt_P_Qx7_polyAt_continuous
import Theorems.hex_ab.hex_a5.Thm_Formalism_FourierDecayAlt_P_Qx7_polyAt_tL
import Theorems.hex_80.hex_3c.Thm_Formalism_FourierDecayAlt_P_Qx7_cont_inner
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx7
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.Qx7
theorem _root_.solution : Formalism.FourierDecayAlt.Q.RTTUpperFromSteps := by
  intro hCS hRS hCC hTP _ _ hInd hLead _ k r l Wp Wq _ _ _ _ z z' π π' D hz hz' hD J hJ g hg u v a b c d
  have hP : ∀ (y : ℂ) (p q : Fin 2), tL k r z z' l.succ y p q J ∈ FFl k r z z' π π' l.succ D :=
    fun y p q => hTP Wp Wq k r z z' π π' l.succ D y p q hz hz' hD J hJ
  have c1 : ∀ (p q p' q' : Fin 2),
      Continuous (fun u' => tL k r z z' l.succ u' p q (tL k r z z' l.succ v p' q' J) g) := fun p q p' q' =>
    polyAt_continuous (polyAt_tL hLead z z' l.succ hz hz' hD.1 (hP v p' q').1 hg p q)
  have c2 : ∀ (p q p' q' : Fin 2),
      Continuous (fun u' => tL k r z z' l.succ v p q (tL k r z z' l.succ u' p' q' J) g) := fun p q p' q' =>
    cont_inner hLead z z' l.succ hz hz' hD.1 hJ.1 p' q' (fun y => (hP y p' q').1) hg v p q
  have hcont : Continuous (fun u' => xAB k r z z' l.succ J g v u' (a, c) (b, d)) :=
    ((continuous_id.sub continuous_const).smul ((c1 a b c d).sub (c2 c d a b))).sub ((c1 c b a d).sub (c2 c b a d))
  have hcl : IsClosed {u' : ℂ | xAB k r z z' l.succ J g v u' (a, c) (b, d) = 0} := isClosed_eq hcont continuous_const
  have hsub : {u' : ℂ | u' ≠ v + 1} ⊆ {u' : ℂ | xAB k r z z' l.succ J g v u' (a, c) (b, d) = 0} := fun u' hu' =>
    rtt_generic hCS hRS hCC hTP hInd k r l z z' π π' D hz hz' hD J hJ g hg v u' hu' (a, c) (b, d)
  have hden : Dense {u' : ℂ | u' ≠ v + 1} := dense_compl_singleton (v + 1)
  have h0 : xAB k r z z' l.succ J g v u (a, c) (b, d) = 0 :=
    (closure_minimal hsub hcl) (hden.closure_eq ▸ Set.mem_univ u)
  exact sub_eq_zero.1 h0
end Formalism.FourierDecayAlt.P.Qx7
