-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.heis_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:15:59.060513+00:00
-- url     : https://prove2.me/submissions/9af7f6c0-cb0e-484a-a7ea-87e5ff724871

import Definitions.hex_9d.hex_3f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisMeasConjInv
import Definitions.hex_e3.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisConjInt
import Theorems.hex_d0.hex_0d.Thm_Formalism_FourierDecayAlt_P_PBH_heis_cont
import Theorems.hex_d6.hex_81.Thm_Formalism_FourierDecayAlt_P_heisenberg_subgroup_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k : ℕ}
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution (ρ : ℕ) : MeasurableEmbedding (heisT (k := k) ρ) :=
  (heis_cont ρ).measurableEmbedding (Formalism.FourierDecayAlt.P.heisenberg_subgroup_closed k ρ).1
end Formalism.FourierDecayAlt.P.PBH
