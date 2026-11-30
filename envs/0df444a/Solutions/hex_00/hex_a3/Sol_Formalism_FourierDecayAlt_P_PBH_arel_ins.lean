-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.arel_ins
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:38:55.826148+00:00
-- url     : https://prove2.me/submissions/59aa71c9-bab4-4fea-89d8-302288189c15

import Definitions.hex_fd.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableEmbeddingLevM
import Definitions.hex_33.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockRelationTwistedHeight
import Theorems.hex_3b.hex_5c.Thm_Formalism_FourierDecayAlt_P_PBH_arel_mul
import Theorems.hex_8e.hex_ac.Thm_Formalism_FourierDecayAlt_P_PBH_arel_sum
import Theorems.hex_de.hex_a5.Thm_Formalism_FourierDecayAlt_P_PBH_arel_eU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {T : V →ₗ[ℂ] V'}
  {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution (a : S) {M : Wd.M2 (Wd.SlopeTestRemainingChoices S (Pr V))} {M' : Wd.M2 (Wd.SlopeTestRemainingChoices S (Pr V'))} (hM : BRel T M M') :
    ARel T (Wd.ins a M) (Wd.ins a M') := by
  unfold Wd.ins
  exact arel_sum _ fun i _ => arel_sum _ fun j _ => arel_mul (arel_eU a i j) (hM i j)
end Formalism.FourierDecayAlt.P.PBH
