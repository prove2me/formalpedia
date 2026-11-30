-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.brel_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:28:17.386672+00:00
-- url     : https://prove2.me/submissions/d6b2ab7d-16a4-419d-8a92-f2229ad8c3d6

import Definitions.hex_fd.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableEmbeddingLevM
import Definitions.hex_33.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockRelationTwistedHeight
import Theorems.hex_46.hex_7b.Thm_Formalism_FourierDecayAlt_P_PBH_arel_zero
import Theorems.hex_68.hex_3b.Thm_Formalism_FourierDecayAlt_P_PBH_arel_one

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
theorem _root_.solution : BRel T (1 : Wd.M2 (Wd.SlopeTestRemainingChoices S (Pr V))) 1 := by
  intro i j
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · exact arel_one
  · exact arel_zero
end Formalism.FourierDecayAlt.P.PBH
