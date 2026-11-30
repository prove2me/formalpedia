-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.rel_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:54:14.463494+00:00
-- url     : https://prove2.me/submissions/d4bb8855-7922-46db-9807-0c6822f4deb5

import Definitions.hex_9f.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftVectorZeroBlock
import Definitions.hex_3b.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MrelConjTranspose
import Theorems.hex_da.hex_5e.Thm_Formalism_FourierDecayAlt_P_PBH_rel_mul
import Theorems.hex_03.hex_7a.Thm_Formalism_FourierDecayAlt_P_PBH_rel_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ}
variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
variable {T : V →ₗ[ℂ] V'}
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution (s : ℂ) {A : Pr V} {A' : Pr V'} (hA : Rel T A A') : Rel T (s • A) (s • A') := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact rel_mul (rel_algebraMap s) hA
end Formalism.FourierDecayAlt.P.PBH
