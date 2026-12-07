-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.A5x9.grp_mem_PPsub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:08:22.032532+00:00
-- url     : https://prove2.me/submissions/13c9a04b-9d20-4a64-a844-14fe8e4ddc53

import Definitions.hex_ab.hex_83.Def_Formalism_HermitianCurvature_BlockKernelPropertiesOfSteps
import Definitions.hex_68.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ColumnOperationTripleForm
import Definitions.hex_79.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CharacterOrthogonalityDual
import Definitions.hex_b4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelQuotientFinite
import Definitions.hex_08.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LatticeAverageIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.DoubleCosetMeasures Formalism.FourierDecayAlt.A5 Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.A5x9
noncomputable section
variable {K : Type} [CommRing K] (R : Subring K) (k : ℕ)
theorem solution {N : ℕ} (u : upUniG K N) :
    u ∈ PPsub R k N ↔ IsPP R k ((u : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
