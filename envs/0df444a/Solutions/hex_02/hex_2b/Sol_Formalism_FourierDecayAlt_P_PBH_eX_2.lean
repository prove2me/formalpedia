-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBH.eX
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:39:25.108992+00:00
-- url     : https://prove2.me/submissions/3d78a1c5-11cc-42fd-bf9b-01b9440de01f

import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Definitions.hex_fd.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LinearFormRadicalRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
variable {k : ℕ}
theorem solution {n ρ' : ℕ} (p : Fin (2 * (n + ρ') + k + 1)) (hp : p.val < n) :
    U.eB k n ρ' (Sum.inl (Sum.inl ⟨p.val, hp⟩)) = p := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
