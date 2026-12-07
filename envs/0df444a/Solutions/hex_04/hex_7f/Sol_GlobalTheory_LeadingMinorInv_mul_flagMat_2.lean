-- Prove2me | solution 2 for GlobalTheory.LeadingMinorInv.mul_flagMat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:45:52.303145+00:00
-- url     : https://prove2.me/submissions/06bbeae1-be4b-44d7-b32d-3d21c5ed389d

import Mathlib
import Definitions.hex_46.hex_e5.Def_Formalism_FormalDegreeBessel_StatementG
import Definitions.hex_ac.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingMinorInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.LeadingMinorInv
open Formalism.QuantumDeterminants
theorem solution (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ)
    (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (i) (b) :
    (g * flagMat k r z) i b = (g *ᵥ fvec k r z b) i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
