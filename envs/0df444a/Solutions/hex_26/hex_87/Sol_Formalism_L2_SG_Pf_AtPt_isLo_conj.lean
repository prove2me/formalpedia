-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AtPt.isLo_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:51:00.64929+00:00
-- url     : https://prove2.me/submissions/6294111e-d67e-419e-8d97-4e23cf82aee8

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AtPt
open Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
variable {R : Type*} [CommRing R] {n : ℕ}
namespace Formalism.L2.SG.Pf.AtPt
theorem _root_.solution {L : Matrix (Fin n) (Fin n) R} (h : IsLo L) (d d' : Fin n → R) (hd : ∀ a, d a * d' a = 1) :
    IsLo (Matrix.diagonal d * L * Matrix.diagonal d') := by
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · rw [Matrix.mul_diagonal, Matrix.diagonal_mul, h.1, mul_one, hd]
  · rw [Matrix.mul_diagonal, Matrix.diagonal_mul, h.2 a b hab, mul_zero, zero_mul]
end Formalism.L2.SG.Pf.AtPt
