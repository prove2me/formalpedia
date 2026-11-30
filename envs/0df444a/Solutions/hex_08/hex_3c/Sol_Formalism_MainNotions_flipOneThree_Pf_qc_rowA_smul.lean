-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.qc_rowA_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:18:59.414707+00:00
-- url     : https://prove2.me/submissions/d08bdead-8d5a-4086-b94e-a1a08a0b6f55

import Definitions.hex_02.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DerivativeRepresentation
import Definitions.hex_08.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_InitialMinorLiftFirstEntry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {K : Type} [CommRing K] {k n : ℕ} (a : Fin k) (c : K) (f : MvPolynomial (Fin k × Fin n) K) (d : ℕ)
    (hf : RowA a f d) : RowA a (c • f) d := by
  intro u hu
  rw [coeff_smul] at hu
  exact hf u (fun h => hu (by rw [h, smul_zero]))
end Formalism.MainNotions.flipOneThree.Pf
