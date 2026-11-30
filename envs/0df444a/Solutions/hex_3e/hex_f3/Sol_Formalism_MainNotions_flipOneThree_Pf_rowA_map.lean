-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.rowA_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:20:34.66697+00:00
-- url     : https://prove2.me/submissions/a445d3f4-f74f-4e0a-b4fb-d10525618799

import Definitions.hex_13.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
import Definitions.hex_de.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsIffIntegral
import Definitions.hex_75.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_NuOfLoZero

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
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {k n : ℕ} (a : Fin k)
    (f : MvPolynomial (Fin k × Fin n) A) (d : ℕ) (hf : RowA a f d) : RowA a (map φ f) d := by
  intro u hu
  rw [coeff_map] at hu
  exact hf u (fun h => hu (by rw [h, map_zero]))
end Formalism.MainNotions.flipOneThree.Pf
