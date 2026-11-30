-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.nuOf_lo_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:24:55.337104+00:00
-- url     : https://prove2.me/submissions/83ef7ce3-c79a-4f53-8787-e3f0af668c51

import Definitions.hex_13.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
import Definitions.hex_de.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsIffIntegral
import Definitions.hex_75.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_NuOfLoZero
import Theorems.hex_bf.hex_fd.Thm_Formalism_MainNotions_flipOneThree_Pf_lo_zero
import Theorems.hex_ab.hex_0c.Thm_Formalism_MainNotions_flipOneThree_Pf_lo_last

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
variable (mm ccl P Q : ℕ) (lam : Fin (mm + 1 + 1) → ℤ) (h0 : lam 0 = (P : ℤ) + ccl)
  (hl : lam (Fin.last (mm + 1)) = -((Q : ℤ) + ccl))
  (hmid : ∀ i : Fin (mm + 1 + 1), 0 < i.val → i.val < mm + 1 → |lam i| ≤ ccl)
include h0 hl
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution : nuOf (lam - wtPQ (mm + 1) P Q) 0 = 2 * ccl := by
  unfold nuOf
  rw [lo_zero mm ccl P Q lam h0 hl, lo_last mm ccl P Q lam h0 hl]
  omega
end Formalism.MainNotions.flipOneThree.Pf
