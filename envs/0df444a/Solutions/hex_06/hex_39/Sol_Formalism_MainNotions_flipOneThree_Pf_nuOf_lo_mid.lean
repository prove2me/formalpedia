-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.nuOf_lo_mid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:22:37.153278+00:00
-- url     : https://prove2.me/submissions/420e7991-be26-4175-bce6-51ef2d7bd9a6

import Definitions.hex_13.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
import Definitions.hex_de.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsIffIntegral
import Definitions.hex_75.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_NuOfLoZero
import Theorems.hex_5a.hex_2b.Thm_Formalism_MainNotions_flipOneThree_Pf_lam_mid_bd
import Theorems.hex_ab.hex_0c.Thm_Formalism_MainNotions_flipOneThree_Pf_lo_last
import Theorems.hex_93.hex_9b.Thm_Formalism_MainNotions_flipOneThree_Pf_lo_mid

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
include h0 hl hmid
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (j : Fin mm) :
    ((nuOf (lam - wtPQ (mm + 1) P Q) (midI mm j) : ℕ) : ℤ) = lam (midI mm j) + ccl := by
  have := lam_mid_bd mm ccl lam hmid j
  unfold nuOf
  rw [lo_mid mm ccl P Q lam h0 hl, lo_last mm ccl P Q lam h0 hl]
  omega
end Formalism.MainNotions.flipOneThree.Pf
