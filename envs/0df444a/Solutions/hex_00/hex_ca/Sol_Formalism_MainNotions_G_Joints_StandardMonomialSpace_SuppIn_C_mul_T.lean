-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.SuppIn.C_mul_T
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:04:28.654327+00:00
-- url     : https://prove2.me/submissions/444ac8f3-8155-4b16-b91c-e2db6b0c37f1

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
variable {R : Type} [CommRing R]
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
namespace SuppIn
theorem _root_.solution {n : ℕ} {s : Set ℤ} (a : GLCoord R n) (k : ℤ) (hk : k ∈ s) :
    SuppIn s (LaurentPolynomial.C a * LaurentPolynomial.T k) := by
  intro m h
  have := LaurentPolynomial.support_C_mul_T a k (Finsupp.mem_support_iff.mpr h)
  rw [Finset.mem_singleton] at this
  rwa [this]
end SuppIn
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
