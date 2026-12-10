-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.IsMH.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T00:59:39.157497+00:00
-- url     : https://prove2.me/submissions/3b94eff7-0899-4b4e-9bde-6132efcd1209

import Definitions.hex_96.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValLamOfSubset
import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G
variable {A : Type*} [CommRing A] {ι : Type*} {n : ℕ}
namespace Formalism.MainNotions.Proposition5Numerics
namespace IsMH
theorem _root_.solution {P Q : MvPolynomial (ι × Fin n) A} {δ : ι → ℕ} (hP : IsMH P δ) (hQ : IsMH Q δ) : IsMH (P + Q) δ := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hP m h
  · exact hQ m h
end IsMH
end Formalism.MainNotions.Proposition5Numerics
