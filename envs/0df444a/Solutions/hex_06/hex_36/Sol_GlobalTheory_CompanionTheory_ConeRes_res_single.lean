-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeRes.res_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:18:34.957876+00:00
-- url     : https://prove2.me/submissions/79336935-3bee-443f-95d2-1b8076853a78

import Mathlib
import Definitions.hex_6e.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LaurentPartialDerivationUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeRes
open AddMonoidAlgebra
variable {K : Type} [Field K] {d : ℕ}
namespace GlobalTheory.CompanionTheory.ConeRes
theorem _root_.solution (m : Fin d →₀ ℤ) (c : K) :
    res K d (single m c) = if m = -(∑ j : Fin d, Finsupp.single j 1) then c else 0 := by
  simp [res, Finsupp.single_apply]
end GlobalTheory.CompanionTheory.ConeRes
