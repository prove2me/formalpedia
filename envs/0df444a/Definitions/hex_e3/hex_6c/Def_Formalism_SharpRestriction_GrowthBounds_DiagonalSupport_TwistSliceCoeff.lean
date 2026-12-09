-- Prove2me | Definitions.hex_e3.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwistSliceCoeff
-- name    : Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwistSliceCoeff
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-09T20:41:36.989606+00:00
-- url     : https://prove2.me/theorems/e36c5c5f-2a43-5d6b-ae95-a3b78c3e6e03
-- title:
--   Twist Slice Coeff
-- statement:
--   Definitions and structural lemmas for Twist Slice Coeff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/TwistSliceCoeff.lean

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
namespace Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G
section Sl
variable {ι : Type*} {n : ℕ} (T : Set ι)
def offT (mo : ι × Fin n →₀ ℕ) : ι × Fin n →₀ ℕ := mo.filter fun v => v.1 ∉ T
def onT (mo : ι × Fin n →₀ ℕ) : ι × Fin n →₀ ℕ := mo.filter fun v => v.1 ∈ T
end Sl
def sliceT {R : Type*} [CommRing R] {ι : Type*} {n : ℕ} (T : Set ι) (F : MvPolynomial (ι × Fin n) R)
    (M : ι × Fin n →₀ ℕ) : MvPolynomial (ι × Fin n) R :=
  ∑ mo ∈ F.support.filter (fun mo => offT T mo = M), monomial (onT T mo) (F.coeff mo)
section Sl2
variable {R : Type*} [CommRing R] {ι : Type*} {n : ℕ} (T : Set ι) (F : MvPolynomial (ι × Fin n) R)
variable (LL : Letters ι) (S : Set ι) (j : Fin n)
end Sl2
end Formalism.MainNotions.Proposition5Numerics


