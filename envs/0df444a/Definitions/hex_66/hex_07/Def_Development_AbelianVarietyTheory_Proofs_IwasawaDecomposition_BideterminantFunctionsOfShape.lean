-- Prove2me | Definitions.hex_66.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BideterminantFunctionsOfShape
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BideterminantFunctionsOfShape
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:30:52.914052+00:00
-- url     : https://prove2.me/theorems/6607445d-2f67-496f-ba6d-559f59629cd4
-- title:
--   Bideterminant Functions Of Shape
-- statement:
--   Definitions and structural lemmas for Bideterminant Functions Of Shape, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BideterminantFunctionsOfShape.lean

import Mathlib
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.CanonicalSurjection
open MvPolynomial
def bideterminantFunctionsOfShape (K : Type) [CommRing K] (N : ℕ) (ν : Fin N → ℕ) : Set (Matrix (Fin N) (Fin N) K → K) :=
  {g | ∃ (Kc : ℕ) (sz : Fin Kc → ℕ) (hsz : ∀ k, sz k ≤ N) (I : ∀ k, Fin (sz k) → Fin N),
    Formalism.GradedWeylDivisibility.shapeDeg sz = ν ∧ (∀ k, StrictMono (I k)) ∧
      g = fun Y => eval (fun v : Fin N × Fin N => Y v.1 v.2) (Formalism.GradedWeylDivisibility.bideterminant K sz hsz I)}
end GlobalTheory.Mem.CanonicalSurjection


