-- Prove2me | Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_V2conSumApply
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_V2conSumApply
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:00:23.307502+00:00
-- url     : https://prove2.me/theorems/49ae5d5e-2c88-5659-bf86-483d4e28ede2
-- title:
--   V2con Sum Apply
-- statement:
--   Definitions and structural lemmas for V2con Sum Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/V2conSumApply.lean

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Classical in

def letterPolarizationDerivation (R : Type*) [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ} (LL : Letters ι) (S : Set ι) (a b : Fin n) :
    Derivation R (MvPolynomial (ι × Fin n) R) (MvPolynomial (ι × Fin n) R) :=
  ∑ l : ι,
    if l ∈ S then
      (if LL.vec l then (X (l, a) : MvPolynomial (ι × Fin n) R) • pderiv (l, b)
       else -((X (l, b) : MvPolynomial (ι × Fin n) R) • pderiv (l, a)))
    else 0
end Formalism.MainNotions.G.GLWeightTheory


