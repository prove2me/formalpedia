-- Prove2me | Definitions.hex_b9.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightEntryRestrictionMem
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightEntryRestrictionMem
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:37:12.740752+00:00
-- url     : https://prove2.me/theorems/b9aacdc6-cced-5f71-a8c2-bdfb24dfd41d
-- title:
--   Weight Entry Restriction Mem
-- statement:
--   Definitions and structural lemmas for Weight Entry Restriction Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightEntryRestrictionMem.lean

import Definitions.hex_18.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LaurentDegreesSubstitutionSubset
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
def binomialFunctions : AddSubgroup (ℤ → ℤ) := AddSubgroup.closure (Set.range fun k : ℕ => fun w : ℤ => Ring.choose w k)
section graded
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ} (LL : Letters ι) (S : Set ι)
def diagonalMultiplier (a : Fin n) (f : ℤ → ℤ) (x : MvPolynomial (ι × Fin n) R) : MvPolynomial (ι × Fin n) R :=
  ∑ m ∈ x.support, monomial m (x.coeff m * ((f (wtS LL S m a) : ℤ) : R))
open Classical in

def monomialRestriction (q : (ι × Fin n →₀ ℕ) → Prop) (x : MvPolynomial (ι × Fin n) R) : MvPolynomial (ι × Fin n) R :=
  ∑ m ∈ x.support.filter q, monomial m (x.coeff m)
end graded
end Formalism.MainNotions.G.GLWeightTheory


