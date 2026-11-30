-- Prove2me | Definitions.hex_dc.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralGeneratorsPreserveLattice
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralGeneratorsPreserveLattice
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:19:43.237649+00:00
-- url     : https://prove2.me/theorems/dcb88ea3-0155-55d3-841d-d670a3343128
-- title:
--   Integral Generators Preserve Lattice
-- statement:
--   Definitions and structural lemmas for Integral Generators Preserve Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IntegralGeneratorsPreserveLattice.lean

import Definitions.hex_4a.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolarizationDividedPowerMonomial
import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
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
structure MonomialGradedLattice (p : ℕ) {K : Type} [Field K] {σ : Type} (Q : MvPolynomial σ K → Prop) : Prop where
  zero : Q 0
  add : ∀ F G, Q F → Q G → Q (F + G)
  lin : ∀ u : MvPolynomial σ K →ₗ[K] MvPolynomial σ K,
    (∀ m c, Q (monomial m c) → Q (u (monomial m c))) → ∀ F, Q F → Q (u F)
  step : ∀ (m m' : σ →₀ ℕ) (c : K) (z : ℤ), Q (monomial m c) →
    (z = 0 ∨ padicValNat p (expFact m) ≤ 2 * padicValInt p z + padicValNat p (expFact m')) →
    Q (monomial m' (c * (z : K)))
section
variable {K : Type} [Field K] [CharZero K] {σ : Type}
end
section
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] {n : ℕ}
open Classical in

def letterPolarization (K : Type) [Field K] {ι : Type} {n : ℕ} (LL : Letters ι) (S : Set ι) (a b : Fin n) (l : ι) :
    Module.End K (MvPolynomial (ι × Fin n) K) :=
  if l ∈ S then (if LL.vec l then polarizationOperator K (l, a) (l, b) else -(polarizationOperator K (l, b) (l, a))) else 0
end
end Formalism.MainNotions.G.GLWeightTheory


