-- Prove2me | Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
-- name    : Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-09T18:58:34.903065+00:00
-- url     : https://prove2.me/theorems/4802f155-f6be-5131-bf4c-1653328c0d9a
-- title:
--   Mem Support Sum Monomial
-- statement:
--   Definitions and structural lemmas for Mem Support Sum Monomial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MemSupportSumMonomial.lean

import Definitions.hex_96.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValLamOfSubset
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
section MH
variable {A : Type*} [CommRing A] {ι : Type*} {n : ℕ}
def IsMH (P : MvPolynomial (ι × Fin n) A) (δ : ι → ℕ) : Prop := ∀ m ∈ P.support, ∀ i, multideg m i = δ i
theorem IsMH.monomial (u : ι × Fin n →₀ ℕ) (c : A) : IsMH (MvPolynomial.monomial u c) (fun i => multideg u i) := by
  intro m hm i
  rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)]
end MH
section Tw
variable {R : Type*} [CommRing R] {ι : Type*} {n : ℕ} (LL : Letters ι) (S : Set ι) (j : Fin n)
end Tw
end Formalism.MainNotions.Proposition5Numerics


