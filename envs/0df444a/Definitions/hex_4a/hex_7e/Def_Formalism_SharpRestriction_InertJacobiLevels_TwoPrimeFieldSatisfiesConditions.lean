-- Prove2me | Definitions.hex_4a.hex_7e.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldSatisfiesConditions
-- name    : Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldSatisfiesConditions
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:14:29.969441+00:00
-- url     : https://prove2.me/theorems/4a7eb9ea-68af-54b8-9781-62636498ccf3
-- title:
--   Two Prime Field Satisfies Conditions
-- statement:
--   Definitions and structural lemmas for Two Prime Field Satisfies Conditions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldSatisfiesConditions.lean

import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField IsDedekindDomain
open scoped Pointwise
structure HostOk (x eps Cp : ℝ) {R : Ranks} (H : Host R) : Prop where
  good : QDGood x eps H.q H.d
  split_tie : ⌊x ^ (eps / 5)⌋₊ ≤ H.splitBound
  g_win : ∀ i, Yof R x eps ≤ (H.g i : ℝ) ∧ (H.g i : ℝ) ≤ 2 * Yof R x eps
  g_norm : ∀ i, ∃ π : 𝓞 H.E, (π : H.E) ∈ H.K ∧ (π : H.E) * H.conj (π : H.E) = (H.g i : H.E)
  g_norm1 : ∀ i, ∃ π ρ : 𝓞 H.E, (π : H.E) ∈ H.K ∧ (ρ : H.E) ∈ H.K ∧
    (π : H.E) - 1 = ((H.QS * H.q * H.d : ℕ) : H.E) * ρ ∧ (π : H.E) * H.conj (π : H.E) = (H.g i : H.E)
  g_mod : ∀ i, H.g i % (H.QS * H.q * H.d) = 1
  thyp : THyp H
  g_split : ∀ k, (placesOver H.E (H.g k)).ncard = Module.finrank ℚ H.E
  g_cls : ∀ i, H.cls (H.g i) = .splitK
  pde_split : (Ideal.primesOver (Ideal.span {(H.pde : ℤ)}) (𝓞 H.E)).ncard = Module.finrank ℚ H.E ∧
    (Ideal.primesOver (Ideal.span {(H.pde' : ℤ)}) (𝓞 H.E)).ncard = Module.finrank ℚ H.E
  pde_cls : H.cls H.pde = .splitK ∧ H.cls H.pde' = .splitK
  pde_log : Real.log H.pde < x ^ (eps / 3) ∧ Real.log H.pde' < x ^ (eps / 3)
  ccK_norm : Ideal.absNorm H.ccK = 1
  secondSet_card_lower_bound : H.secondSet_card_lower_bound
  secondTorsion_card_pos : 0 < H.T2.card
  secondTorsion_card_le : H.T2.card ≤ R.n0
  o_tie : (R.o : ℝ) ≤ x ^ (eps / 1000)
  QS_tie : (H.QS : ℝ) ≤ 4 * R.n * x ^ (eps / 1000)
variable {R : Ranks} {x eps Cp CT : ℝ} (B : Base R x eps Cp CT)
namespace Base
end Base
def Base.MT : ℕ := B.condN * (B.g0 * B.g1) ^ 2
section Indep
variable (u0 u0' : R.A) (ex ex' : Finset ℕ)
end Indep
end Formalism.MainNotions.Inhab
end


