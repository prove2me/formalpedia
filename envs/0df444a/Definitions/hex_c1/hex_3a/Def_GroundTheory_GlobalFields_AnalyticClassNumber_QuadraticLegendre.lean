-- Prove2me | Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
-- name    : GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:05:00.501847+00:00
-- url     : https://prove2.me/theorems/c13a1805-f6dc-5379-a3dd-d2fd1a0e7a40
-- title:
--   Quadratic Legendre
-- statement:
--   Definitions and structural lemmas for Quadratic Legendre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean

import Mathlib
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Theorems.hex_e0.hex_92.Thm_GroundTheory_Global_Quadratic_exists_ne_one_of_card_eq_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Module
namespace GroundTheory.Global
namespace Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
def conj : Gal(K/ℚ) :=
  (exists_ne_one_of_card_eq_two (card_gal K)).choose
theorem card_chooseBasisIndex : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K)) = 2 := by
  rw [← finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank,
    Algebra.IsQuadraticExtension.finrank_eq_two]
def intBasis : Basis (Fin 2) ℤ (𝓞 K) :=
  (RingOfIntegers.basis K).reindex (Fintype.equivFinOfCardEq (card_chooseBasisIndex K))
abbrev conjRing : 𝓞 K →+* 𝓞 K :=
  MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) (conj K)
def sqrtDiscr : 𝓞 K :=
  intBasis K 0 * conjRing K (intBasis K 1) - intBasis K 1 * conjRing K (intBasis K 0)
section Prime
open RationalSymbol
variable (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
end Prime
end Quadratic
end GroundTheory.Global


