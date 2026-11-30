-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.two_ne_zero_odd_prime_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:00:03.864139+00:00
-- url     : https://prove2.me/submissions/ef4cc382-00ec-453d-9503-34653ae39a1a

import Definitions.hex_42.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_LocalDiamondOfSplitIdempotent
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_b6.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PSplitT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing Polynomial Filter Topology
open Formalism.UG Formalism.BasicNotions Formalism.L2.Forms
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution {G : Type} [Field G] {p : ℕ} (hp : p.Prime) (hG : Nat.card G = p) (h2 : p ≠ 2) :
    (2 : G) ≠ 0 := by
  intro h
  have hd2 : addOrderOf (1 : G) ∣ 2 := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [two_nsmul, one_add_one_eq_two]
    exact h
  have hdp : addOrderOf (1 : G) ∣ p := by
    rw [← hG]
    exact addOrderOf_dvd_natCard _
  rcases hp.eq_one_or_self_of_dvd _ hdp with h3 | h3
  · have h4 := addOrderOf_nsmul_eq_zero (1 : G)
    rw [h3, one_nsmul] at h4
    exact one_ne_zero h4
  · rw [h3] at hd2
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd2)
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
