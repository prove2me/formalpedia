-- Prove2me | solution 1 for GlobalTheory.T.hermitian_self_dual_max_slope
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:52:15.789881+00:00
-- url     : https://prove2.me/submissions/4fbbc708-fc21-4445-a2c6-70cb64da7f40

import Mathlib
import Definitions.hex_d4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianSelfDualMaxSlope
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_36.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianSelfDualMaxSlopeStatement
import Theorems.hex_b2.hex_13.Thm_GlobalTheory_IntegralDualSlope_muMaxDual_nonpos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] (K0 : Subfield K), IsCMSub K0 → ∀ v0 : InfinitePlace K, IsConjAt v0 → ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) K) (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ), IsRatHerm K0 H X → ∀ M : Submodule (𝓞 K) (Fin n → K), Submodule.IsLattice K M → Formalism.HermitianLatticesTheory.dual (hform H) M ≤ M → 0 < n → (Formalism.L2.DIV.toHLat X M).muMaxDual ≤ 0 := by
  first | exact @GlobalTheory.IntegralDualSlope.muMaxDual_nonpos | exact GlobalTheory.IntegralDualSlope.muMaxDual_nonpos | (intros; apply GlobalTheory.IntegralDualSlope.muMaxDual_nonpos <;> assumption)
end _root_.GlobalTheory.T
