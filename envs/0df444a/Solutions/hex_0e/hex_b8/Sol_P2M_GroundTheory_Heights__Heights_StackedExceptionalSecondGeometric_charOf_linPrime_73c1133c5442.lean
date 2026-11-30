-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_charOf_linPrime_73c1133c5442
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:22:29.552163+00:00
-- url     : https://prove2.me/submissions/3947040f-6ab6-43d8-b480-32067b00a1ed

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_b8.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoSecond
import Theorems.hex_11.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_comap_linPrime_20beba138064

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalSecondGeometric
variable {T : Type} [Fintype T] {k : Type} [Field k]
namespace GroundTheory.Heights₂.Heights.StackedExceptionalSecondGeometric
theorem _root_.solution {n : ℕ} (α : T → k) (M : T → Fin n → k) : charOf (linPrime α M) = ringChar k := by
  have hker : RingHom.ker (Int.castRingHom k) = Ideal.span {((ringChar k : ℕ) : ℤ)} := by
    ext z
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, eq_intCast, CharP.intCast_eq_zero_iff k (ringChar k)]
  have key : ∀ I : Ideal ℤ, I = Ideal.span {((ringChar k : ℕ) : ℤ)} →
      (Submodule.IsPrincipal.generator I).natAbs = ringChar k := fun I hI => by
    have h := Ideal.span_singleton_eq_span_singleton.mp ((Ideal.span_singleton_generator I).trans hI)
    rw [Int.associated_iff_natAbs] at h
    rw [h, Int.natAbs_natCast]
  exact key _ ((comap_linPrime α M).trans hker)
end GroundTheory.Heights₂.Heights.StackedExceptionalSecondGeometric
