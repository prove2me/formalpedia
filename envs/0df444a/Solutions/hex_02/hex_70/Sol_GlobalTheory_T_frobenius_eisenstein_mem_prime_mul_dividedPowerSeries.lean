-- Prove2me | solution 1 for GlobalTheory.T.frobenius_eisenstein_mem_prime_mul_dividedPowerSeries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:29:36.643749+00:00
-- url     : https://prove2.me/submissions/e49f6759-1f66-4a5e-9073-5ad5e35e902d

import Mathlib
import Definitions.hex_bb.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEisensteinMemPrimeMulDividedPowerSeries
import Definitions.hex_be.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastNeZeroPs
import Definitions.hex_65.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEisensteinMemPrimeMulDividedPowerSeriesStatement
import Theorems.hex_74.hex_11.Thm_GlobalTheory_CrysPrism_frobS_eis_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (t : Wq l a →ₐ[ℤ_[l]] O), ∃ B ∈ SdSet t K e, inclS t K (frobS l a (eis l a e)) = (l : ZMod a → K⟦X⟧) * B := by
  first | exact @GlobalTheory.CrysPrism.frobS_eis_mem | exact GlobalTheory.CrysPrism.frobS_eis_mem | (intros; apply GlobalTheory.CrysPrism.frobS_eis_mem <;> assumption)
end _root_.GlobalTheory.T
