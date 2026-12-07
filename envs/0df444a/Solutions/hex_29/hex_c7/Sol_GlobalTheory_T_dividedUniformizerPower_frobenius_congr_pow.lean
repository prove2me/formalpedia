-- Prove2me | solution 1 for GlobalTheory.T.dividedUniformizerPower_frobenius_congr_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:33:20.784172+00:00
-- url     : https://prove2.me/submissions/8e76fee1-a7e1-4136-8325-022d3615ad25

import Mathlib
import Definitions.hex_a4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedUniformizerPowerFrobeniusCongrPow
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedUniformizerPowerFrobeniusCongrPowStatement
import Theorems.hex_7f.hex_66.Thm_GlobalTheory_CrysPrism_dFam_mem_goodSet
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_ExpImage_Lifts_frob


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (t : Wq l a →ₐ[ℤ_[l]] O), ∀ (φ₂ : K⟦X⟧⟦X⟧ →+* K⟦X⟧⟦X⟧), (∀ f : K⟦X⟧, φ₂ (C f) = C (frob K l f)) → φ₂ X = (C X + X) ^ l - C (X ^ l) → ∀ q : ℕ, dFam a K e q ∈ GoodSet t e φ₂ := by
  first | exact @GlobalTheory.CrysPrism.dFam_mem_goodSet | exact GlobalTheory.CrysPrism.dFam_mem_goodSet | (intros; apply GlobalTheory.CrysPrism.dFam_mem_goodSet <;> assumption)
end _root_.GlobalTheory.T
