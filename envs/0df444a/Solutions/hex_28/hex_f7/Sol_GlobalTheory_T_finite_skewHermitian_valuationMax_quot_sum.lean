-- Prove2me | solution 1 for GlobalTheory.T.finite_skewHermitian_valuationMax_quot_sum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:12:12.139278+00:00
-- url     : https://prove2.me/submissions/2d37b8c5-c00c-47ee-abda-d3f6c86e3047

import Mathlib
import Definitions.hex_10.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteSkewHermitianValuationMaxQuotSum
import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_a0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Gam0
import Definitions.hex_26.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteSkewHermitianValuationMaxQuotSumStatement
import Theorems.hex_88.hex_cc.Thm_GlobalTheory_Hk3_GramSep_gam_quot_finite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (ϖ : L) (σ : L →+* L), Valued.v ϖ = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) → (∀ K : ℕ, ∃ R : Finset L, (∀ r ∈ R, r ∈ Formalism.UG.intL L) ∧ ∀ c ∈ Formalism.UG.intL L, ∃ r ∈ R, Valued.v (c - r) ≤ Valued.v ϖ ^ K) →
  ∀ (r : ℕ) (e : Fin r → ℕ), Finite (↥(GlobalTheory.Hk3.GramSep.gam σ ϖ e) ⧸
    (GlobalTheory.Hk3.GramSep.gam0 σ ϖ e).addSubgroupOf (GlobalTheory.Hk3.GramSep.gam σ ϖ e)) := by
  first | exact @GlobalTheory.Hk3.GramSep.gam_quot_finite | exact GlobalTheory.Hk3.GramSep.gam_quot_finite | (intros; apply GlobalTheory.Hk3.GramSep.gam_quot_finite <;> assumption)
