-- Prove2me | solution 1 for GlobalTheory.Cyc.ExpKernel.expStar_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:15:14.978478+00:00
-- url     : https://prove2.me/submissions/8551a405-def8-450b-8c93-19aa58ca513c

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualExponentialExistsUniqueCyclotomicLevel
import Definitions.hex_ba.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualExponentialImageContainsLattice
import Definitions.hex_bf.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsForallEqPowOfPowEqSelf
import Definitions.hex_34.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaFix
import Definitions.hex_1c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusAndExponentModEq
import Definitions.hex_f3.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDegree
import Definitions.hex_f8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardCocyclesCharRepModPowLeOfDuality
import Definitions.hex_4a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DependentOfCardLe
import Definitions.hex_77.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualExponentialKernelCyclotomicCocycles

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift GlobalTheory.ExpImage
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.ExpKernel
variable {l : ℕ} [Fact l.Prime]
variable {LT : LocTheory} {G : Subgroup (GQ l)} {e : ℕ}
namespace GlobalTheory.Cyc.ExpKernel
theorem _root_.solution {z z' : GQ l → ℚ_[l]} {α : Om l} (h : ExpStar LT G e z α)
    (hz : ∀ σ ∈ G, z' σ = z σ) : ExpStar LT G e z' α := by
  obtain ⟨h1, b, hb, h2⟩ := h
  refine ⟨⟨h1.1.congr hz, fun _ _ => trivial, fun σ hσ τ hτ => ?_⟩, b, hb, fun σ hσ => ?_⟩
  · rw [hz _ (mul_mem hσ hτ), hz _ hσ, hz _ hτ]
    exact h1.2.2 σ hσ τ hτ
  · rw [hz _ hσ]
    exact h2 σ hσ
end GlobalTheory.Cyc.ExpKernel
