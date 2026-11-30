-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QuotVan.commute_of_commute_separable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:44:41.744213+00:00
-- url     : https://prove2.me/submissions/9c379ecd-4cfe-4c0e-9a01-68e331e639a5

import Mathlib
import Definitions.hex_0f.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotVanish
import Definitions.hex_a1.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralEqSmulIntegralAvg
import Definitions.hex_f2.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIsometryFlagOfEquiv
import Definitions.hex_fc.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentPreservesFlag
import Definitions.hex_f5.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfCommuteOfSeparable
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_7b.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_KillingFormDiffCartanInvolution
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_e9.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMulRightInvariantOfCenter
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 PositivityTheory.Rg.Tf.Loc
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotVan
variable {n : ℕ}
local notation "θc" => thetaR (starRingEnd ℂ) n
namespace GlobalTheory.CompanionTheory.QuotVan
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f a b : Module.End ℂ V) (hs : (LinearMap.charpoly f).Separable) (ha : Commute f a) (hb : Commute f b) :
    a * b = b * a := by
  have hlocus : (⊤ : Submodule ℂ V) ≤ LinearMap.eqLocus (a * b) (b * a) := by
    rw [← Module.End.iSup_maxGenEigenspace_eq_top f]
    refine iSup_le fun μ x hx => ?_
    have hdim : Module.finrank ℂ (f.maxGenEigenspace μ) ≤ 1 := by
      rw [LinearMap.finrank_maxGenEigenspace_eq]
      exact Polynomial.rootMultiplicity_le_one_of_separable hs μ
    obtain ⟨v, hv⟩ := finrank_le_one_iff.1 hdim
    have key : ∀ c : Module.End ℂ V, Commute f c → ∃ α : ℂ, ∀ y ∈ f.maxGenEigenspace μ, c y = α • y := by
      intro c hc
      obtain ⟨α, hα⟩ := hv ⟨c v, Module.End.mapsTo_maxGenEigenspace_of_comm hc μ v.2⟩
      refine ⟨α, fun y hy => ?_⟩
      obtain ⟨β, hβ⟩ := hv ⟨y, hy⟩
      have hβ' : β • (v : V) = y := congrArg Subtype.val hβ
      have hα' : α • (v : V) = c v := congrArg Subtype.val hα
      rw [← hβ', map_smul, ← hα', smul_comm]
    obtain ⟨α, hα⟩ := key a ha
    obtain ⟨β, hβ⟩ := key b hb
    change (a * b) x = (b * a) x
    rw [Module.End.mul_apply, Module.End.mul_apply, hβ x hx, hα x hx, map_smul, map_smul, hα x hx, hβ x hx, smul_comm]
  exact LinearMap.ext fun x => hlocus (Submodule.mem_top (x := x))
end GlobalTheory.CompanionTheory.QuotVan
