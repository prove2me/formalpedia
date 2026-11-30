-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.PairList.tau_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:16:30.761138+00:00
-- url     : https://prove2.me/submissions/cf71ecf0-4c86-4ba8-8128-53ac0da8772a

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_ce.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionsGenerateSubgroup
import Theorems.hex_10.hex_38.Thm_GlobalTheory_CompanionTheory_SaGen_PairList_qr_mul
import Theorems.hex_11.hex_5f.Thm_GlobalTheory_CompanionTheory_SaGen_PairList_qr_zero
import Theorems.hex_b7.hex_30.Thm_GlobalTheory_CompanionTheory_SaGen_PairList_hform_self_fixed
import Theorems.hex_da.hex_e5.Thm_GlobalTheory_CompanionTheory_SaGen_PairList_qr_unitary
import Theorems.hex_ca.hex_61.Thm_GlobalTheory_CompanionTheory_SaGen_PairList_num_cond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.PairList
open Matrix
variable {R : Type} [CommRing R] {M : ℕ}
namespace GlobalTheory.CompanionTheory.SaGen.PairList
theorem _root_.solution (c : R →+* R) (hc : ∀ x, c (c x) = x) (Jm : Matrix (Fin M) (Fin M) R)
    (hJ : ∀ i j, c (Jm j i) = Jm i j) (a₀ : Fin M → R) (n' : R)
    (hn' : n' * Formalism.UG.hform c Jm a₀ a₀ = 1) (μ : R) (hμ : μ * c μ = 1) :
    ∃ g : GL (Fin M) R, g ∈ Formalism.UG.UJ c Jm ∧
      (g : Matrix (Fin M) (Fin M) R) = qr c Jm a₀ ((μ - 1) * n') ∧
      ((g⁻¹ : GL (Fin M) R) : Matrix (Fin M) (Fin M) R) = qr c Jm a₀ ((c μ - 1) * n') := by
  have hz : (μ - 1) * n' + (c μ - 1) * n' + (μ - 1) * n' * ((c μ - 1) * n') * Formalism.UG.hform c Jm a₀ a₀ = 0 := by
    linear_combination n' * hμ + n' * (μ - 1) * (c μ - 1) * hn'
  have hz' : (c μ - 1) * n' + (μ - 1) * n' + (c μ - 1) * n' * ((μ - 1) * n') * Formalism.UG.hform c Jm a₀ a₀ = 0 := by
    linear_combination n' * hμ + n' * (μ - 1) * (c μ - 1) * hn'
  have hu : IsUnit (Formalism.UG.hform c Jm a₀ a₀) := IsUnit.of_mul_eq_one n' (by rw [mul_comm]; exact hn')
  refine ⟨⟨qr c Jm a₀ ((μ - 1) * n'), qr c Jm a₀ ((c μ - 1) * n'), ?_, ?_⟩, ?_, rfl, rfl⟩
  · rw [qr_mul, hz, qr_zero]
  · rw [qr_mul, hz', qr_zero]
  · refine qr_unitary c hc Jm hJ a₀ _ (num_cond c hu (hform_self_fixed c hc Jm hJ a₀) hμ ?_)
    linear_combination (μ - 1) * hn'
end GlobalTheory.CompanionTheory.SaGen.PairList
