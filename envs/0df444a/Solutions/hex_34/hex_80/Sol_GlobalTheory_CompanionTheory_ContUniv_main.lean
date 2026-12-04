-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContUniv.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:05:46.657853+00:00
-- url     : https://prove2.me/submissions/01025bae-c09c-4b8f-8001-711e0f833db6

import Definitions.hex_48.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLimHom
import Definitions.hex_35.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementPropertiesStatement
import Definitions.hex_31.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsContinuousEpsilonPowerStatement
import Definitions.hex_d4.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SharpEpsilonRootIdempotentSumStatement
import Definitions.hex_e6.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsUniqueForEpsilonRootStatement
import Definitions.hex_5d.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsCoarsenToLowerLevelStatement
import Definitions.hex_83.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAlgebraUniversalProperty
import Theorems.hex_f3.hex_0f.Thm_GlobalTheory_CompanionTheory_ContUniv_continuous_algebra_universal_existsUnique
import Theorems.hex_a2.hex_1f.Thm_CrystallineSemistableComparison_RL_unit_lift
import Theorems.hex_e3.hex_f0.Thm_GlobalTheory_CompanionTheory_ContUniv_coi_ind
import Theorems.hex_16.hex_86.Thm_GlobalTheory_CompanionTheory_ContUniv_exists_roots
import Theorems.hex_3d.hex_0f.Thm_GlobalTheory_CompanionTheory_ContUniv_sum_sharp_eq_one
import Theorems.hex_fa.hex_6c.Thm_GlobalTheory_T_exists_continuous_epsilon_power
import Theorems.hex_48.hex_6e.Thm_GlobalTheory_T_sharp_epsilon_root_idempotent_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContUniv
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.ContUniv
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (ε : Eps l), ∃ η : (((base l).cont ℤ_[l]).A)ˣ, ((base l).cont ℤ_[l]).sharp η = 1 ∧ PAlg.Hom.f (contShift (base l)) η = ((base l).cont ℤ_[l]).s (ε.e 0) * η ∧ ∀ (A t : PAlg l), t.IsTest → ∀ (φ : A ⟶ t) (u : (t.A)ˣ), t.sharp u = 1 → ∃! ψ : A.cont ℤ_[l] ⟶ t, A.toCont ℤ_[l] ≫ ψ = φ ∧ PAlg.Hom.f ψ (PAlg.Hom.f (contMap A.fromBase ℤ_[l]) η) = u := by
  intro l _ ε
  obtain ⟨η, hη, hs⟩ := GlobalTheory.T.exists_continuous_epsilon_power ε
  obtain ⟨ρ, h0, hρ⟩ := exists_roots ((base l).cont ℤ_[l]) η
  have hF := GlobalTheory.T.sharp_epsilon_root_idempotent_sum ε ρ (fun m z => h0 ▸ hη m z) hρ
  have h1 : ((base l).cont ℤ_[l]).sharp η = 1 := by
    have h := hF 0
    rw [h0] at h
    rw [h, ← sum_sharp_eq_one ((base l).cont ℤ_[l]) (coi_ind (base l) 0)]
    refine Finset.sum_congr rfl fun c _ => ?_
    have : c.val = 0 := by
      have : c.val < 1 := lt_of_lt_of_eq (ZMod.val_lt c) (pow_zero l)
      omega
    rw [this, pow_zero, mul_one]
  obtain ⟨w, rfl⟩ := RL.unit_lift ((base l).cont ℤ_[l]) η (by rw [h1]; exact isUnit_one)
  refine ⟨w, h1, hs, fun A t ht φ u hu => ?_⟩
  have := continuous_algebra_universal_existsUnique ε hρ hF A t ht φ u hu
  rwa [h0] at this
end GlobalTheory.CompanionTheory.ContUniv
