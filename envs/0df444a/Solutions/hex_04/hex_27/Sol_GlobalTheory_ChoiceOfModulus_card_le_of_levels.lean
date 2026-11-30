-- Prove2me | solution 1 for GlobalTheory.ChoiceOfModulus.card_le_of_levels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:18:02.362707+00:00
-- url     : https://prove2.me/submissions/6492d75e-07c9-4835-9131-08f73f303bee

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_5d.hex_26.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ZeroCount_7adbd364936f9fe0
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_84.hex_90.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__Jutila_fbdb89691f60b7b2
import Definitions.hex_20.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BadCharsCountOfDensity
import Definitions.hex_5d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GChiApproximationSumStatement
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPrimesResidueGeRpow
import Definitions.hex_88.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicativeWeightPrimeSumStatement
import Definitions.hex_6b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KroneckerTwoNegEqJacobiSymTwo
import Definitions.hex_c6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfEqOnCoprime
import Definitions.hex_1c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeThreeModEightGood

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.ChoiceOfModulus
namespace GlobalTheory.ChoiceOfModulus
theorem _root_.solution {Q B : ℝ} (hB0 : 0 ≤ B)
    (hB : (((Formalism.HermitianLattices.GL2PrimeSums.BadChars Q).encard : ℕ∞) : ENNReal) ≤ ENNReal.ofReal B)
    (S : Finset ℕ) (g : ℕ → ℕ) (hg : Function.Injective g)
    (h : ∀ q ∈ S, g q ∈ (fun c : (Σ q : ℕ, DirichletCharacter ℂ (q + 1)) => c.1 + 1) ''
      Formalism.HermitianLattices.GL2PrimeSums.BadChars Q) : (S.card : ℝ) ≤ B := by
  have h1 : ((S.image g : Finset ℕ) : Set ℕ) ⊆
      (fun c : (Σ q : ℕ, DirichletCharacter ℂ (q + 1)) => c.1 + 1) ''
      Formalism.HermitianLattices.GL2PrimeSums.BadChars Q := by
    intro n hn
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hn)
    exact h q hq
  have h2 := (Set.encard_le_encard h1).trans (Set.encard_image_le _ _)
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hg] at h2
  have h3 := (ENat.toENNReal_le.mpr h2).trans hB
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast] at h3
  exact (ENNReal.ofReal_le_ofReal_iff hB0).mp h3
end GlobalTheory.ChoiceOfModulus
