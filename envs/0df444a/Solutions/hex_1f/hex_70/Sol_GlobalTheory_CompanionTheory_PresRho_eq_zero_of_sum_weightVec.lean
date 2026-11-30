-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PresRho.eq_zero_of_sum_weightVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:07:43.539397+00:00
-- url     : https://prove2.me/submissions/de7d8a56-c9f0-4971-a2c1-2f480513852b

import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_b4.hex_0d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_EigenvectorsSumZeroEqZero
import Definitions.hex_39.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnihilatorSpannedByWeightVectors
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ba.hex_28.Thm_UpperTheory_Reformulated_B_P6_r14a_GlobalTheory_CompanionTheory_PresRho_eq_zero_of_sum_weightVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic.HarishChandra GlobalTheory.CompanionTheory.PresRho
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho
namespace GlobalTheory.CompanionTheory.PresRho
theorem _root_.solution {ι κ A : Type} [DecidableEq ι] [AddCommGroup A] [Module ℂ A]
    (T : κ → Module.End ℂ A) (f : ι → κ → ℂ) (hf : Function.Injective f) (s : Finset ι) :
    ∀ v : ι → A, (∀ i ∈ s, ∀ k, T k (v i) = f i k • v i) → ∑ i ∈ s, v i = 0 →
      ∀ i ∈ s, v i = 0 :=
  _root_.UpperTheory.Reformulated.B.P6.r14a.GlobalTheory.CompanionTheory.PresRho.eq_zero_of_sum_weightVec T f hf s
end GlobalTheory.CompanionTheory.PresRho
