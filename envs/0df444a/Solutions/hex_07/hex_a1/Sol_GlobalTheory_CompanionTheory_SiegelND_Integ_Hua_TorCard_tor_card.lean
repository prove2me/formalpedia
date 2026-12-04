-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.TorCard.tor_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:39:46.919119+00:00
-- url     : https://prove2.me/submissions/3d040696-e688-4142-b1c2-6ecf44a71743

import Mathlib
import Definitions.hex_26.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLatIntVec
import Definitions.hex_99.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorsionCardLeAbsNormPow
import Theorems.hex_96.hex_61.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Hua_TorCard_torsion_card_le_by_rank
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS
open scoped Matrix nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.TorCard
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.TorCard
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (m : ℕ)
    (L : Submodule (𝓞 K) (Fin m → K)), IsLat L → ∀ 𝔞 : Ideal (𝓞 K), 𝔞 ≠ ⊥ →
      Finite {x : (Fin m → K) ⧸ L // ∀ a ∈ 𝔞, a • x = 0} ∧
        Nat.card {x : (Fin m → K) ⧸ L // ∀ a ∈ 𝔞, a • x = 0} ≤ Ideal.absNorm 𝔞 ^ m :=
  fun _ _ _ m L hL 𝔞 h𝔞 => torsion_card_le_by_rank 𝔞 h𝔞 m L hL
end GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.TorCard
