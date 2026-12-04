-- Prove2me | solution 1 for GlobalTheory.T.denominator_index_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:04:53.207104+00:00
-- url     : https://prove2.me/submissions/bf709cde-9c1e-462d-8d92-ed219cc68d62

import Mathlib
import Definitions.hex_11.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenominatorIndexBound
import Mathlib
import Definitions.hex_26.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLatIntVec
import Definitions.hex_20.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenominatorIndexBoundStatement
import Theorems.hex_b4.hex_ab.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Hua_IdxGe_absNorm_mul_den_le_idx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (𝔱 : Ideal (𝓞 K)), 𝔱 ≠ ⊥ → ∀ c : Submodule (𝓞 K) K, c.FG → (1 : Submodule (𝓞 K) K) ≤ c → (∀ b : K, (∀ a ∈ 𝔱, (a : K) * b ∈ (1 : Submodule (𝓞 K) K)) → b ∈ c) → ∀ (t : 𝓞 K) (w x : K), t ∈ 𝔱 → w ∈ c → (t : K) * w - x ∈ (1 : Submodule (𝓞 K) K) → Ideal.absNorm 𝔱 * Ideal.absNorm (den K x) ≤ idx K c := by
  first | exact @GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.IdxGe.absNorm_mul_den_le_idx | exact GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.IdxGe.absNorm_mul_den_le_idx | (intros; apply GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.IdxGe.absNorm_mul_den_le_idx <;> assumption)
end _root_.GlobalTheory.T
