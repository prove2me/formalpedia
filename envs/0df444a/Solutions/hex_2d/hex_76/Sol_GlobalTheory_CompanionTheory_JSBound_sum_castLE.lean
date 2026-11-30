-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JSBound.sum_castLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:52:45.753154+00:00
-- url     : https://prove2.me/submissions/5683a1bd-76c4-4b65-b3dc-bc0b0f13d681

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_c2.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnMirabolicHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Iwasawa PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSBound
variable {F : Type} [Field F] {n : ℕ}
namespace GlobalTheory.CompanionTheory.JSBound
theorem _root_.solution {k : ℕ} (hk : k + 1 ≤ n) (f : Fin n → F)
    (hf : ∀ l : Fin n, ¬(l : ℕ) < k + 1 → f l = 0) :
    ∑ l, f l = ∑ l : Fin (k + 1), f (Fin.castLE hk l) := by
  have hmap : ∑ l ∈ Finset.univ.map (⟨Fin.castLE hk, Fin.castLE_injective hk⟩ : Fin (k + 1) ↪ Fin n),
      f l = ∑ l : Fin (k + 1), f (Fin.castLE hk l) := Finset.sum_map _ _ _
  rw [← hmap]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro l _ hl
  apply hf
  intro hlt
  apply hl
  rw [Finset.mem_map]
  exact ⟨⟨l, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
end GlobalTheory.CompanionTheory.JSBound
