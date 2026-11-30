-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LinRedFactor.good_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:41:56.733908+00:00
-- url     : https://prove2.me/submissions/b16c184b-95dc-44b8-9993-67d590cfdb55

import Mathlib
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_97.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CartanLocalToGlobal
import Theorems.hex_e6.hex_df.Thm_GlobalTheory_CompanionTheory_LinRedFactor_unitary_mul_star
import Theorems.hex_e2.hex_67.Thm_GlobalTheory_CompanionTheory_LinRedFactor_star_mul_unitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LinRedFactor
open GlobalTheory.LinRed
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.LinRedFactor
theorem _root_.solution {G : Set (Matrix (Fin n) (Fin n) ℂ)} (hG : IsLinRed G)
    {U g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ G) :
    Good G U g ↔ ∃ k ∈ maxCpt G, (Uᴴ * (kᴴ * g) * U).BlockTriangular id := by
  constructor
  · rintro ⟨k, hk, s, _, rfl, t⟩
    refine ⟨k, hk, ?_⟩
    rwa [← Matrix.mul_assoc kᴴ, star_mul_unitary hk.2, Matrix.one_mul]
  · rintro ⟨k, hk, t⟩
    refine ⟨k, hk, kᴴ * g, hG.mul_mem _ (hG.star_mem _ hk.1) _ hg, ?_, t⟩
    rw [← Matrix.mul_assoc, unitary_mul_star hk.2, Matrix.one_mul]
end GlobalTheory.CompanionTheory.LinRedFactor
