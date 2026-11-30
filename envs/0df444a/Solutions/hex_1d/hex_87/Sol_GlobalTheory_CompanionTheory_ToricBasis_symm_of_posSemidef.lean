-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ToricBasis.symm_of_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:19:58.2638+00:00
-- url     : https://prove2.me/submissions/ba8312c9-44fb-4132-b95a-90219cbde025

import Mathlib
import Definitions.hex_45.hex_85.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAdaptedUnimodular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ToricBasis
namespace GlobalTheory.CompanionTheory.ToricBasis
theorem _root_.solution {g : ℕ} {A : Matrix (Fin g) (Fin g) ℤ}
    (hA : (A.map (fun x : ℤ => (x : ℝ))).PosSemidef) : Aᵀ = A := by
  ext i j
  have h := hA.isHermitian.apply i j
  simp only [Matrix.map_apply, star_trivial] at h
  rw [Matrix.transpose_apply]
  exact_mod_cast h
end GlobalTheory.CompanionTheory.ToricBasis
