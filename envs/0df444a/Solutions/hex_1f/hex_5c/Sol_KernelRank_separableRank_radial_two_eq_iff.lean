-- Prove2me | solution 1 for KernelRank.separableRank_radial_two_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T02:53:50.707856+00:00
-- url     : https://prove2.me/submissions/3ae07109-e922-41ee-8c0b-5ec561f92db6

import Definitions.hex_d8.hex_04.Def_KernelRankLean_Necessity
import Definitions.hex_89.hex_ec.Def_KernelRankLean_MultiComplexRank
import Definitions.hex_7d.hex_4a.Def_KernelRankLean_MultiRealRank
import Definitions.hex_db.hex_99.Def_KernelRankLean_Main
import Theorems.hex_ec.hex_a6.Thm_KernelRank_separableRank_radial_eq_iff
import Theorems.hex_13.hex_a2.Thm_KernelRank_expPoly_zero
import Theorems.hex_21.hex_e5.Thm_KernelRank_fin2Vec_one
import Theorems.hex_35.hex_9b.Thm_KernelRank_fin2Vec_zero
import Theorems.hex_35.hex_83.Thm_KernelRank_multiTotalCost_two
import Theorems.hex_34.hex_bc.Thm_KernelRank_singleCoeff_same
attribute [local simp] KernelRank.expPoly_zero
attribute [local simp] KernelRank.fin2Vec_one
attribute [local simp] KernelRank.fin2Vec_zero
attribute [local simp] KernelRank.singleCoeff_same



set_option autoImplicit true
open Complex Polynomial Filter Topology
open KernelRank
namespace KernelRank
theorem _root_.solution (φ : ℝ → ℝ) (hφ : ContinuousOn φ (Set.Ici 0)) (N : ℕ) :
    separableRank (fun x : Fin 2 → ℝ => φ (∑ j, x j ^ 2)) = N ↔
      ∃ cs : List Component, IsRepresentation cs ∧
        (∀ s, 0 ≤ s → φ s = profile cs s) ∧ totalCost cs = N := by
  simpa only [multiTotalCost_two] using separableRank_radial_eq_iff (le_refl 2) φ hφ N
end KernelRank
