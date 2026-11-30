-- Prove2me | solution 1 for CrystallineSemistableComparison.Inj.red_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:36:04.388073+00:00
-- url     : https://prove2.me/submissions/99b49487-74b7-49d7-b724-c42ff42077d9

import Mathlib
import Definitions.hex_b6.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_RedAbs
import Theorems.hex_94.hex_06.Thm_CrystallineSemistableComparison_Inj_dual_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Inj
namespace CrystallineSemistableComparison.Inj
theorem _root_.solution {k B V : Type*} [Field k] [CommRing B] [AddCommGroup V] [Module k V] (q : k →+* B) (S : AddSubgroup B)
    (hS : ∀ x s, s ∈ S → q x * s ∈ S) {ι : Type*} [Fintype ι] (f : ι → Module.Dual k V)
    (hf : ∀ v, (∀ i, f i v = 0) → v = 0) {n : ℕ} (b : Module.Basis (Fin n) k V) (z : Fin n → B)
    (hy : ∀ i, ∑ m, z m * q (f i (b m)) ∈ S) (m' : Fin n) : z m' ∈ S := by
  classical
  obtain ⟨c, hc⟩ := dual_span f hf (b.coord m')
  have key : z m' = ∑ i, q (c i) * ∑ m, z m * q (f i (b m)) := by
    calc z m' = ∑ m, z m * q (b.coord m' (b m)) := by
          simp [Module.Basis.coord_apply, Finsupp.single_apply]
      _ = ∑ m, z m * q (∑ i, c i * f i (b m)) := by simp_rw [← hc]
      _ = _ := by
          simp_rw [map_sum, map_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
  rw [key]
  exact sum_mem fun i _ => hS _ _ (hy i)
end CrystallineSemistableComparison.Inj
