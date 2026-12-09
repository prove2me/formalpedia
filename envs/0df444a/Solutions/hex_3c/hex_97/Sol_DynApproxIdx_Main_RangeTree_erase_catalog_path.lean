-- Prove2me | solution 1 for DynApproxIdx.Main.RangeTree.erase_catalog_path
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:50:42.147341+00:00
-- url     : https://prove2.me/submissions/3fdef8db-1ba1-4a77-9455-34601156d272

import Definitions.hex_8a.hex_77.Def_DynApproxIdx_Main_RangeTreeProgram
import Theorems.hex_27.hex_a5.Thm_DynApproxIdx_Main_RangeTree_RAM_compiled_fragments
import Theorems.hex_87.hex_f4.Thm_DynApproxIdx_Main_RangeTree_RAM_erase_bounded_trace


open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM

theorem solution :
    ∃ (erase : Program) (D : ℝ) (u : ℕ), 0 ≤ D ∧
    ∀ (build query : Program) (pts : Points) (S : Set ℕ) (i σ w : ℕ),
      S ⊆ {j | j < pts.length} → i ∈ S →
      BoundedWords (pointWords pts) σ → BoundedWords (RROp.del i).words σ →
      u * Nat.clog 2 (σ + 3) ≤ w → ∀ (ω : ℕ → BitVec w) (st : Config w),
      Ready build.length st pts S →
        let P := link build erase query
        let start := feed st (RROp.del i).words
        LeReal (time P ω start) (D * L pts ^ 2) ∧
        ∃ st', complete P ω start = some st' ∧ Ready build.length st' pts ((RROp.del i).apply S) := by
  exact ⟨eraseProgram, compiled_fragments.2.1 erase_bounded_trace⟩
