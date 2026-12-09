-- Prove2me | solution 1 for DynApproxIdx.Main.RangeTree.report_catalog_slices
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:51:27.189494+00:00
-- url     : https://prove2.me/submissions/99def241-1424-453d-9029-acae45384fcd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_8a.hex_77.Def_DynApproxIdx_Main_RangeTreeProgram
import Theorems.hex_27.hex_a5.Thm_DynApproxIdx_Main_RangeTree_RAM_compiled_fragments
import Theorems.hex_3f.hex_1a.Thm_DynApproxIdx_Main_RangeTree_RAM_report_bounded_trace


open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM

theorem solution :
    ∃ (query : Program) (Q : ℝ) (u : ℕ), 0 ≤ Q ∧
    ∀ (build erase : Program) (pts : Points) (S : Set ℕ) (a b c d σ w : ℕ),
      S ⊆ {j | j < pts.length} →
      BoundedWords (pointWords pts) σ → BoundedWords (RROp.report a b c d).words σ →
      u * Nat.clog 2 (σ + 3) ≤ w → ∀ (ω : ℕ → BitVec w) (st : Config w),
      Ready build.length st pts S →
        let P := link build erase query
        let start := feed st (RROp.report a b c d).words
        ∃ (lo hi : ℕ) (st' : Config w), hi ≤ pts.length ∧
          (∀ i < pts.length,
            (lo ≤ (xOrder pts).idxOf i ∧ (xOrder pts).idxOf i < hi) ↔
              (a ≤ (point pts i).1 ∧ (point pts i).1 ≤ b)) ∧
          complete P ω start = some st' ∧ Ready build.length st' pts S ∧
          let nodes := cover (height pts.length + 1) 0 lo hi
          let out := st'.output.drop st.output.length
          (∀ i, out.count i = catalogHits pts S nodes c d i) ∧
          LeReal (time P ω start) (Q * (((nodes.length : ℝ) + 1) * L pts + out.length)) := by
  exact ⟨reportProgram, compiled_fragments.2.2 report_bounded_trace⟩
