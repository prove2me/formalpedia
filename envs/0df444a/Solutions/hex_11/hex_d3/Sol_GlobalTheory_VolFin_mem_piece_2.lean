-- Prove2me | solution 2 for GlobalTheory.VolFin.mem_piece
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:46:44.963575+00:00
-- url     : https://prove2.me/submissions/28bef37b-f5e8-44f0-b5ba-15e601d13eda

import Mathlib
import Definitions.hex_3c.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TendstoOfSandwich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.VolFin
open Module Filter Topology
variable {K F F' : Type} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] {ι : Type}
theorem solution {R : ι → Subalgebra K F} {γ : ι → F} {e : ℕ} {f : F} :
    f ∈ piece R γ e ↔ ∀ i, f * γ i ^ e ∈ R i := by 
  exact Iff.rfl
