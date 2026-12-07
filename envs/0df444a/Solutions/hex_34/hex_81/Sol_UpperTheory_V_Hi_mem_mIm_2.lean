-- Prove2me | solution 2 for UpperTheory.V.Hi.mem_mIm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:49:31.11462+00:00
-- url     : https://prove2.me/submissions/727fb386-447d-4655-8e63-0a60e87af1ba

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_41.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CtrlDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Hi
theorem solution {O Ω : Type} [CommRing O] [IsLocalRing O] [Field Ω] [Algebra O Ω] {k : ℕ} {w : Ω} :
    w ∈ mIm O Ω k ↔ ∃ x ∈ maximalIdeal O ^ k, algebraMap O Ω x = w := by 
  exact Iff.rfl
