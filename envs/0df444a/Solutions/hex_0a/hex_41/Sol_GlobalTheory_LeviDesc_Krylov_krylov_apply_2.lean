-- Prove2me | solution 2 for GlobalTheory.LeviDesc.Krylov.krylov_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:07:38.48783+00:00
-- url     : https://prove2.me/submissions/b4649944-09f9-4af7-9079-1a1e8ccc3220

import Mathlib
import Definitions.hex_61.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrylovApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LeviDesc GlobalTheory.LeviDesc.Krylov
theorem solution {F : Type} [CommRing F] {r : ℕ} (y : Matrix (Fin r) (Fin r) F) (e : Fin r → F) (i j : Fin r) :
    krylov y e i j = Matrix.mulVec (y ^ (j : ℕ)) e i := by 
  rfl
