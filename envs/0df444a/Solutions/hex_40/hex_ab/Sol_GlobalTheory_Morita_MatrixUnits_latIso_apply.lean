-- Prove2me | solution 1 for GlobalTheory.Morita.MatrixUnits.latIso_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:10:46.43182+00:00
-- url     : https://prove2.me/submissions/a12d23e8-a0f1-4356-b958-87942259d28a

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopIffDense

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Morita GlobalTheory.Morita.MatrixUnits
variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (U : MatrixUnits R N ι)
namespace GlobalTheory.Morita.MatrixUnits
theorem _root_.solution (a : ι) (L : {L : Submodule R N // U.IsStable L}) : U.latIso a L = U.cornerPart a L.1 := rfl
end GlobalTheory.Morita.MatrixUnits
