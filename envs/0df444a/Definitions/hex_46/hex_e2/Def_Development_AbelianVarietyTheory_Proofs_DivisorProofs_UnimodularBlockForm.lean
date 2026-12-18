-- Prove2me | Definitions.hex_46.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnimodularBlockForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnimodularBlockForm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:10:24.121026+00:00
-- url     : https://prove2.me/theorems/46e2ae86-449c-557c-b481-323f8152658d
-- title:
--   Unimodular Block Form
-- statement:
--   Definitions and structural lemmas for Unimodular Block Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnimodularBlockForm.lean

import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TriFrame
namespace GlobalTheory.CornerExtend
def cornerExt {R : Type} [CommRing R] {r : ℕ} (A : Matrix (Fin r) (Fin r) R) :
    Matrix (Fin (r+1)) (Fin (r+1)) R :=
  Matrix.of fun l k =>
    Fin.cases (motive := fun _ => R) (Fin.cases (motive := fun _ => R) 1 (fun _ => 0) k)
      (fun l' => Fin.cases (motive := fun _ => R) 0 (fun k' => A l' k') k) l
end GlobalTheory.CornerExtend


