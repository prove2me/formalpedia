-- Prove2me | solution 1 for GlobalTheory.EvenLatIwasawa.hform_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:09:29.669589+00:00
-- url     : https://prove2.me/submissions/b65e42f5-fe60-4d1e-a113-0539fe9781b4

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_94.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIsCompactStab
import Theorems.hex_ce.hex_c6.Thm_GlobalTheory_EvenLatIwasawa_hform_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Formalism.UG
open GlobalTheory GlobalTheory.EvenLatIwasawa
variable {A : Type} [CommRing A] {n : ℕ} {σ : A →+* A} {J : Matrix (Fin n) (Fin n) A}
namespace GlobalTheory.EvenLatIwasawa
theorem _root_.solution (c : A) (u v : Fin n → A) : hform σ J u (c • v) = c * hform σ J u v := by
  simp only [hform_eq, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
end GlobalTheory.EvenLatIwasawa
