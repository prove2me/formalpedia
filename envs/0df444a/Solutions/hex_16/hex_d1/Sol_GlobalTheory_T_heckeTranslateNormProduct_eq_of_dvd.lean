-- Prove2me | solution 1 for GlobalTheory.T.heckeTranslateNormProduct_eq_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:34:20.090904+00:00
-- url     : https://prove2.me/submissions/38b1fcc0-9d88-4838-b280-bf0efd42d2d7

import Mathlib
import Definitions.hex_d0.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTranslateNormProductEqOfDvd
import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_bf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTranslateNormProductEqOfDvdStatement
import Theorems.hex_10.hex_02.Thm_GlobalTheory_KZ_ES_Nq_eq_of_dvd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), ∀ (M M' q : ℕ) (f : X.K), 0 < q → M ∣ M' → Nat.Coprime q M' → Lev X M f → Nq X M q f = Nq X M' q f := by
  first | exact @GlobalTheory.KZ.ES.Nq_eq_of_dvd | exact GlobalTheory.KZ.ES.Nq_eq_of_dvd | (intros; apply GlobalTheory.KZ.ES.Nq_eq_of_dvd <;> assumption)
end _root_.GlobalTheory.T
