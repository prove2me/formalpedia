-- Prove2me | Definitions.hex_0c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroEquivariantPairingHasForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroEquivariantPairingHasForm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T14:00:05.064151+00:00
-- url     : https://prove2.me/theorems/0c93c14e-e982-5841-b14c-7b1b2d916e40
-- title:
--   Nonzero Equivariant Pairing Has Form
-- statement:
--   Definitions and structural lemmas for Nonzero Equivariant Pairing Has Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonzeroEquivariantPairingHasForm.lean

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
open scoped TensorProduct
namespace GlobalTheory.FockSplit
def jR (P Q R S : ℕ) : Ln P Q R 0 → Ln P Q R S := fun v => (v.1, Sum.elim Sum.inl (fun e => e.elim0) v.2)
def jS (P Q R S : ℕ) : Ln P Q 0 S → Ln P Q R S := fun v => (v.1, Sum.elim (fun e => e.elim0) Sum.inr v.2)
variable {P Q R S : ℕ}
section General
variable {R' S' : ℕ} (j : Ln P Q R' S' → Ln P Q R S)
end General
end GlobalTheory.FockSplit
namespace GlobalTheory.FockSplit
variable {P Q R S : ℕ}
def toTens (P Q R S : ℕ) (v : Ln P Q R S) : Pol P Q R 0 ⊗[ℂ] Pol P Q 0 S :=
  Sum.elim (fun c => X (v.1, Sum.inl c) ⊗ₜ 1) (fun e => 1 ⊗ₜ X (v.1, Sum.inr e)) v.2
end GlobalTheory.FockSplit


