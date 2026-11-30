-- Prove2me | Definitions.hex_cd.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermIntegralLeftInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermIntegralLeftInvariant
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:16:26.930289+00:00
-- url     : https://prove2.me/theorems/cdee49f4-48cd-5d85-bab2-4e55077e0bd0
-- title:
--   Constant Term Integral Left Invariant
-- statement:
--   Definitions and structural lemmas for Constant Term Integral Left Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermIntegralLeftInvariant.lean

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
namespace GlobalTheory.LeviConstTerm
variable {R : Type} [CommRing R] {a r : ℕ}
def IsBlockSL2Embedding (r : ℕ) (m : Matrix (Fin a) (Fin a) R) : Prop :=
  ∀ i j : Fin a, ((i : ℕ) < r ↔ (j : ℕ) < r) ∨ m i j = 0
def conjN (m n : Matrix (Fin a) (Fin a) R) (x : BlockIx a r → R) : BlockIx a r → R :=
  fun p => (m * nilM x * n) p.1.1 p.1.2
end GlobalTheory.LeviConstTerm


