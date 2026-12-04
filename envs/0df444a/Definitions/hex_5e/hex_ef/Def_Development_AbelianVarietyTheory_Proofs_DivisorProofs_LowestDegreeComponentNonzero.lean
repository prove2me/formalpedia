-- Prove2me | Definitions.hex_5e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentNonzero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentNonzero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T16:40:44.682378+00:00
-- url     : https://prove2.me/theorems/5eef3897-eee0-58eb-9022-bed112c28bf9
-- title:
--   Lowest Degree Component Nonzero
-- statement:
--   Definitions and structural lemmas for Lowest Degree Component Nonzero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestDegreeComponentNonzero.lean

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_18.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormExists
import Definitions.hex_0c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroEquivariantPairingHasForm
import Definitions.hex_75.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointMixedLower
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair GlobalTheory.FockSplit
namespace GlobalTheory.KFixIrr.LowMinor
variable {P Q R S : ℕ}
end GlobalTheory.KFixIrr.LowMinor
namespace GlobalTheory.KFixIrr.LowMinor
variable {P Q R S : ℕ}
def wit (P Q R S : ℕ) (h : P ≤ R) (h' : Q ≤ S) (k k' : ℕ) : Pol P Q R S :=
  rename (jR P Q R S) (detR P Q R h ^ k) * rename (jS P Q R S) (detS P Q S h' ^ k')
end GlobalTheory.KFixIrr.LowMinor
namespace GlobalTheory.KFixIrr
end GlobalTheory.KFixIrr
end


