-- Prove2me | Definitions.hex_51.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermSliceContinuousInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermSliceContinuousInvariant
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:39:22.608843+00:00
-- url     : https://prove2.me/theorems/5159726e-f252-577e-8e26-e111f9db04e2
-- title:
--   Constant Term Slice Continuous Invariant
-- statement:
--   Definitions and structural lemmas for Constant Term Slice Continuous Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermSliceContinuousInvariant.lean

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_aa.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkGLOneCorner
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
noncomputable section
namespace GlobalTheory.SliceTwo
open GlobalTheory.LeviGA
section Shear
variable {R : Type} [CommRing R] {a r : ℕ}
def shear (D : Matrix (Fin a) (Fin a) R) (x : BlockIx a r → R) : BlockIx a r → R :=
  fun p => (nilM x * D) p.1.1 p.1.2
end Shear
end GlobalTheory.SliceTwo
end


