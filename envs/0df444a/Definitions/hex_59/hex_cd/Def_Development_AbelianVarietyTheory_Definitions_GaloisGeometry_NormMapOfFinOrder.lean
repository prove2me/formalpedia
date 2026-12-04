-- Prove2me | Definitions.hex_59.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormMapOfFinOrder
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormMapOfFinOrder
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T15:40:30.890372+00:00
-- url     : https://prove2.me/theorems/59cd4745-7050-5a35-b47f-613d53e7c6c8
-- title:
--   Norm Map Of Fin Order
-- statement:
--   Definitions and structural lemmas for Norm Map Of Fin Order, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NormMapOfFinOrder.lean

import Mathlib
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CharacterValueAtT
import Definitions.hex_6a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValLocCharUnit
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Theorems.hex_23.hex_01.Thm_Formalism_L2_Indef_IndefRows_detId

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GO
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Ker
def chiLat {D : D7} {X : Fields} (s : Seam D X) (χ : TaylorLogMetric.IdE D → ℂ) (n : ℕ) (N : Submodule (𝓞 X.E) (Sp X.E n)) : ℂ :=
  χ (TaylorLogMetric.detId D (StandardLatticesGL3.stdL D n) (s.lat N))
end GlobalTheory.GO


