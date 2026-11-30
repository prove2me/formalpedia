-- Prove2me | Definitions.hex_f7.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightSpaceCoefficientSpaceEqExtremalTensorLine
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightSpaceCoefficientSpaceEqExtremalTensorLine
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:37:59.301491+00:00
-- url     : https://prove2.me/theorems/f7b889ee-5ce1-5398-a885-038cda84b7c9
-- title:
--   Weight Space Coefficient Space Eq Extremal Tensor Line
-- statement:
--   Definitions and structural lemmas for Weight Space Coefficient Space Eq Extremal Tensor Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightSpaceCoefficientSpaceEqExtremalTensorLine.lean

import Mathlib
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_2c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualWeylHighestWeightSpaceLineField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
namespace GlobalTheory.CoefWtLine
open Formalism.GradedWeylDivisibility
open Classical in

def blkW (ι : Type) (n : ℕ) : ι × Fin n × Fin n → ι → Fin n → ℕ :=
  fun v => Pi.single v.1 (Pi.single v.2.1 1)
end GlobalTheory.CoefWtLine


