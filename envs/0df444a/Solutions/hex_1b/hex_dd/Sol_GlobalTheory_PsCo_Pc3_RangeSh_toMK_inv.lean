-- Prove2me | solution 1 for GlobalTheory.PsCo.Pc3.RangeSh.toMK_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:29:47.521623+00:00
-- url     : https://prove2.me/submissions/15c0f16c-786d-4040-a124-7d85c446a5bc

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_f4.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastRest
import Definitions.hex_76.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyEntriesConjLeftRightMul
import Definitions.hex_b0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffDiagBlockNormContInv
import Definitions.hex_0f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactPseudoUnitaryOffDiagNormSublevelStatement
import Definitions.hex_4e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitarySignsHaarIsMulRightInvariant
import Definitions.hex_25.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeIntegratedOperatorRangesPolynomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial GlobalTheory.OpTrace
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3 GlobalTheory.PsCo.Pc3.RangeSh
variable {n : ℕ}
namespace GlobalTheory.PsCo.Pc3.RangeSh
theorem _root_.solution {ε : Fin n → Bool} (k : KG ε) : toM ((k : UJ ε)⁻¹) = (toMK k).conjTranspose := by
  have h1 : toMK k * star (toMK k) = 1 := Unitary.mul_star_self_of_mem k.2.1
  exact Units.inv_eq_of_mul_eq_one_right h1
end GlobalTheory.PsCo.Pc3.RangeSh
