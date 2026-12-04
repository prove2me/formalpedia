-- Prove2me | solution 1 for GlobalTheory.PsCo.Pc3.RangeSh.conj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:20:28.226938+00:00
-- url     : https://prove2.me/submissions/6dda7232-9089-4e23-a0c2-96e8ea9a550f

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_f4.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastRest
import Definitions.hex_76.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyEntriesConjLeftRightMul
import Definitions.hex_b0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffDiagBlockNormContInv
import Definitions.hex_0f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactPseudoUnitaryOffDiagNormSublevelStatement
import Definitions.hex_4e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitarySignsHaarIsMulRightInvariant
import Definitions.hex_25.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeIntegratedOperatorRangesPolynomial
import Theorems.hex_89.hex_fa.Thm_GlobalTheory_PsCo_Pc3_RangeSh_mem_polyK
import Theorems.hex_00.hex_8f.Thm_GlobalTheory_PsCo_Pc3_RangeSh_conj_ev
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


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
theorem _root_.solution {ε : Fin n → Bool} {d : ℕ} {F : KG ε → ℂ} (hF : F ∈ polyK ε d) :
    (fun k => conj (F k)) ∈ polyK ε d := by
  obtain ⟨P, hP, h⟩ := mem_polyK.1 hF
  obtain ⟨Q, hQ, hQe⟩ := conj_ev P
  exact mem_polyK.2 ⟨Q, hQ.trans hP, fun k => by rw [h, hQe]⟩
end GlobalTheory.PsCo.Pc3.RangeSh
