-- Prove2me | solution 1 for GlobalTheory.T.exists_mirabolic_scalar_unitary_decomposition_archimedean
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:29:59.861059+00:00
-- url     : https://prove2.me/submissions/ecb5b93b-bf66-4244-907a-e6f5aa9de131

import Mathlib
import Definitions.hex_2d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMirabolicScalarUnitaryDecompositionArchime
import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_f9.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMirabolicScalarUnitaryDecompositionArchimeStatement
import Theorems.hex_b9.hex_12.Thm_GlobalTheory_IwasawaLast_iwasawa_lastRow
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (m : ℕ) (y : GL (Fin (m + 1)) (Cinf E)), ∃ (p : GL (Fin (m + 1)) (Cinf E)) (ρ : (Cinf E)ˣ) (k : Kinf E (m + 1)), (∀ j, (p : Matrix (Fin (m + 1)) (Fin (m + 1)) (Cinf E)) (Fin.last m) j = if j = Fin.last m then 1 else 0) ∧ y = p * Units.map (Matrix.scalar (Fin (m + 1)) : Cinf E →+* Matrix (Fin (m + 1)) (Fin (m + 1)) (Cinf E)).toMonoidHom ρ * Unitary.toUnits k := by
  first | exact @GlobalTheory.IwasawaLast.iwasawa_lastRow | exact GlobalTheory.IwasawaLast.iwasawa_lastRow | (intros; apply GlobalTheory.IwasawaLast.iwasawa_lastRow <;> assumption)
end _root_.GlobalTheory.T
