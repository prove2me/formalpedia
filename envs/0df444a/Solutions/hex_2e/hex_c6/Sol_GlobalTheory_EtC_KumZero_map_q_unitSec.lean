-- Prove2me | solution 1 for GlobalTheory.EtC.KumZero.map_q_unitSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T14:04:28.849586+00:00
-- url     : https://prove2.me/submissions/8b0e0406-859d-46a5-8056-9864b183c694

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_4a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKummerBoundaryEtaleCohomologyStatement
import Definitions.hex_3c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeZeroSectionClassPropertiesStatement
import Definitions.hex_0c.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveMultiplicativeGroupSectionsUnits
import Definitions.hex_e0.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqPowOfKummerClassOfUnitEqZero
import Theorems.hex_8e.hex_52.Thm_GlobalTheory_EtC_KumZero_sec_map_zsmul
import Theorems.hex_96.hex_25.Thm_GlobalTheory_EtC_KumZero_smul_unitSec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KumZero
namespace GlobalTheory.EtC.KumZero
theorem _root_.solution (q : ℕ) {X : Scheme.{0}} (v : (Γ(X, ⊤))ˣ) :
    Sec.map ((q : ℤ) • 𝟙 Gm) (unitSec v) = unitSec (v ^ q) := by
  rw [sec_map_zsmul, ← smul_unitSec]
  rfl
end GlobalTheory.EtC.KumZero
