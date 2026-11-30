-- Prove2me | solution 1 for GlobalTheory.PMC.LTCont.norm_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:16:08.814864+00:00
-- url     : https://prove2.me/submissions/44981711-ea39-4bbf-9a81-eb57a916e812

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_0d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInfMaximalUnramifiedExtension
import Definitions.hex_12.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LubinTateCharacterContinuous
import Theorems.hex_80.hex_02.Thm_GroundTheory_LocalField_FormalGroup_valuation_algebraMap_lt_one_of_irreducible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC
open ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup GlobalTheory.PZ.LTExist
open GlobalTheory GlobalTheory.PMC GlobalTheory.PMC.LTCont
variable {l : ℕ} [Fact l.Prime]
attribute [local instance] omRel om_isValuativeTopology om_valuativeExtension finExt_finiteDimensional
namespace GlobalTheory.PMC.LTCont
theorem _root_.solution {K : FinExt l} {π : ↥(OL K)} (hπ : Irreducible π) : ‖((π : ↥K.1) : Om l)‖ < 1 := by
  have hπ' : Irreducible ((intEquiv K).symm π) := (MulEquiv.irreducible_iff (intEquiv K).symm).mpr hπ
  have h := valuation_algebraMap_lt_one_of_irreducible (L := Om l) hπ'
  rw [← map_one (valuation (Om l)), ← (valuation (Om l)).vlt_iff_lt] at h
  have h' : ¬ ((1 : Om l) ≤ᵥ ((π : ↥K.1) : Om l)) := h
  rw [om_vle_iff, norm_one] at h'
  exact not_le.mp h'
end GlobalTheory.PMC.LTCont
