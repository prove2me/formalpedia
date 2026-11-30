-- Prove2me | solution 1 for GlobalTheory.PZ.LTExists.resCard_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:12:23.908896+00:00
-- url     : https://prove2.me/submissions/10f2d18c-a12e-4f29-a547-74551d06b86b

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_2f.hex_ee.Def_GroundTheory_LocalFields_LubinTateUnramified
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_a9.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInfMaximalUnramified
import Theorems.hex_5e.hex_ad.Thm_GlobalTheory_PZ_LTExists_finrank_inf_maximalUnramified
import Theorems.hex_2d.hex_95.Thm_GlobalTheory_PZ_LTExists_kur_eq
import Theorems.hex_32.hex_35.Thm_GroundTheory_LocalField_card_residueField_eq_pow_residueDegree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup IntermediateField
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTExists
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable (l : ℕ) [Fact l.Prime]
attribute [local instance] omRel
attribute [local instance] omTop omExt
variable {l}
namespace GlobalTheory.PZ.LTExists
theorem _root_.solution (K : FinExt l) : haveI := K.2; resCard K = Nat.card 𝓀[↥K.1] := by
  haveI := K.2
  rw [card_residueField_eq_pow_residueDegree ℚ_[l] ↥K.1, GroundTheory.LocalField.Padic.card_residueField,
    resCard, K0, kur_eq, finrank_inf_maximalUnramified]
end GlobalTheory.PZ.LTExists
