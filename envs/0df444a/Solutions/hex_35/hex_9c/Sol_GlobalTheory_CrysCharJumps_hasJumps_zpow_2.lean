-- Prove2me | solution 2 for GlobalTheory.CrysCharJumps.hasJumps_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:17.242371+00:00
-- url     : https://prove2.me/submissions/331c22f7-e4db-4310-b8b5-0a1f800483b1

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_0e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineTwistCrystallineCharacterJumpsShift
import Definitions.hex_51.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysInvAndHodgeTateJumpsNegStatement
import Definitions.hex_f9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystallineCharJumpOneStatement
import Definitions.hex_d4.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedCharIsCrystallineHodgeTateZeroStatement
import Definitions.hex_24.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCharactersGivenJumpsUnramifiedTwists
import Theorems.hex_7e.hex_1d.Thm_GlobalTheory_CrysCharJumps_hasJumps_one
import Theorems.hex_0b.hex_c1.Thm_GlobalTheory_CrysCharJumps_hasJumps_mul
import Theorems.hex_13.hex_73.Thm_GlobalTheory_CrysCharJumps_hasJumps_inv
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.CrysCharJumps
open Classical
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (K LL : FinExt l)
variable {P K LL}
namespace GlobalTheory.CrysCharJumps
theorem _root_.solution (hT : LocTied l P AI) {χ : ↥(GK K) →* (↥(OL LL))ˣ}
    {f : (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) → ℤ} (hχ : HasJumps P K LL χ f) (k : ℤ) :
    HasJumps P K LL (χ ^ k) (k • f) := by
  induction k using Int.induction_on with
  | zero =>
    rw [zpow_zero, zero_smul]
    exact hasJumps_one AI hT
  | succ k ih =>
    rw [zpow_add_one, add_smul, one_smul]
    exact hasJumps_mul AI hT ih hχ
  | pred k ih =>
    rw [zpow_sub_one, sub_smul, one_smul, sub_eq_add_neg]
    exact hasJumps_mul AI hT ih (hasJumps_inv AI hT hχ)
end GlobalTheory.CrysCharJumps
