-- Prove2me | solution 1 for GlobalTheory.CrysCharJumps.hasJumps_inv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:16:02.683566+00:00
-- url     : https://prove2.me/submissions/f54c392f-5c7c-426b-814d-dfd2da77e9a6

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_0e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineTwistCrystallineCharacterJumpsShift
import Definitions.hex_51.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysInvAndHodgeTateJumpsNegStatement
import Definitions.hex_f9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystallineCharJumpOneStatement
import Definitions.hex_d4.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedCharIsCrystallineHodgeTateZeroStatement
import Definitions.hex_24.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCharactersGivenJumpsUnramifiedTwists
import Theorems.hex_07.hex_88.Thm_GlobalTheory_CrysCharJumps_charL_val
import Theorems.hex_0d.hex_c8.Thm_GlobalTheory_T_isCrys_inv_and_hodgeTate_jumps_neg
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
theorem solution (hT : LocTied l P AI) {χ : ↥(GK K) →* (↥(OL LL))ˣ}
    {f : (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) → ℤ} (hχ : HasJumps P K LL χ f) :
    HasJumps P K LL χ⁻¹ (-f) := by
  have he : Formalism.MainNotions.tableLineDegreeTwo.charL (LL := ↥LL.1) χ⁻¹ = (Formalism.MainNotions.tableLineDegreeTwo.charL (LL := ↥LL.1) χ)⁻¹ := by
    refine MonoidHom.ext fun x => ?_
    simp only [Formalism.MainNotions.tableLineDegreeTwo.charL, MonoidHom.comp_apply, MonoidHom.inv_apply, map_inv]
  obtain ⟨h1, h2⟩ := GlobalTheory.T.isCrys_inv_and_hodgeTate_jumps_neg l P AI hT K LL (Formalism.MainNotions.tableLineDegreeTwo.charL (LL := ↥LL.1) χ) f hχ.2.1 hχ.2.2
  refine ⟨?_, he ▸ h1, fun τ b => by rw [he, h2]; rfl⟩
  have : (fun x => ((Formalism.MainNotions.tableLineDegreeTwo.charL (LL := ↥LL.1) χ⁻¹ x : (↥LL.1)ˣ) : ↥LL.1)) =
      (fun x => ((Formalism.MainNotions.tableLineDegreeTwo.charL (LL := ↥LL.1) χ x : (↥LL.1)ˣ) : ↥LL.1)) ∘ (fun x => x⁻¹) := by
    funext x
    simp only [Function.comp_apply, charL_val, MonoidHom.inv_apply, map_inv]
  rw [this]
  exact hχ.1.comp continuous_inv
