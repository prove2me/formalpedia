-- Prove2me | solution 2 for GlobalTheory.DualOne.isCrys_of_isDual1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:31.786107+00:00
-- url     : https://prove2.me/submissions/e55d7463-2b60-423c-a19e-1142e704d499

import Mathlib
import Definitions.hex_32.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CycZpowCrysDRJump
import Definitions.hex_a7.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiedIsCrysDual
import Definitions.hex_8b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodRingsRegularPhiSurjectiveFil
import Definitions.hex_30.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineTwistCrystallineCharacterJumpsShiftStatement
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_8e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTwistRepDualOfPairing
import Theorems.hex_0c.hex_30.Thm_GlobalTheory_DualOne_isTwistRep_dual_of_pairing
import Theorems.hex_cf.hex_e9.Thm_GlobalTheory_CycPow_cyc_zpow_crys_dR_jump
import Theorems.hex_31.hex_06.Thm_GlobalTheory_DRFil_Adapted_dual
import Theorems.hex_ec.hex_2c.Thm_GlobalTheory_MemLoc_tied_regular_and_onto
import Theorems.hex_18.hex_d2.Thm_GlobalTheory_Per_TiedDual_tied_isCrys_dual
import Theorems.hex_cd.hex_2b.Thm_GlobalTheory_T_crystalline_twist_crystallineCharacter_jumps_shift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.DualOne
namespace GlobalTheory.DualOne
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K LL : FinExt l) (V : Type) [AddCommGroup V] [Module ↥LL.1 V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] ↥LL.1 V] [FiniteDimensional ↥LL.1 V] (ρ : Representation ↥LL.1 ↥(GK K) V) (V' : Type) [AddCommGroup V'] [Module ↥LL.1 V'] [Module ℚ_[l] V'] [IsScalarTower ℚ_[l] ↥LL.1 V'] [FiniteDimensional ↥LL.1 V'] (ρ' : Representation ↥LL.1 ↥(GK K) V') (m : V →ₗ[↥LL.1] V' →ₗ[↥LL.1] ↥LL.1), IsDual1 (P.PD K) ρ ρ' m → IsCrys (P.PD K) ρ → IsCrys (P.PD K) ρ' := by
  intro l _ P AI hT K LL V _ _ _ _ _ ρ V' _ _ _ _ _ ρ' m hD hρ
  obtain ⟨h1, -, h2, h3⟩ := hD
  have htw := isTwistRep_dual_of_pairing ρ ρ' _ m h1 h2 h3
  have hreg := (GlobalTheory.MemLoc.tied_regular_and_onto l P AI hT).1
  have hdual := GlobalTheory.Per.TiedDual.tied_isCrys_dual l P AI hT hreg K LL V ρ hρ
  have hcyc := (GlobalTheory.CycPow.cyc_zpow_crys_dR_jump l P AI hT K LL 1).1
  rw [zpow_one] at hcyc
  exact (GlobalTheory.T.crystalline_twist_crystallineCharacter_jumps_shift l P AI hT K LL _ ρ.dual V' ρ' _ htw hcyc hdual).1
end GlobalTheory.DualOne
