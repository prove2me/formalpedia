-- Prove2me | Definitions.hex_f7.hex_c9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PhiAIter
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PhiAIter
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:25:43.739909+00:00
-- url     : https://prove2.me/theorems/f7c9a8c8-67bc-5b5d-8e96-177ce17b3e28
-- title:
--   Phi AIter
-- statement:
--   Definitions and structural lemmas for Phi AIter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusFactorisation/PhiAIter.lean

import Mathlib
import Definitions.hex_b0.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_ExistsAlpha
import Definitions.hex_ac.hex_ce.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_NuPull
import Definitions.hex_c6.hex_6a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_BcTens
import Definitions.hex_05.hex_95.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_SmoothModelFiniteLengthLink
import Definitions.hex_c2.hex_b4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_LsSeqEq
import Definitions.hex_20.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthOfLseqFirstStatement
import Definitions.hex_e6.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitDivisibleOfVanishingLevelStatement
import Definitions.hex_ae.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleFiniteLimitOfLseqStatement
import Definitions.hex_4a.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedCokernelLimitToLevelStatement
import Theorems.hex_fd.hex_2e.Thm_CrystallineSemistableComparison_Pb_bW_red
import Theorems.hex_26.hex_e9.Thm_CrystallineSemistableComparison_Pb_mu_red
import Theorems.hex_12.hex_49.Thm_CrystallineSemistableComparison_Pb_nu_red
import Theorems.hex_44.hex_d9.Thm_GlobalTheory_CompanionTheory_CrisBaseChange_bW_red
import Theorems.hex_8c.hex_9b.Thm_GlobalTheory_CompanionTheory_NuRed_nu_red
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg
namespace CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : Res l K)
def sT (M : Model l K) (j : ℕ) : Sys.{1} (AW r) := HMS r M j
def sH (M : Model l K) (j : ℕ) : Sys.{1} (AW r) := M.HS true j
def gH (M : Model l K) (j : ℕ) : Sys.Hom (HSW r M j) (sT r M j) (algebraMap (WittVector l r.k) (AW r)) :=
  ⟨fun n => bW r M n j, fun n y => bW_red r M n j y⟩
def ψA (N : ℕ) : AW r →+* AW r := Mid.phiA l N
variable {N : ℕ} (hT : Mid.TeichmullerCongruence r N)
def nuH (M : Model l K) (j : ℕ) : Sys.Hom (sH r M j) (sT r M j) (ψA r N) := ⟨fun n => Mid.nu r M n j hT, fun n x => nu_red r hT M n j x⟩
def muH (M : Model l K) (j : ℕ) : Sys.Hom (sT r M j) (sH r M j) (RingHom.id _) := ⟨fun n => Mid.mu r M n j hT, fun n x => mu_red r hT M n j x⟩
def betaP (M : Model l K) (j : ℕ) : AL r M j →ₗ[(per l K).A] HL M j where
  toFun w := Fa.beta (A := AW r) (gH r M j) (muH r hT M j) w
  map_add' := (Fa.beta (A := AW r) (gH r M j) (muH r hT M j)).map_add
  map_smul' a w := (Fa.beta (A := AW r) (gH r M j) (muH r hT M j)).map_smul (ofA r a) w
def φA : AW r →+* AW r := ACris.phi ℂ_[l] l
def σA (σ : Gal(PadicAlgCl l/K)) : AW r →+* AW r := ACris.galCris σ
def Pinned (F : Fac r N) : Prop := ∀ M : Model l K, M.Sm → ∀ j, Fa.Pin l (gH r M j) (nuH r hT M j) (F.e M j) (F.α M j) ∧
  ∀ w, F.β M j w = Fa.beta (gH r M j) (muH r hT M j) w
def MuNu : Prop := ∀ (M : Model l K) (n j : ℕ) (x : B.Hc (B.schFn M.p) (okToOC l K) true n j),
  Mid.mu r M n j hT (Mid.nu r M n j hT x) = (⇑(B.phiHc (B.schFn M.p) (okToOC l K) n j))^[N] x
end CrystallineSemistableComparison.Pb


