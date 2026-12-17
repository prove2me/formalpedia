-- Prove2me | solution 1 for GlobalTheory.GoodPos.exists_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:43:30.566397+00:00
-- url     : https://prove2.me/submissions/12a8a5e9-fb49-4484-92ed-2e47233fa14a

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_b0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartTraceCharacterIdempotentInverseDiffere
import Definitions.hex_83.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittProjAnisotropicMulVecLeviEq
import Definitions.hex_fb.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSumFrame
import Definitions.hex_82.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsTameFinitePlaceHermitianAll
import Definitions.hex_d3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmulColMul
import Definitions.hex_53.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IncAdjYZeroMulVec
import Definitions.hex_3c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLatticesGoodPositionAllPlaces
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_a3.Thm_Formalism_FourierDecayAlt_P_RootChangeOfVariables_jac
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_ca.hex_29.Thm_GlobalTheory_FinPl_exists_selfDual_mono_idele
import Theorems.hex_9d.hex_38.Thm_GlobalTheory_WeilAtPlace_isSelfDualC_frameLat
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Matrix ValuativeRel IsLocalRing
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl GlobalTheory.FinPlLoc GlobalTheory.IwaPlace NumberField Filter
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.GoodPos
variable {D : D7}
variable {c : Comm D} {v : VCom c} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {ι : Type} {o : TDat c k ι}
namespace GlobalTheory.GoodPos
theorem _root_.solution (hc : c.Is) (M : ∀ j ρ h, Lat (c.bes j ρ h).V₀) (hM : ∀ j ρ h, IsSelfDualC _ (M j ρ h))
    (b b' : ∀ ρ, Fin ρ → (AE D)ˣ) : ∃ N : ∀ j, Lat (c.V j), (∀ j, IsSelfDualC _ (N j)) ∧
      (∀ j ρ h, HasIdeals (c.bes j ρ h).d (N j) (M j ρ h) (b ρ)) ∧
      ∀ j ρ h, HasIdeals (c.jac j ρ h).d (N (j + 1)) (c.x (j + 1)).L (b' ρ) := by
  have HB : ∀ j, ∃ N : Lat (c.V j), IsSelfDualC _ N ∧ ∀ ρ h, HasIdeals (c.bes j ρ h).d N (M j ρ h) (b ρ) := fun j => by
    by_cases hex : ∃ ρ, j + 2 * ρ + 2 = D.R.m
    · obtain ⟨ρ, h⟩ := hex
      obtain ⟨N, h1, h2⟩ := GlobalTheory.FinPl.exists_selfDual_mono_idele D _ _ ρ (c.bes j ρ h).d (M j ρ h) (hM j ρ h) (b ρ)
      refine ⟨N, h1, fun ρ' h' => ?_⟩
      obtain rfl : ρ = ρ' := by omega
      exact h2
    · exact ⟨_, GlobalTheory.WeilAtPlace.isSelfDualC_frameLat _, fun ρ h => absurd ⟨ρ, h⟩ hex⟩
  have H1 : ∀ j, ∃ N : Lat (c.V (j + 1)), IsSelfDualC _ N ∧
      (∀ ρ h, HasIdeals (c.bes (j + 1) ρ h).d N (M (j + 1) ρ h) (b ρ)) ∧
      ∀ ρ h, HasIdeals (c.jac j ρ h).d N (c.x (j + 1)).L (b' ρ) := fun j => by
    by_cases hex : ∃ ρ, j + 2 * ρ + 2 = D.R.m
    · obtain ⟨ρ, h⟩ := hex
      obtain ⟨N, h1, h2⟩ := GlobalTheory.FinPl.exists_selfDual_mono_idele D _ _ ρ (c.jac j ρ h).d (c.x (j + 1)).L (hc.x (j + 1) (by omega)).sd (b' ρ)
      refine ⟨N, h1, fun ρ' h' => by omega, fun ρ' h' => ?_⟩
      obtain rfl : ρ = ρ' := by omega
      exact h2
    · obtain ⟨N, h1, h2⟩ := HB (j + 1)
      exact ⟨N, h1, h2, fun ρ h => absurd ⟨ρ, h⟩ hex⟩
  obtain ⟨N₀, h0, h0'⟩ := HB 0
  choose N₁ h1 h2 h3 using H1
  refine ⟨fun j => Nat.casesOn (motive := fun j => Lat (c.V j)) j N₀ N₁, fun j => ?_, fun j => ?_, h3⟩
  · cases j
    exacts [h0, h1 _]
  · cases j
    exacts [h0', h2 _]
end GlobalTheory.GoodPos
