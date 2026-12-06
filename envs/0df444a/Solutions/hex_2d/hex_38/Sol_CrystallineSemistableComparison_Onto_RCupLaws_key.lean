-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.RCupLaws.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:37:58.880324+00:00
-- url     : https://prove2.me/submissions/68f0e084-4e49-4416-82d9-2b4a6b8c2c0a

import Mathlib
import Definitions.hex_84.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_HodgeKill
import Definitions.hex_52.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_TfBaseField
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlexanderWhitneyDiagonalSwapHomotopyStatement
import Definitions.hex_85.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NullClassVanishing_CupLaws
import Theorems.hex_e0.hex_47.Thm_CrystallineSemistableComparison_Onto_RCupLaws_phi_d
import Theorems.hex_1b.hex_80.Thm_CrystallineSemistableComparison_Onto_RCupLaws_d_hc
import Theorems.hex_65.hex_07.Thm_CrystallineSemistableComparison_Onto_RCupLaws_phi_aw
import Theorems.hex_04.hex_4d.Thm_CrystallineSemistableComparison_Onto_RCupLaws_phi_wa
import Theorems.hex_1c.hex_95.Thm_GlobalTheory_CompanionTheory_AltForm_In_zero
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_CompanionTheory_AltForm_Rep_zero
import Theorems.hex_51.hex_9c.Thm_GlobalTheory_T_exists_alexanderWhitneyDiagonal_swap_homotopy
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_2c.hex_89.Thm_P2M_UpperTheory_Reformulated_B_AlternatingSumZero_alt_sum_zero__63f680df5f4c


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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry
universe w v u
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.RCupLaws
open GlobalTheory.EtC
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {F₁ F₂ F₃ : C ⥤ ModuleCat.{w} R}
variable (P : CH.Pairing F₁ F₂ F₃) {p q : ℕ} (f : CH.Cn F₁ p) (g : CH.Cn F₂ q)
namespace CrystallineSemistableComparison.Onto.RCupLaws
theorem _root_.solution (P' : CH.Pairing F₂ F₁ F₃) (hP : ∀ T x y, P'.μ T y x = P.μ T x y) (hf : CH.d F₁ p f = 0)
    (hg : CH.d F₂ q g = 0) {n : ℕ} (h : p + q = n) (h' : q + p = n) :
    P.cupC h f g - (-1 : ℤ) ^ (p * q) • P'.cupC h' g f ∈ (CH.cx F₃).B n := by
  obtain ⟨hh, -, hd0, hds⟩ := GlobalTheory.T.exists_alexanderWhitneyDiagonal_swap_homotopy
  have ev : ∀ s : ComposableArrows C n,
      (P.cupC h f g - (-1 : ℤ) ^ (p * q) • P'.cupC h' g f) s = phi P f g s (Pr.aw n - Pr.wa n) := by
    intro s
    rw [map_sub, phi_aw P f g h, phi_wa P f g h', ← hP, ← CrystallineSemistableComparison.Auxff.cupC_apply P' h' g f s]
    rfl
  cases n with
  | zero =>
    have e0 : P.cupC h f g - (-1 : ℤ) ^ (p * q) • P'.cupC h' g f = 0 := funext fun s => by
      rw [ev, ← hd0, phi_d P f g hf hg]
      rfl
    rw [e0]
    exact zero_mem _
  | succ N =>
    refine ⟨hc P f g (hh N), funext fun s => ?_⟩
    rw [ev, ← hds N, map_add, phi_d P f g hf hg, zero_add]
    exact d_hc P f g (hh N) s
end CrystallineSemistableComparison.Onto.RCupLaws
