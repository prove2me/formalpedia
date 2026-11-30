-- Prove2me | solution 1 for GlobalTheory.JumpDescent.mul_mem_Fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T18:47:07.05375+00:00
-- url     : https://prove2.me/submissions/6d5c879e-6d9b-4169-8634-d98a373c3d51

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_b3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescent
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpDescent
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
namespace GlobalTheory.JumpDescent
theorem _root_.solution (K : FinExt l) (a : ℤ) (c : Om l) (b : P.R.BdR) (hb : b ∈ (P.PD K).Fil a) :
    algebraMap (Om l) P.R.BdR c * b ∈ (P.PD K).Fil a := by
  obtain ⟨E, hc⟩ : ∃ E : FinExt l, c ∈ E.1 := ⟨⟨IntermediateField.adjoin ℚ_[l] {c},
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral c)⟩,
    IntermediateField.mem_adjoin_simple_self _ c⟩
  have h : b ∈ (((P.PD K).Fil a : Submodule ↥K.1 P.R.BdR) : Set P.R.BdR) := hb
  rw [P.PD_Fil K E a] at h
  have h2 : (⟨c, hc⟩ : ↥E.1) • b ∈
      (((P.PD E).Fil a : Submodule ↥E.1 P.R.BdR) : Set P.R.BdR) := Submodule.smul_mem _ _ h
  rw [P.PD_Fil E K a, Algebra.smul_def] at h2
  exact h2
end GlobalTheory.JumpDescent
