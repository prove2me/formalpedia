-- Prove2me | solution 1 for GlobalTheory.Published.LanglandsSumTests.rank_zero_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:18:00.466477+00:00
-- url     : https://prove2.me/submissions/e0d5227e-15b9-4ea3-9b8a-c67232dd573c

import Mathlib
import Definitions.hex_db.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsSumMultiplicityOne_ba179bc8104ed7c4
import Definitions.hex_ec.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivProdIrrZero
import Definitions.hex_cb.hex_40.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NonemptyEquivParIndZero_c8508f005ecf5534
import Theorems.hex_8e.hex_27.Thm_GlobalTheory_Published_LanglandsSumTests_nonempty_equiv_parInd_zero
import Theorems.hex_22.hex_a4.Thm_GlobalTheory_Published_LanglandsSumTests_isL_rank_zero
import Theorems.hex_a3.hex_5f.Thm_GlobalTheory_LocGL_Tests_nonempty_equiv_parInd_zero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d4.hex_f7.Thm_GlobalTheory_SmGL_isIrreducible_ofChar
import Theorems.hex_14.hex_2e.Thm_GlobalTheory_SmGL_jhMult_congr_left
import Theorems.hex_9f.hex_07.Thm_GlobalTheory_SmGL_jhMult_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocGL.ProjLine Matrix
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.LanglandsSumTests
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {χ : kˣ →* ℂˣ}
namespace GlobalTheory.Published.LanglandsSumTests
theorem _root_.solution (𝔪 𝔫 : Multiset (Segment k)) (π₁ π₂ : IrrRep (GL (Fin 0) k)) (h₁ : IsL 𝔪 π₁.ρ)
    (h₂ : IsL 𝔫 π₂.ρ) : (∃ π : IrrRep (GL (Fin (0 + 0)) k), IsL (𝔪 + 𝔫) π.ρ) ∧
      ∀ π : IrrRep (GL (Fin (0 + 0)) k), IsL (𝔪 + 𝔫) π.ρ → jhMult π.ρ (prod₂ π₁.ρ π₂.ρ) = 1 := by
  obtain ⟨rfl, ⟨a⟩⟩ := isL_rank_zero h₁
  obtain ⟨rfl, ⟨b⟩⟩ := isL_rank_zero h₂
  refine ⟨⟨π₁, h₁⟩, fun π h => ?_⟩
  obtain ⟨-, ⟨c⟩⟩ := isL_rank_zero h
  obtain ⟨φ⟩ := nonempty_equiv_parInd_zero (two (stdSum (rfl : 0 + 0 = 0 + 0)))
    ((extTensor π₁.ρ π₂.ρ).comp (leviTwo k _ _).symm.toMonoidHom)
    ((TensorProduct.lid ℂ ℂ).symm.trans (TensorProduct.congr a.symm.toLinearEquiv b.symm.toLinearEquiv))
  have h1 := jhMult_congr_right (detRep (Fin 0) (1 : kˣ →* ℂˣ)) φ
  rw [jhMult_self (σ := detRep (Fin 0) (1 : kˣ →* ℂˣ)) (isIrreducible_ofChar _)] at h1
  exact (jhMult_congr_left c _).trans h1.symm
end GlobalTheory.Published.LanglandsSumTests
