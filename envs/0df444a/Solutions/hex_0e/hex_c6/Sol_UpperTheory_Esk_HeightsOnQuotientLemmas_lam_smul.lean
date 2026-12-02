-- Prove2me | solution 1 for UpperTheory.Esk.HeightsOnQuotientLemmas.lam_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T09:43:41.559964+00:00
-- url     : https://prove2.me/submissions/78a96cc3-7ebd-4566-846b-a147ff72f93f

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof
import Theorems.hex_bb.hex_27.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_vecMul_ne
import Theorems.hex_b9.hex_c2.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_htY_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HeightsOnQuotientLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.HeightsOnQuotientLemmas
theorem _root_.solution (hA : D.Ax) (T : ℝ) (δ : PG F) (y : D.Y) (h : y ∈ D.abelian₂ T) : δ • y ∈ D.abelian₂ T := by
  obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective δ
  simp only [Dat.abelian₂, Set.mem_ofPred_eq] at h ⊢
  intro s hs
  rw [htY_smul D hA s hs d y]
  exact h _ (vecMul_ne hs d)
end UpperTheory.Esk.HeightsOnQuotientLemmas
