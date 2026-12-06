-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Eig.IndexUAAux.unip_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:37:29.618076+00:00
-- url     : https://prove2.me/submissions/362dbbdb-79a7-4c91-9d7c-e59153f87422

import Definitions.hex_19.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_EigInert
import Definitions.hex_6f.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_JacquetLemma
import Definitions.hex_10.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealWeight
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued
import Definitions.hex_d8.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertEigenvalues_IndexUA
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.BCT GlobalTheory.BorelUMod GlobalTheory.LGrp
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.F.Eig.IndexUAAux
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
omit [Valued L (WithZero (Multiplicative ℤ))]
namespace PositivityTheory.Rg.BcB.F.Eig.IndexUAAux
theorem _root_.solution {σ : L →+* L} (g : GU σ n) :
    IsUnipU g ↔ ∀ i j, j ≤ i → ((((g : GL (Fin n) L) : Matrix (Fin n) (Fin n) L)) - 1) i j = 0 := by
  constructor
  · rintro ⟨hB, hD⟩ i j hji
    rcases hji.lt_or_eq with hlt | rfl
    · rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hlt), hB i j hlt, sub_zero]
    · rw [Matrix.sub_apply, Matrix.one_apply_eq, hD _, sub_self]
  · intro h
    refine ⟨fun i j hji => ?_, fun i => ?_⟩
    · have h1 := h i j hji.le
      rwa [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hji), sub_zero] at h1
    · have h1 := h i i le_rfl
      rwa [Matrix.sub_apply, Matrix.one_apply_eq, sub_eq_zero] at h1
end PositivityTheory.Rg.BcB.F.Eig.IndexUAAux
