-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RedCov.First.first_witt_vector_isotropic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:47:43.229665+00:00
-- url     : https://prove2.me/submissions/36451020-2809-41fa-9072-5bc0e77fe54d

import Mathlib
import Definitions.hex_0c.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CvecSurjective
import Definitions.hex_74.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmallHeightVectorIsotropicStatement
import Definitions.hex_6e.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryPointsHeightBoundCompactStatement
import Definitions.hex_ba.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryPointsHeightBoundFiniteStatement
import Definitions.hex_73.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusSiegelHeightLowerBoundStatement
import Definitions.hex_05.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReductionTheoryHeightBound
import Theorems.hex_63.hex_0d.Thm_GlobalTheory_CompanionTheory_RedCov_First_form_eq_hE
import Theorems.hex_61.hex_5e.Thm_GlobalTheory_SiegelSet_gram_apply
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal NumberField.AdeleRing
open GroundTheory.Automorphic GroundTheory.Automorphic.Anisotropic
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.First
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
omit [NumberField F] [NumberField E]
namespace GlobalTheory.CompanionTheory.RedCov.First
theorem _root_.solution {r : ℕ} {X Y : Matrix (Fin n) (Fin (r + 1)) E} (hW : IsWittFrame σ J X Y) :
    hE σ J (Xᵀ 0) (Xᵀ 0) = 0 := by
  have h1 := gram_apply (σ := σ) (J := J) X X 0 0
  rw [hW.xx, form_eq_hE] at h1
  exact h1.symm
end GlobalTheory.CompanionTheory.RedCov.First
