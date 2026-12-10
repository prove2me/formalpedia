-- Prove2me | solution 1 for GlobalTheory.T.weyl_unipotent_iwasawa_height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T14:18:28.55537+00:00
-- url     : https://prove2.me/submissions/f098c2b4-66d9-4186-99dd-e748c3db8159

import Mathlib
import Definitions.hex_13.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylUnipotentIwasawaHeight
import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_54.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylUnipotentIwasawaHeightStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_74.hex_2c.Thm_GlobalTheory_CompanionTheory_HeightNu_lower_row
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.MM
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (n : ℕ) (H : G D n → ℝ≥0), IsHeight H → ∀ (nb : hermA D n → G D n), IsNMap nb → ∀ w : G D n, mat w = blk4 0 1 (-1) 0 → ∀ c : hermA D n, ∃ (d : GL (Fin n) (AE D)) (k : G D n) (k₁ k₂ k₃ k₄ : Mx D n n), k ∈ K D n ∧ mat k = blk4 k₁ k₂ k₃ k₄ ∧ d.1 * k₃ = -1 ∧ d.1 * k₄ = -c.1 ∧ (H (w * nb c))⁻¹ = absA D (Matrix.GeneralLinearGroup.det d) := by
  first | exact @GlobalTheory.CompanionTheory.HeightNu.lower_row | exact GlobalTheory.CompanionTheory.HeightNu.lower_row | (intros; apply GlobalTheory.CompanionTheory.HeightNu.lower_row <;> assumption)
end _root_.GlobalTheory.T
