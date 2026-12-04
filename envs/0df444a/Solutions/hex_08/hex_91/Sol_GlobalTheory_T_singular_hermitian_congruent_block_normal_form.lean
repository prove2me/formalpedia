-- Prove2me | solution 1 for GlobalTheory.T.singular_hermitian_congruent_block_normal_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:20:30.876487+00:00
-- url     : https://prove2.me/submissions/38514c6f-9741-44a4-879c-7cfee3f0ea24

import Mathlib
import Definitions.hex_d3.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingularHermitianCongruentBlockNormalForm
import Definitions.hex_72.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBlockNFZeroOne
import Definitions.hex_13.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingularHermitianCongruentBlockNormalFormStatement
import Theorems.hex_07.hex_4c.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Deg_exists_congrH_isBlockNF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (r : ℕ) (β : HermE D r), β.1.det = 0 → ∃ (a : Matrix (Fin r) (Fin r) D.host.E) (t : ℕ) (γ : HermE D r), a.det ≠ 0 ∧ GlobalTheory.CompanionTheory.WeilSiegel.Deg.IsBlockNF t γ ∧ β = GlobalTheory.CompanionTheory.WeilSiegel.Deg.congrH a γ := by
  first | exact @GlobalTheory.CompanionTheory.WeilSiegel.Deg.exists_congrH_isBlockNF | exact GlobalTheory.CompanionTheory.WeilSiegel.Deg.exists_congrH_isBlockNF | (intros; apply GlobalTheory.CompanionTheory.WeilSiegel.Deg.exists_congrH_isBlockNF <;> assumption)
end _root_.GlobalTheory.T
