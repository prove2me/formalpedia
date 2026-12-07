-- Prove2me | solution 1 for GlobalTheory.T.row_reps_distinct_cosets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:18:59.669996+00:00
-- url     : https://prove2.me/submissions/5308b251-f2e2-45e3-8133-a5898c696911

import Mathlib
import Definitions.hex_58.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowRepsDistinctCosets
import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_67.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowRepsDistinctCosetsStatement
import Theorems.hex_4b.hex_41.Thm_GlobalTheory_CompanionTheory_LFUDom_rowRep_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.LFUDom
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (a b : Σ _ : ℕ, Σ j : ℕ, (Fin j → 𝓀[F])),
  rowRep a.1 a.2.1 a.2.2 * (rowRep b.1 b.2.1 b.2.2)⁻¹ ∈ integralGL F 2 → a = b := by
  first | exact @GlobalTheory.CompanionTheory.LFUDom.rowRep_unique | exact GlobalTheory.CompanionTheory.LFUDom.rowRep_unique | (intros; apply GlobalTheory.CompanionTheory.LFUDom.rowRep_unique <;> assumption)
end _root_.GlobalTheory.T
