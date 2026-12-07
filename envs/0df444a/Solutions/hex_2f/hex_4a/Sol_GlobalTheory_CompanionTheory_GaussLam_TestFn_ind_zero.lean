-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GaussLam.TestFn.ind_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:29:29.88011+00:00
-- url     : https://prove2.me/submissions/6600c04c-11be-4f77-b7af-589c36337c5a

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
import Definitions.hex_5e.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSchwartzZetaSeparatingCharacter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaussLam GlobalTheory.CompanionTheory.GaussLam.TestFn
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.GaussLam.TestFn
theorem _root_.solution (V : Set Fˣ) (a : Fˣ) : ind V a 0 = 0 := by
  refine Set.indicator_of_notMem ?_ _
  rintro ⟨u, -, hu⟩
  exact u.ne_zero hu
end GlobalTheory.CompanionTheory.GaussLam.TestFn
