-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.separating_interval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:21:24.297661+00:00
-- url     : https://prove2.me/submissions/ba6d3704-363d-4256-b43e-178776e1ad23

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
import Definitions.hex_f9.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ShiftedParametersOfDifferingLetters
import Theorems.hex_ae.hex_81.Thm_Formalism_MainNotions_BridgeLemma_separating_interval_real
import Theorems.hex_95.hex_19.Thm_Formalism_MainNotions_BridgeLemma_shifted_parameters_of_differing_letters

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.UnitaryVolumeMass NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped nonZeroDivisors
variable (D : D7) (large₂ : SizeData₂ D)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (u u' : D.what₂.Word) (τ : D.what₂.Tau) (l : ℕ) (h : l < D.R.k - 2)
    (hne : D.s.letter u ⟨l, h⟩ ≠ D.s.letter u' ⟨l, h⟩) (hDel : 5 ≤ (D.s.Del : ℝ)) :
    IsCutS (uS D u τ) (uS D u' τ)
      (Set.Icc (5 / 2 - vOne D τ (l + 1)) ((D.s.Del : ℝ) / 2 - vOne D τ (l + 1))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    separating_interval_real (vOne D τ (l + 1)) (D.s.Del : ℝ) _ _ hDel (shifted_parameters_of_differing_letters D u u' τ l h hne)
  unfold IsCutS
  exact ⟨⟨l + 1, by omega⟩, _, _, h1, h2, rfl, h3, h4, h5⟩
end Formalism.MainNotions.BridgeLemma
