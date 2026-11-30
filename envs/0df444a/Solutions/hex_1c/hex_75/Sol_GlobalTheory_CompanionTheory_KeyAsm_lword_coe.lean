-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KeyAsm.lword_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:04:21.090428+00:00
-- url     : https://prove2.me/submissions/9e4a7687-5a75-49c4-896e-dfca9f4179ca

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_06.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KeyPropositionOfComponents

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KeyAsm
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgDs PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.KeyAsm
theorem _root_.solution (h1 : ∀ (Y : Matrix (Fin n) (Fin n) ℂ) (F : Matrix (Fin n) (Fin n) ℂ → ℂ), F ∈ OmF n → lop Y F ∈ OmF n)
    (Φ : OmF n) : ∀ w : List (Fin n × Fin n),
      ((lword (fun a b => lopL h1 (Matrix.single a b 1)) w Φ : OmF n) : Matrix (Fin n) (Fin n) ℂ → ℂ) =
        lw w (Φ : Matrix (Fin n) (Fin n) ℂ → ℂ)
  | [] => rfl
  | p :: w => by
      show lop (Matrix.single p.1 p.2 1) _ = lop (Matrix.single p.1 p.2 1) _
      rw [solution h1 Φ w]
end GlobalTheory.CompanionTheory.KeyAsm
