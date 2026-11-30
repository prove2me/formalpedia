-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgKeyTransfer.lWord_neg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:01:45.068822+00:00
-- url     : https://prove2.me/submissions/3892816a-6af6-487e-9433-1d06bca8f6bd

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_b5.hex_6d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_Transfer
import Definitions.hex_a1.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransferStatement
import Theorems.hex_d6.hex_24.Thm_GlobalTheory_CompanionTheory_RgKeyTransfer_isOpen_omegaSet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix Topology
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgKeyTransfer
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.Lap.LemK PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgKeyTransfer
theorem _root_.solution {F F' : Matrix (Fin n) (Fin n) ℂ → ℂ} (hFF : Set.EqOn F F' (OmegaSet n))
    (D : List (Matrix (Fin n) (Fin n) ℂ)) :
    Set.EqOn (lWord (D.map Neg.neg) F) (lwM D F') (OmegaSet n) := by
  induction D with
  | nil => exact hFF
  | cons Z D ih =>
    intro z hz
    have hev : lWord (D.map Neg.neg) F =ᶠ[𝓝 z] lwM D F' :=
      Filter.eventually_of_mem (isOpen_omegaSet.mem_nhds hz) fun y hy => ih hy
    show fderiv ℂ (lWord (D.map Neg.neg) F) z (-Z * z) = lop Z (lwM D F') z
    rw [hev.fderiv_eq, lop, if_pos hz, Matrix.neg_mul, map_neg]
end GlobalTheory.CompanionTheory.RgKeyTransfer
