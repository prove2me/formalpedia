-- Prove2me | solution 1 for CompanionTheory.WaveGrid.MomL.herm_wedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:54:12.246727+00:00
-- url     : https://prove2.me/submissions/d0139f4d-6f71-4b7b-a3dc-1b20824d2072

import Definitions.hex_29.hex_5a.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_BigCellDerivativeExpansionOfIsDSOfCoefOf
import Mathlib
import Definitions.hex_8a.hex_2c.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_ProductMoment
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_f0.hex_fc.Thm_GlobalTheory_TensLen_cmp_mulVec_wedge
import Theorems.hex_d8.hex_76.Thm_GlobalTheory_TopMinorWedge_cmp_mulVec_wedge
import Theorems.hex_e8.hex_79.Thm_GlobalTheory_TopMinorWedge_star_wedge_dot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset CompanionTheory.WaveGrid.Ball
open scoped InnerProductSpace ENNReal
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.MomL
variable {k r j : ℕ}
namespace CompanionTheory.WaveGrid.MomL
theorem _root_.solution (hj : j ≤ r) (z z' : Fin (2 * r + k + 1) → ℂ) (g : Mx k r) :
    Formalism.QuantumDeterminants.herm (cmp (j + 1) (Formalism.QuantumDeterminants.Hpk k r)) (cmp (j + 1) g *ᵥ wedge (fvL hj z')) (wedge (fvL hj z)) =
      ((Formalism.QuantumDeterminants.Zhat k r z z' g).submatrix (Fin.castLE (by omega : j + 1 ≤ r + 1))
        (Fin.castLE (by omega : j + 1 ≤ r + 1))).det := by
  rw [Formalism.QuantumDeterminants.herm, GlobalTheory.TopMinorWedge.cmp_mulVec_wedge, GlobalTheory.TopMinorWedge.cmp_mulVec_wedge,
    GlobalTheory.TopMinorWedge.star_wedge_dot]
  rfl
end CompanionTheory.WaveGrid.MomL
