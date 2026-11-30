-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.JMeas_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:36:16.417119+00:00
-- url     : https://prove2.me/submissions/53eee120-235f-4902-bbb4-6b1652b15b5e

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Theorems.hex_b1.hex_dd.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_urep_of_DS
import Theorems.hex_5c.hex_da.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_dens_meas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions
variable {k r : ℕ}
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution (D : D7) : Formalism.MainNotions.BesselShellMomentBounds.JMeas D := by
  intro L μsec H _ _ _ σ lam' f hsec hσ hf
  obtain ⟨P, Q, _, _, hPQ⟩ := hf
  have hrep := urep_of_DS hσ
  have hk : 2 ≤ D.R.k := by
    have h1 := D.R.m_add_three_le_k
    omega
  refine dens_meas L hk μsec hsec f ?_
  rw [continuousOn_clm_apply]
  intro y
  have : (fun x => f x y) = fun x => P (σ x (Q y)) := by
    funext x; rw [hPQ x]; rfl
  rw [this]
  exact P.continuous.comp_continuousOn (hrep.2.2 (Q y))
end Formalism.MainNotions.LowestKTypeMultiplicity
