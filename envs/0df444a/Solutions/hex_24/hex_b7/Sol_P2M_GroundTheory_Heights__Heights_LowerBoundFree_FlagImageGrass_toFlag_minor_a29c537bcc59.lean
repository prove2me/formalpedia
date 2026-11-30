-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_toFlag_minor_a29c537bcc59
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:14:46.476348+00:00
-- url     : https://prove2.me/submissions/ed74c929-3382-4596-93f1-747c4e6c59ea

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Definitions.hex_97.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagImageGrass
import Theorems.hex_08.hex_38.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_yFl_grFlV_fa3cc7d2daa2
import Theorems.hex_59.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_toFlag_onePipe_7885b6df6b37

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 Matrix
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagImageGrass
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (hN : j + (N - j) = N)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagImageGrass
theorem _root_.solution (hj : 1 ≤ j) (hjN : j ≤ N - 1) (p : Σ _ : Fin (Fintype.card Ψ), PlIdx j (N - j)) :
    toFlag Ψ N j hN (GroundTheory.Heights₂.Heights.grassPolyCoord (Fintype.card Ψ) j (N - j) p) =
      (genLead Ψ N j hN ((Fintype.equivFin Ψ).symm p.1)).det⁻¹ * yFl Ψ N (grFlV Ψ N j hj hjN p) := by
  rw [yFl_grFlV Ψ N j hN hj hjN p]
  have e1 : GroundTheory.Heights₂.Heights.grassPolyCoord (Fintype.card Ψ) j (N - j) p =
      (colsOf (onePipe (genZ Ψ N j p.1)) p.2).det := rfl
  rw [e1, AlgHom.map_det, AlgHom.mapMatrix_apply]
  have e2 : (colsOf (onePipe (genZ Ψ N j p.1)) p.2).map (toFlag Ψ N j hN) =
      colsOf ((onePipe (genZ Ψ N j p.1)).map (toFlag Ψ N j hN)) p.2 := rfl
  rw [e2, toFlag_onePipe]
  have e3 : colsOf ((genLead Ψ N j hN ((Fintype.equivFin Ψ).symm p.1))⁻¹ *
      genTopF Ψ N j hN ((Fintype.equivFin Ψ).symm p.1)) p.2 =
      (genLead Ψ N j hN ((Fintype.equivFin Ψ).symm p.1))⁻¹ *
        colsOf (genTopF Ψ N j hN ((Fintype.equivFin Ψ).symm p.1)) p.2 := rfl
  rw [e3, det_mul, det_nonsing_inv, Ring.inverse_eq_inv', RingHom.map_det, RingHom.mapMatrix_apply]
  rfl
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagImageGrass
