-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.ProductExactness.wtLoc_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T12:55:50.069562+00:00
-- url     : https://prove2.me/submissions/fba3f1f0-8046-4f77-bb45-fecb0ee2101b

import Mathlib
import Definitions.hex_ff.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PiMapMulRight
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_68.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MeasurePreservingPiProd
import Theorems.hex_af.hex_4d.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_gv_cont
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open MeasureTheory Topology
open scoped ENNReal
namespace Formalism.L2.SG.RealObj.InfCut.ProductExactness
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
section PiProd
variable {ι : Type} [Fintype ι] {α β : ι → Type} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
end PiProd
section Loc
variable {n r : ℕ}
private theorem continuous_Dl_diagonal (l : ℕ) :
    Continuous (fun c : Fin (r + 1) → ℂ => Formalism.L2.SG.RealObj.Dl (Matrix.diagonal c) l) := by
  unfold Formalism.L2.SG.RealObj.Dl
  split_ifs with hl
  · exact (Continuous.matrix_diagonal continuous_id).matrix_submatrix _ _ |>.matrix_det
  · exact continuous_const
variable (ε : Fin n → Bool)
end Loc
end Formalism.L2.SG.RealObj.InfCut.ProductExactness
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.ProductExactness
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
variable {n r : ℕ}
namespace Formalism.L2.SG.RealObj.InfCut.ProductExactness
theorem _root_.solution (k : ℕ) (T T' : ℝ) : Continuous (fun c : Fin (r + 1) → ℂ => wtLoc k T T' c) := by
  unfold wtLoc Formalism.L2.SG.RealObj.JacV
  refine ((gv_cont T T').pow _).mul (continuous_finset_prod _ fun l _ => ?_)
  unfold Formalism.L2.SG.RealObj.modC
  exact (((continuous_Dl_diagonal l).norm).pow 2).pow 2
end Formalism.L2.SG.RealObj.InfCut.ProductExactness
