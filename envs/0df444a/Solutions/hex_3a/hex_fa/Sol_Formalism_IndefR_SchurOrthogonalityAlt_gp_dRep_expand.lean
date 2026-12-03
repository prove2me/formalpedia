-- Prove2me | solution 1 for Formalism.IndefR.SchurOrthogonalityAlt.gp_dRep_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:24:32.43823+00:00
-- url     : https://prove2.me/submissions/43b35ad4-ae4a-4c52-8dff-68d758e8b145

import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology Set Metric
open scoped ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar Matrix.normedAddCommGroup Matrix.normedSpace
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
namespace Formalism.IndefR.SchurOrthogonalityAlt
theorem _root_.solution {M : DSModel V S} {τ : D.what₂.Tau} {u : M.H τ}
    (hu : SmoothVec (lieAt V τ) (M.rep τ) u) {Y : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hY : Y ∈ lieAt V τ) :
    dRep (M.rep τ) Y u = ∑ j, (((Module.finBasis ℝ (gpTan V τ)).repr ⟨Y, hY⟩ j : ℝ) : ℂ) •
      dRep (M.rep τ) ((Module.finBasis ℝ (gpTan V τ)) j : Matrix (Fin V.rank) (Fin V.rank) ℂ) u := by
  have h1 : dRep (M.rep τ) Y u = gpA M τ u hu ⟨Y, hY⟩ := rfl
  rw [h1]
  conv_lhs => rw [← (Module.finBasis ℝ (gpTan V τ)).sum_repr ⟨Y, hY⟩]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Complex.coe_smul]
  all_goals rfl
end Formalism.IndefR.SchurOrthogonalityAlt
