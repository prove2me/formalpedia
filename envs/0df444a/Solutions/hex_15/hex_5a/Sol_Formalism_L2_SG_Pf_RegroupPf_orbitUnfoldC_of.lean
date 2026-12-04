-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RegroupPf.orbitUnfoldC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:23:43.501151+00:00
-- url     : https://prove2.me/submissions/c4b47cc1-3bef-48e8-90b3-2034fc3d785f

import Definitions.hex_f4.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DoubleCosetSingleUnfolding
import Definitions.hex_61.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfUnfold
import Definitions.hex_ba.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPf
import Theorems.hex_55.hex_33.Thm_Formalism_L2_SG_Pf_RegroupPf_orbitUnfold_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal NNReal
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RegroupPf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
namespace Formalism.L2.SG.Pf.RegroupPf
theorem _root_.solution (hW : PhWellDefC) (hO : OrbitAlgC) : OrbitUnfoldC := by
  unfold OrbitUnfoldC
  intro D X Y u u' hH
  have hH' := hH
  obtain ⟨hL, hF, hF', -, -, hFE, -, -, -, -⟩ := hH'
  obtain ⟨-, Ω₀, a, hc, -, hT⟩ := hF
  obtain ⟨-, Ω₀', a', hc', -, hT'⟩ := hF'
  exact orbitUnfold_of (Y.cs u) (Y.cs u') Y.hK (hW D X Y u hL) (hW D X Y u' hL) hFE
    (fun T => ((hT T).1 Ω₀ hc subset_rfl).2.1) (fun T' => ((hT' T').1 Ω₀' hc' subset_rfl).2.1)
    (fun T => ((hT T).1 Ω₀ hc subset_rfl).1) (fun T' => ((hT' T').1 Ω₀' hc' subset_rfl).1)
    (hO D X Y u u' hH)
end Formalism.L2.SG.Pf.RegroupPf
