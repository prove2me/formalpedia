-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RegroupPf.stabNC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:20:36.462399+00:00
-- url     : https://prove2.me/submissions/2ddf5bb2-7d51-431d-b5ad-085e4311e2fb

import Definitions.hex_42.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfOrbitAlg
import Definitions.hex_4b.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfStabN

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
open Matrix
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.RegroupPf
theorem _root_.solution (hL : StabLatC) (hF : StabFlagC) (hO : StabOrthC) : StabNC := by
  intro D X Y u u' hH ρ' s σ hs hσ hS hk
  exact ⟨⟨hσ, hL D X Y u u' hH ρ' s σ hs hσ hS hk⟩, hF D X Y u u' hH s σ hs hσ hS,
    hO D X Y u u' hH ρ' s σ hs hσ hS hk⟩
end Formalism.L2.SG.Pf.RegroupPf
