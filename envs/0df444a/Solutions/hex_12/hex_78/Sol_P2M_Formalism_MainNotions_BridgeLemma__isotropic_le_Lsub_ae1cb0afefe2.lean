-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__isotropic_le_Lsub_ae1cb0afefe2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:17:29.245242+00:00
-- url     : https://prove2.me/submissions/087189e0-6298-465d-bf5d-4b118d44192f

import Definitions.hex_0d.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfIsoAutCountGenus
import Definitions.hex_8d.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LiftsConjugateUnderStabilizer
import Theorems.hex_26.hex_ab.Thm_P2M_Formalism_MainNotions_BridgeLemma__isotropic_le_orth_isotropic_e8e4afe82bde

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence.LatticeLiftIndependence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : LatV D) :
    toO (hS D) F0.X ≤ Lsub Λ (lf D F0) :=
  le_inf le_sup_right (fun _ hx => isotropic_le_orth_isotropic F0 hx)
end Formalism.MainNotions.BridgeLemma₂
