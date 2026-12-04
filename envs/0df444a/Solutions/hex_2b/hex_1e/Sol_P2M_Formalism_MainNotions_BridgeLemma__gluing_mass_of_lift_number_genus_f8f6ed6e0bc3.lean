-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__gluing_mass_of_lift_number_genus_f8f6ed6e0bc3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:18:12.366981+00:00
-- url     : https://prove2.me/submissions/854dbb33-1e1c-4fab-9335-bea56df09635

import Definitions.hex_05.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_AutomorphismsOfLiftTransitivity
import Definitions.hex_ef.hex_02.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_MassLowerBoundOfMassFormula
import Definitions.hex_b9.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfLiftNumberGenus
import Theorems.hex_8b.hex_e3.Thm_P2M_Formalism_MainNotions_BridgeLemma__gluing_mass_of_lift_and_number_c7ce373a4c53
import Theorems.hex_80.hex_57.Thm_P2M_Formalism_MainNotions_BridgeLemma__orthLattice_structure_b5e4b1177c8c
import Theorems.hex_6f.hex_b5.Thm_P2M_Formalism_MainNotions_BridgeLemma__orth_space_posDef_9564f447eeff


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (D : D7) (u : D.what₂.Word) (hL : LiftsConjugateUnderStabilizer D u) (h4 : GluingNumber D u)
    (h5 : OrthLatticesOneGenus D u) : WordRowsGluing D u := by
  intro hT
  exact gluing_mass_of_lift_and_number D u (orth_space_posDef D u hT.pos)
    (fun hT h3 hsp F0 he hz Λ hΛ => (orthLattice_structure D u hT h3 hsp F0 he hz Λ hΛ).1) hL h4 h5 hT
end Formalism.MainNotions.BridgeLemma₂
