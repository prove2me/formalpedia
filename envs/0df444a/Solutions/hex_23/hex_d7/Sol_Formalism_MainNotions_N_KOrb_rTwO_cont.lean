-- Prove2me | solution 1 for Formalism.MainNotions.N.KOrb.rTwO_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:44:54.698198+00:00
-- url     : https://prove2.me/submissions/9ec1d28d-3449-46b8-8090-8859460bcbb0

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_e7.hex_33.Def_Formalism_AdmissibleDesigns_ExistsWildInertiaCyclotomicGenerator
import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
import Definitions.hex_91.hex_5c.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_GlobAlgGoodO
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option linter.style.haveILetI false
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KOrb
open Module Formalism.MainNotions.N.KHf Formalism.NG
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
namespace Formalism.MainNotions.N.KOrb
theorem _root_.solution (hc : TruncatedSeriesCountingIdentities.FamilyContinuous i r) (x : D.nd.X i) : Continuous (rTwO D.nd i r x) := by
  have hχ : Continuous fun g : GE D.nd => ((((chiU D.nd i 1)⁻¹ g : (D.nd.O i)ˣ)) : D.nd.O i) := by
    have e : (fun g : GE D.nd => ((((chiU D.nd i 1)⁻¹ g : (D.nd.O i)ˣ)) : D.nd.O i)) =
        fun g => ((chiU D.nd i 1 g⁻¹ : (D.nd.O i)ˣ) : D.nd.O i) := by
      funext g
      rw [MonoidHom.inv_apply, map_inv]
    rw [e]
    exact (D.nd.chi_cont i 1).comp continuous_inv
  exact hχ.smul (hc x)
end Formalism.MainNotions.N.KOrb
