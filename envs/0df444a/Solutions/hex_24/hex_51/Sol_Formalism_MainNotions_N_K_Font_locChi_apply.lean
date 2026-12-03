-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Font.locChi_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:47:59.462869+00:00
-- url     : https://prove2.me/submissions/d94b7563-fb64-43c2-a988-64cc021a600a

import Definitions.hex_8d.hex_f1.Def_Formalism_AdmissibleDesigns_MultVZeroOfSubsingleton
import Definitions.hex_7c.hex_bc.Def_Formalism_AdmissibleDesigns_LocCont
import Definitions.hex_0b.hex_78.Def_Formalism_AdmissibleDesigns_MsContW
import Definitions.hex_16.hex_5b.Def_Formalism_AdmissibleDesigns_IsDROfWpIso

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
set_option synthInstance.maxHeartbeats 400000
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Font
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KHf Formalism.MainNotions.N.KDim NumberField IsDedekindDomain Formalism.NG Formalism.BasicNotions
variable {D : D7} (i : D.nd.Loc) {w : HeightOneSpectrum (𝓞 D.host.E)} (hw : w ∈ placesOver D.host.E (D.nd.l i))
namespace Formalism.MainNotions.N.K.Font
theorem _root_.solution (χ : GE D.nd →* (D.nd.O i)ˣ) (g : Br.G D.nbr i w hw) :
    ((Br.locChi D.nbr i w hw χ g : (Br.LL D.nbr i w hw)ˣ) : Br.LL D.nbr i w hw) =
      eK (D.nbr i w hw) (toK D.nd i ((χ ((Br.iota D.nbr i w hw g : _) : GE D.nd) : (D.nd.O i)ˣ) : D.nd.O i)) := by
  exact (IsFractionRing.lift_algebraMap (Br.toLL_inj (D.nbr i w hw))
    ((χ ((Br.iota D.nbr i w hw g : _) : GE D.nd) : (D.nd.O i)ˣ) : D.nd.O i)).symm
end Formalism.MainNotions.N.K.Font
