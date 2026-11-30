-- Prove2me | solution 1 for GlobalTheory.HubLoc.kw_le_Kur_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:14:40.69361+00:00
-- url     : https://prove2.me/submissions/2e21c1f5-a27e-4e0e-a030-4be3eac77f18

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_3f.hex_68.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_CycImage
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Theorems.hex_b2.hex_28.Thm_GlobalTheory_HubLoc_kw_le_Kur
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HubLoc
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions.Loc
variable {D : D7}
namespace GlobalTheory.HubLoc
theorem _root_.solution (i : D.nd.Loc) (hlN : ¬ D.nd.l i ∣ D.host.condN)
    (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)) :
    (D.nbr i w hw).Kw.1 ≤ Formalism.BasicNotions.Loc.MaximalUnramifiedExtension (D.nd.l i) :=
  kw_le_Kur D.host ((D.nbr i w hw).j.comp (algebraMap D.host.E D.nd.Om)) hlN
    (D.nbr i w hw).Kw (D.nbr i w hw).j_E (D.nbr i w hw).j_dense
end GlobalTheory.HubLoc
