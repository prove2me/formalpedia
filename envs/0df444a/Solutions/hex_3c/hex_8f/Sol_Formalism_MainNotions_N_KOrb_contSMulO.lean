-- Prove2me | solution 1 for Formalism.MainNotions.N.KOrb.contSMulO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:45:17.134317+00:00
-- url     : https://prove2.me/submissions/08822720-2613-4ca8-b951-1d3c725aa5c9

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_e7.hex_33.Def_Formalism_AdmissibleDesigns_ExistsWildInertiaCyclotomicGenerator
import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
import Definitions.hex_91.hex_5c.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_GlobAlgGoodO
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable {O : Type} [CommRing O] [IsDomain O] [TopologicalSpace O]
  {LL : Type} [Field LL] [TopologicalSpace LL] (e : FractionRing O ≃+* LL)
namespace Formalism.MainNotions.N.KOrb
theorem _root_.solution (hO : Continuous fun c : O => e (algebraMap O (FractionRing O) c)) (V : Type)
    [AddCommGroup V] [Module (FractionRing O) V] :
    letI := modO e V
    ContinuousSMul O (TrV e V) := by
  letI := modO e V
  exact ⟨(ModuleTopology.continuousSMul LL (TrV e V)).continuous_smul.comp
    ((hO.comp continuous_fst).prodMk continuous_snd)⟩
end Formalism.MainNotions.N.KOrb
