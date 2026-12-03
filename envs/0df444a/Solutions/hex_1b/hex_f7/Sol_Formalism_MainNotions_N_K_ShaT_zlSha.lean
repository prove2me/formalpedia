-- Prove2me | solution 1 for Formalism.MainNotions.N.K.ShaT.zlSha
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:51:36.833269+00:00
-- url     : https://prove2.me/submissions/b261d87c-0b8c-4abc-b1da-77d5bb0ffc96

import Definitions.hex_d3.hex_3f.Def_Formalism_AdmissibleDesigns_BlockTwistedCyclotomic
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_81.hex_6e.Def_Formalism_AdmissibleDesigns_CocZeroOfUnr
import Theorems.hex_b7.hex_6d.Thm_Formalism_MainNotions_N_K_ShaT_selZ_le_map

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
open Finset Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.ShaT
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.MainNotions.N.K.QS Formalism.RepresentationBoundsCohomology.FIN Pointwise
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (e : ℕ)
namespace Formalism.MainNotions.N.K.ShaT
theorem _root_.solution : ZlSha i dc e := by
  unfold ZlSha Formalism.GaloisCohomology.shaLen
  calc Module.length ℤ_[D.nd.l i] ↥(selZ i dc e)
      ≤ Module.length ℤ_[D.nd.l i] ↥((Formalism.GaloisCohomology.Sha (D.nd.ldat (D.nd.l i)) (e : ℤ)).map (infl i e)) :=
        Module.length_le_of_injective (Submodule.inclusion (selZ_le_map i dc e))
          (Submodule.inclusion_injective _)
    _ ≤ Module.length ℤ_[D.nd.l i] ↥(Formalism.GaloisCohomology.Sha (D.nd.ldat (D.nd.l i)) (e : ℤ)) :=
        Module.length_le_of_surjective ((infl i e).submoduleMap _) (LinearMap.submoduleMap_surjective _ _)
end Formalism.MainNotions.N.K.ShaT
