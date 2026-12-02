-- Prove2me | solution 1 for GroundTheory.ProfCoh.idelesCohomologyEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T17:29:31.326646+00:00
-- url     : https://prove2.me/submissions/83d63f7e-f0d8-499b-8333-fda8a675e283

import Mathlib
import Definitions.hex_3d.hex_96.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_SDecomposition
import Definitions.hex_f8.hex_59.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Decompose
import Definitions.hex_25.hex_8f.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Ramified
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_ad.hex_77.Def_GroundTheory_GlobalFields_KummerTheory_SplittingInfinite
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_3e.hex_91.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.IdeleGroup
  GroundTheory.Global.SemiLocal DirectSum
open scoped Pointwise
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [IsGalois K L]
namespace GroundTheory.ProfCoh
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n)
    (ξ : ⨁ v : Place K, cohomology (placeRep L v) n) :
    idelesCohomologyEquiv hn ξ = idelesCohomologySum L n ξ :=
  rfl
end GroundTheory.ProfCoh
