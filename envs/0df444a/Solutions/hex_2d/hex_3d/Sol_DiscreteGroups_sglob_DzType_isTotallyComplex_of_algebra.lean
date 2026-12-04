-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.isTotallyComplex_of_algebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:23:24.651567+00:00
-- url     : https://prove2.me/submissions/473c9f71-8c9a-43ab-a00d-880bfc1a8a8c

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_cb.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockValAe
import Definitions.hex_28.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIneEq
import Definitions.hex_10.hex_75.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalUnr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open scoped Pointwise
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution {E L : Type} [Field E] [NumberField E] [IsTotallyComplex E] [Field L]
    [NumberField L] [Algebra E L] : IsTotallyComplex L :=
  NumberField.isTotallyComplex_of_algebra E L
end DiscreteGroups.sglob.DzType
