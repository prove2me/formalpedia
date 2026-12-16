-- Prove2me | Definitions.hex_42.hex_ff.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_FillOdd
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_FillOdd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:01:22.715908+00:00
-- url     : https://prove2.me/theorems/42ff4991-aafa-56a8-a1e5-c7974e300e65
-- title:
--   Fill Odd
-- statement:
--   Definitions and structural lemmas for Fill Odd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CuspidalSupport/FillOdd.lean

import Definitions.hex_30.hex_3d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_MemOfInduces
import Definitions.hex_18.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_SsMonoOdd
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.ContraPair
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.Lit.Car
end UpperTheory.Lit.Car
end


