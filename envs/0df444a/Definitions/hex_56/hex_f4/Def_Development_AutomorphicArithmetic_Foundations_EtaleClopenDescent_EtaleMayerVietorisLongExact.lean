-- Prove2me | Definitions.hex_56.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_EtaleMayerVietorisLongExact
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_EtaleMayerVietorisLongExact
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T22:36:20.941185+00:00
-- url     : https://prove2.me/theorems/56f41eb9-cdd3-5806-8e4e-afcc529d7c3b
-- title:
--   Etale Mayer Vietoris Long Exact
-- statement:
--   Definitions and structural lemmas for Etale Mayer Vietoris Long Exact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/EtaleMayerVietorisLongExact.lean

import Mathlib
import Definitions.hex_04.hex_1c.Def_Development_EtaleCohomology_EtaleSheaves_MayerVietorisSequence
import Definitions.hex_45.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyLongExactFirstOfInjectiveStatement
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_55.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackBiprodInlInrBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.BiprodCls
namespace UpperTheory.Cb.EtaleMayerVietoris
variable {R : Type} [CommRing R]
end UpperTheory.Cb.EtaleMayerVietoris


