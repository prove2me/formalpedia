-- Prove2me | Definitions.hex_33.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameRepConjugateInertia
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameRepConjugateInertia
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T19:22:42.052006+00:00
-- url     : https://prove2.me/theorems/33985aca-a928-5f9c-9eb7-dc1b9ffd7267
-- title:
--   Tame Rep Conjugate Inertia
-- statement:
--   Definitions and structural lemmas for Tame Rep Conjugate Inertia, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TameRepConjugateInertia.lean

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_80.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootEqOfClose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2
open scoped Pointwise
namespace GlobalTheory.TameTauConj
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
end GlobalTheory.TameTauConj


