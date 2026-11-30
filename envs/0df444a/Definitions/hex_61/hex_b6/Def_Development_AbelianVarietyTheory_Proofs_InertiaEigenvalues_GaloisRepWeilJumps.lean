-- Prove2me | Definitions.hex_61.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepWeilJumps
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepWeilJumps
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T04:29:07.363736+00:00
-- url     : https://prove2.me/theorems/61b6403a-d624-5c08-9b22-39d596622c2f
-- title:
--   Galois Rep Weil Jumps
-- statement:
--   Definitions and structural lemmas for Galois Rep Weil Jumps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisRepWeilJumps.lean

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
namespace GlobalTheory
open Formalism.MainNotions.SumRepresentations.At
section Tw
variable {Γ : Type} [Group Γ] {k : Type} [Field k] {a : ℕ}
end Tw
end GlobalTheory


