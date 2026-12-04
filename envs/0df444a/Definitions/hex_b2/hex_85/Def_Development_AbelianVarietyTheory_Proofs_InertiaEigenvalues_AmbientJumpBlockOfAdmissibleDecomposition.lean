-- Prove2me | Definitions.hex_b2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AmbientJumpBlockOfAdmissibleDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AmbientJumpBlockOfAdmissibleDecomposition
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:34:22.302111+00:00
-- url     : https://prove2.me/theorems/b285de66-590e-5a25-b954-237feb96e00c
-- title:
--   Ambient Jump Block Of Admissible Decomposition
-- statement:
--   Definitions and structural lemmas for Ambient Jump Block Of Admissible Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AmbientJumpBlockOfAdmissibleDecomposition.lean

import Mathlib
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_bf.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockEOfIsBlockSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.AmbBlockDecomp
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
end GlobalTheory.AmbBlockDecomp


