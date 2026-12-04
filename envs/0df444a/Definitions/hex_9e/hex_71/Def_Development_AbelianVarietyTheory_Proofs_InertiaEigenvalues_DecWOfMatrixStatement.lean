-- Prove2me | Definitions.hex_9e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecWOfMatrixStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecWOfMatrixStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:23:57.638426+00:00
-- url     : https://prove2.me/theorems/9e71e9f6-d709-5090-9184-e388902f3981
-- title:
--   Dec WOf Matrix Statement
-- statement:
--   Definitions and structural lemmas for Dec WOf Matrix Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DecWOfMatrixStatement.lean

import Mathlib
import Definitions.hex_0a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecWOfMatrix
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Decompl
open scoped TensorProduct


