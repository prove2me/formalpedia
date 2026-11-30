-- Prove2me | Definitions.hex_68.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmDecompIffDecompStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmDecompIffDecompStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:59:09.363697+00:00
-- url     : https://prove2.me/theorems/6826cbb6-a15c-53ae-8fd8-ae82638c7556
-- title:
--   Adm Decomp Iff Decomp Statement
-- statement:
--   Definitions and structural lemmas for Adm Decomp Iff Decomp Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmDecompIffDecompStatement.lean

import Mathlib
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmDecompIffDecomp
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal


