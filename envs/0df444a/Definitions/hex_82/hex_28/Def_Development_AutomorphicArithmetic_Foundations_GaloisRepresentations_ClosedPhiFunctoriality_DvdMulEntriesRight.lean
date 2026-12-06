-- Prove2me | Definitions.hex_82.hex_28.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ClosedPhiFunctoriality_DvdMulEntriesRight
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ClosedPhiFunctoriality_DvdMulEntriesRight
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T19:44:41.391439+00:00
-- url     : https://prove2.me/theorems/8228ccd6-0a2f-5fb7-a0ec-0c80c167fd10
-- title:
--   Dvd Mul Entries Right
-- statement:
--   Definitions and structural lemmas for Dvd Mul Entries Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ClosedPhiFunctoriality/DvdMulEntriesRight.lean

import Mathlib
import Definitions.hex_8b.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ClosedPhiFunctoriality_IntBasisAlt
import Definitions.hex_68.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisTorsionFreeCompleteFrobeniusPropertiesStatement
import Definitions.hex_65.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinDistinguishedPowerSeriesAdicComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong GlobalTheory.WeilDeligne Matrix
open scoped Formalism.Per NNReal
open UpperTheory.Gal.ClosedPhiFromClosedTrace


