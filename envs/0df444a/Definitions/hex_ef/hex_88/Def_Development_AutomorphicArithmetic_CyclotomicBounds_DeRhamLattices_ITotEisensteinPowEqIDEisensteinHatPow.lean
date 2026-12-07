-- Prove2me | Definitions.hex_ef.hex_88.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ITotEisensteinPowEqIDEisensteinHatPow
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ITotEisensteinPowEqIDEisensteinHatPow
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T11:18:06.37878+00:00
-- url     : https://prove2.me/theorems/ef88d486-7cbd-5c9a-9a4e-d61919d9841e
-- title:
--   ITot Eisenstein Pow Eq IDEisenstein Hat Pow
-- statement:
--   Definitions and structural lemmas for ITot Eisenstein Pow Eq IDEisenstein Hat Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/ITotEisensteinPowEqIDEisensteinHatPow.lean

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000


