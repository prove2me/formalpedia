-- Prove2me | Definitions.hex_24.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleRestrictionScalarsRationalCoords
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleRestrictionScalarsRationalCoords
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:02:58.881717+00:00
-- url     : https://prove2.me/theorems/2475f86e-fde4-50da-8954-ae981dfb9f79
-- title:
--   Cocycle Restriction Scalars Rational Coords
-- statement:
--   Definitions and structural lemmas for Cocycle Restriction Scalars Rational Coords, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CocycleRestrictionScalarsRationalCoords.lean

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_05.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToMatrixRepOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per


