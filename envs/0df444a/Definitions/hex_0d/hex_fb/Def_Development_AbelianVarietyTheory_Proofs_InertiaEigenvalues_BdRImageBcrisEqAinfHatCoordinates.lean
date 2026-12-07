-- Prove2me | Definitions.hex_0d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BdRImageBcrisEqAinfHatCoordinates
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BdRImageBcrisEqAinfHatCoordinates
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:23:33.226279+00:00
-- url     : https://prove2.me/theorems/0dfb0c04-339b-55f7-b674-e19846e91b17
-- title:
--   Bd RImage Bcris Eq Ainf Hat Coordinates
-- statement:
--   Definitions and structural lemmas for Bd RImage Bcris Eq Ainf Hat Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BdRImageBcrisEqAinfHatCoordinates.lean

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_ed.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDeRhamPlusActionMulOneStatement
import Definitions.hex_b7.hex_4e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_CrisInclIBEqDeRhamInclID
import Definitions.hex_30.hex_fa.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_CrysLatticeBdRPlusActionCompat
import Definitions.hex_b9.hex_17.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_PhiModCoefficientsEqSumOfInverseMatrix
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
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000


