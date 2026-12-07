-- Prove2me | Definitions.hex_0a.hex_58.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_PhiModDeRhamImageCoordExpansion
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_PhiModDeRhamImageCoordExpansion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T11:29:43.578706+00:00
-- url     : https://prove2.me/theorems/0a58010e-fff3-54cd-a739-8ffab88f2f9c
-- title:
--   Phi Mod De Rham Image Coord Expansion
-- statement:
--   Definitions and structural lemmas for Phi Mod De Rham Image Coord Expansion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/PhiModDeRhamImageCoordExpansion.lean

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_4a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfPowMul
import Definitions.hex_70.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BdRpToBdR
import Definitions.hex_5d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImageDeRhamEqEisensteinPowMulOfComponents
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
open GlobalTheory.BKGal.HatVal
open scoped GlobalTheory.BKGal.HatVal
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000


