-- Prove2me | Definitions.hex_62.hex_6f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_PhiModCrystallineComparisonOfIsCrisCmp
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_PhiModCrystallineComparisonOfIsCrisCmp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:06:48.332349+00:00
-- url     : https://prove2.me/theorems/626f14cc-7f8d-5516-a516-6695ef68ef81
-- title:
--   Phi Mod Crystalline Comparison Of Is Cris Cmp
-- statement:
--   Definitions and structural lemmas for Phi Mod Crystalline Comparison Of Is Cris Cmp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/PhiModCrystallineComparisonOfIsCrisCmp.lean

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_4a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfPowMul
import Definitions.hex_70.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BdRpToBdR
import Definitions.hex_5d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImageDeRhamEqEisensteinPowMulOfComponents
import Definitions.hex_b7.hex_4e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_CrisInclIBEqDeRhamInclID
import Definitions.hex_1f.hex_6c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_TamePhiModuleCrystallineBasisCompat
import Definitions.hex_0a.hex_58.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_PhiModDeRhamImageCoordExpansion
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


