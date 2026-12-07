-- Prove2me | Definitions.hex_30.hex_fa.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_CrysLatticeBdRPlusActionCompat
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_CrysLatticeBdRPlusActionCompat
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:14:00.945022+00:00
-- url     : https://prove2.me/theorems/30fad849-5c4f-5036-b253-fcf304d1aead
-- title:
--   Crys Lattice Bd RPlus Action Compat
-- statement:
--   Definitions and structural lemmas for Crys Lattice Bd RPlus Action Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/CrysLatticeBdRPlusActionCompat.lean

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_4a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfPowMul
import Definitions.hex_70.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BdRpToBdR
import Definitions.hex_5d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImageDeRhamEqEisensteinPowMulOfComponents
import Definitions.hex_15.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsCrisPOfIsCrisDR
import Definitions.hex_b8.hex_87.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsTensorBdRActionOnLatticeBdR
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


