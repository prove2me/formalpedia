-- Prove2me | Definitions.hex_da.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MulMemCrystallinePrismDividedPowerFamilies
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MulMemCrystallinePrismDividedPowerFamilies
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T11:18:53.719393+00:00
-- url     : https://prove2.me/theorems/da465104-4606-5d4a-8439-b49eafc1c03b
-- title:
--   Mul Mem Crystalline Prism Divided Power Families
-- statement:
--   Definitions and structural lemmas for Mul Mem Crystalline Prism Divided Power Families, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MulMemCrystallinePrismDividedPowerFamilies.lean

import Mathlib
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
namespace GlobalTheory.CrysPrism
end GlobalTheory.CrysPrism


