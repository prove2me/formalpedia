-- Prove2me | Definitions.hex_04.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardH1LocalEulerFormula
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardH1LocalEulerFormula
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:17:18.959994+00:00
-- url     : https://prove2.me/theorems/0480e075-275c-4dfd-beff-74632fc3915e
-- title:
--   Card H1 Local Euler Formula
-- statement:
--   Definitions and structural lemmas for Card H1 Local Euler Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardH1LocalEulerFormula.lean

import Mathlib
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_41.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardCocyclesMulInvariantsDiscrete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AdmLoc Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Filter Topology
open scoped TensorProduct
namespace GlobalTheory.EulerFree
end GlobalTheory.EulerFree


