-- Prove2me | Definitions.hex_42.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateSymbolMatrixIsUnitDet
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateSymbolMatrixIsUnitDet
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:16:37.965926+00:00
-- url     : https://prove2.me/theorems/42f18f5b-6600-5f5a-9afa-72b241db2974
-- title:
--   Hodge Tate Symbol Matrix Is Unit Det
-- statement:
--   Definitions and structural lemmas for Hodge Tate Symbol Matrix Is Unit Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HodgeTateSymbolMatrixIsUnitDet.lean

import Mathlib
import Definitions.hex_b9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordFMemFil
import Definitions.hex_6d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSymbolBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.HTBasis
noncomputable section
namespace GlobalTheory.HTBasis
open GlobalTheory.DeRhamSymbol Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
end GlobalTheory.HTBasis


