-- Prove2me | Definitions.hex_14.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EquivariantPhiModuleMatrixMemOE
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EquivariantPhiModuleMatrixMemOE
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:17:45.635953+00:00
-- url     : https://prove2.me/theorems/1431cdb7-5349-5969-8cc5-0508fa768d52
-- title:
--   Equivariant Phi Module Matrix Mem OE
-- statement:
--   Definitions and structural lemmas for Equivariant Phi Module Matrix Mem OE, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EquivariantPhiModuleMatrixMemOE.lean

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_89.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantPhiSolutionMemOEStatement
import Definitions.hex_c0.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralElementsUnitFactorizationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
namespace GlobalTheory.BSP.EquivOE
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l} (bk : BK K)
end GlobalTheory.BSP.EquivOE


