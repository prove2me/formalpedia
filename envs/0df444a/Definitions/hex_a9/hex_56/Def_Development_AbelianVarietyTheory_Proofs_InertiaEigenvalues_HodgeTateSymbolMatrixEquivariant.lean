-- Prove2me | Definitions.hex_a9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateSymbolMatrixEquivariant
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateSymbolMatrixEquivariant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:54:58.232973+00:00
-- url     : https://prove2.me/theorems/a9564345-607d-512d-9102-66f77295ba00
-- title:
--   Hodge Tate Symbol Matrix Equivariant
-- statement:
--   Definitions and structural lemmas for Hodge Tate Symbol Matrix Equivariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HodgeTateSymbolMatrixEquivariant.lean

import Mathlib
import Definitions.hex_b9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordFMemFil
import Definitions.hex_6d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSymbolBasis
import Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyThetaDeRhamFilZeroConcretePeriod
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
open GlobalTheory.DeRhamSymbol GlobalTheory.DeRhamSymbolBasis
end GlobalTheory.HTBasis


