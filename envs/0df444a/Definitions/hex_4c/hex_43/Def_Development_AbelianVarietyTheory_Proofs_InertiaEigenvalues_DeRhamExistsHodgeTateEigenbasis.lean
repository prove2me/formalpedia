-- Prove2me | Definitions.hex_4c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamExistsHodgeTateEigenbasis
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamExistsHodgeTateEigenbasis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:38:26.765494+00:00
-- url     : https://prove2.me/theorems/4c4343b0-3c8b-5e19-b148-d76340583e41
-- title:
--   De Rham Exists Hodge Tate Eigenbasis
-- statement:
--   Definitions and structural lemmas for De Rham Exists Hodge Tate Eigenbasis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamExistsHodgeTateEigenbasis.lean

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_26.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdaptedOfSurjective
import Definitions.hex_d6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdemNotMemFilVOne
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentsCrystallineLettersFinrank
import Definitions.hex_b9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordFMemFil
import Definitions.hex_52.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateSymbolMatrixEquivariantStatement
import Definitions.hex_f6.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateSymbolMatrixIsUnitDetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HTBasis
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
end GlobalTheory.HTBasis
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N


