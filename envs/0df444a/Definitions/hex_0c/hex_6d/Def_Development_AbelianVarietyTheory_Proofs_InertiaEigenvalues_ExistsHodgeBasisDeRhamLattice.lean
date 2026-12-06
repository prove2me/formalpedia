-- Prove2me | Definitions.hex_0c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHodgeBasisDeRhamLattice
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHodgeBasisDeRhamLattice
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T19:05:04.726614+00:00
-- url     : https://prove2.me/theorems/0c6dea7b-f5bb-5bdd-9216-37199681ad82
-- title:
--   Exists Hodge Basis De Rham Lattice
-- statement:
--   Definitions and structural lemmas for Exists Hodge Basis De Rham Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsHodgeBasisDeRhamLattice.lean

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_bc.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiltrationAdaptedBasisOfSubspaceStatement
import Definitions.hex_1b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasisOfIsDeRhamLatticeStatement
import Definitions.hex_87.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilteredComparisonCoordinatesStatement
import Definitions.hex_b7.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFiltrationBoundsInvariantCoordinatesStatement
import Definitions.hex_37.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeStructureOfAdaptedInvariantFamilyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
namespace GlobalTheory.HodgeEx
end GlobalTheory.HodgeEx


