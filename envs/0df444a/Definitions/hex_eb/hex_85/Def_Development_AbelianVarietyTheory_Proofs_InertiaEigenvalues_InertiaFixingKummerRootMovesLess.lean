-- Prove2me | Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaFixingKummerRootMovesLess
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaFixingKummerRootMovesLess
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T11:15:25.125744+00:00
-- url     : https://prove2.me/theorems/eb859a58-d030-5cc0-b9fe-8e1389898bb2
-- title:
--   Inertia Fixing Kummer Root Moves Less
-- statement:
--   Definitions and structural lemmas for Inertia Fixing Kummer Root Moves Less, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertiaFixingKummerRootMovesLess.lean

import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_53.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCyclic
import Definitions.hex_85.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_ProdOneSubPrimitiveRoots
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
open GlobalTheory.TameInertiaCyclic GlobalTheory.MemLoc.FrobLaws
noncomputable section
namespace GlobalTheory.NearRoot
variable {l : ℕ} [hl : Fact l.Prime]
end GlobalTheory.NearRoot


