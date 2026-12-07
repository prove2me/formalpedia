-- Prove2me | Definitions.hex_a7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KummerTowerGaloisPreservesBreuilKisinModule
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KummerTowerGaloisPreservesBreuilKisinModule
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T11:21:39.617488+00:00
-- url     : https://prove2.me/theorems/a7ebf58a-1b63-5721-a3aa-efaa8f676dc2
-- title:
--   Kummer Tower Galois Preserves Breuil Kisin Module
-- statement:
--   Definitions and structural lemmas for Kummer Tower Galois Preserves Breuil Kisin Module, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/KummerTowerGaloisPreservesBreuilKisinModule.lean

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_3d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealisesEtaleFCrystalPullbackGaloisStatement
import Definitions.hex_bb.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPrismGaloisLiftIsPrismHomStatement
import Definitions.hex_77.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoversTameActsRingEndoWittPowerSeriesStatement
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
noncomputable section
namespace GlobalTheory.GKinfStable
variable {l : ℕ} [hl : Fact l.Prime]
end GlobalTheory.GKinfStable


