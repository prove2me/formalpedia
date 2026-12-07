-- Prove2me | Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisCoboundaryEventuallyMemPrimePowLattice
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisCoboundaryEventuallyMemPrimePowLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T11:21:19.050616+00:00
-- url     : https://prove2.me/theorems/77a74291-95aa-5e74-9074-e3f340fd7b35
-- title:
--   Bcris Coboundary Eventually Mem Prime Pow Lattice
-- statement:
--   Definitions and structural lemmas for Bcris Coboundary Eventually Mem Prime Pow Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BcrisCoboundaryEventuallyMemPrimePowLattice.lean

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_e0.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EventuallySubMemPow
import Definitions.hex_f6.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmulEqAcrisLatticeImageStatement
import Definitions.hex_17.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoordAcrisBcrisStatement
import Definitions.hex_00.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisLpowDvdBoundTeichmullerMonoidStatement
import Definitions.hex_fe.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedActionAcrisTensorSubEventuallyLpowStatement
import Definitions.hex_4b.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisLatticeSubMemPowSmulEventuallyStatement
import Definitions.hex_1e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPowSmulLatticeOfCoordDvdStatement
import Definitions.hex_c5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowSmulMemGaloisStableLatticeQlStatement
import Definitions.hex_9f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusPeriodRingInjective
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
namespace GlobalTheory.CocycleCont
variable {l : ℕ} [Fact l.Prime] {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Field K] [Algebra ℚ_[l] K] [Algebra O K] [TopologicalSpace K] {G : Type} [Group G] [TopologicalSpace G]
end GlobalTheory.CocycleCont


