-- Prove2me | Definitions.hex_b4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisSubValueMemFilZeroOfMonodromyZero
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisSubValueMemFilZeroOfMonodromyZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:53:40.981483+00:00
-- url     : https://prove2.me/theorems/b4301cca-d1d5-5459-8a36-3699c0613492
-- title:
--   Galois Sub Value Mem Fil Zero Of Monodromy Zero
-- statement:
--   Definitions and structural lemmas for Galois Sub Value Mem Fil Zero Of Monodromy Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisSubValueMemFilZeroOfMonodromyZero.lean

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_22.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InclLSmulCoord
import Definitions.hex_a3.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HorizontalModBreuilKisinOfEulerNoPoleStatement
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSectionTrivialisesInvertPrimeTensorStatement
import Definitions.hex_04.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiValueGaloisSubMemFilZeroStatement
import Definitions.hex_26.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinHatValueMemFilZeroStatement
import Definitions.hex_b0.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisTensorLatticeFilZeroGaloisStableStatement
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
end


