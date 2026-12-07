-- Prove2me | Definitions.hex_08.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisQlEqGaloisKPrimeMulGaloisKinfty
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisQlEqGaloisKPrimeMulGaloisKinfty
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:26.360524+00:00
-- url     : https://prove2.me/theorems/085b1572-34bb-54be-a154-75fc11975839
-- title:
--   Galois Ql Eq Galois KPrime Mul Galois Kinfty
-- statement:
--   Definitions and structural lemmas for Galois Ql Eq Galois KPrime Mul Galois Kinfty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisQlEqGaloisKPrimeMulGaloisKinfty.lean

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_b3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowRamifiedUniformizerFieldZpowStatement
import Definitions.hex_f4.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormMinpolyCoeffZeroPowOfPowEqNegStatement
import Definitions.hex_b5.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LeAdjoinCompatibleRootsOfFiniteKummerTowerStatement
import Definitions.hex_2e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankMulMinpolyNatDegreeLeOfPowEqNegStatement
import Definitions.hex_94.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisDecompOfDisjointStatement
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
namespace GlobalTheory.NgalDecomp
end GlobalTheory.NgalDecomp


