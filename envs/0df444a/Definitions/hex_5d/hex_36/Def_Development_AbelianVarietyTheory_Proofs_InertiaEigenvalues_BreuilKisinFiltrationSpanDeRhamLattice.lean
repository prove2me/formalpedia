-- Prove2me | Definitions.hex_5d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinFiltrationSpanDeRhamLattice
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinFiltrationSpanDeRhamLattice
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:25:15.250981+00:00
-- url     : https://prove2.me/theorems/5d36fe8b-28e9-5764-b72a-406a003e1961
-- title:
--   Breuil Kisin Filtration Span De Rham Lattice
-- statement:
--   Definitions and structural lemmas for Breuil Kisin Filtration Span De Rham Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinFiltrationSpanDeRhamLattice.lean

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_5c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinMulBijectiveShiftsFiltrationVStatement
import Definitions.hex_ed.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDeRhamPlusActionMulOneStatement
import Definitions.hex_44.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisLatticeBasisIndexedByBreuilKisinStatement
import Definitions.hex_95.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDeRhamPlusBasisTensorLatticeFree
import Definitions.hex_a9.hex_26.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsUnitInvertibleMatrixIdentificationBasis
import Definitions.hex_8b.hex_e6.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_CrisComparisonImageEisensteinPowPhiInvColumns
import Definitions.hex_3e.hex_dc.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_FiltrationEqSpanOfEisensteinPowBasisChange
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


