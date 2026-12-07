-- Prove2me | Definitions.hex_95.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDeRhamPlusBasisTensorLatticeFree
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDeRhamPlusBasisTensorLatticeFree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T11:22:00.469597+00:00
-- url     : https://prove2.me/theorems/95e35da9-b3db-538e-a163-6615b8ece6f0
-- title:
--   Coeff De Rham Plus Basis Tensor Lattice Free
-- statement:
--   Definitions and structural lemmas for Coeff De Rham Plus Basis Tensor Lattice Free, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffDeRhamPlusBasisTensorLatticeFree.lean

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_f9.hex_61.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_LinearIndependentQlProductBasisOfZlLattice
import Definitions.hex_d5.hex_18.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_LatticeActionMemFilZeroDeRham
import Definitions.hex_c0.hex_fa.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsBdRPlusCoeffsOfMemFilZeroDeRham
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


