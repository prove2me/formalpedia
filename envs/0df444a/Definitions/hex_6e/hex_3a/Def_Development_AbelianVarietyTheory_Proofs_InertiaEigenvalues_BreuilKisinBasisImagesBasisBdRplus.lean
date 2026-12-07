-- Prove2me | Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinBasisImagesBasisBdRplus
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinBasisImagesBasisBdRplus
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:58:00.588811+00:00
-- url     : https://prove2.me/theorems/6e3acdef-5afb-571b-aa55-8b2445fc26d5
-- title:
--   Breuil Kisin Basis Images Basis Bd Rplus
-- statement:
--   Definitions and structural lemmas for Breuil Kisin Basis Images Basis Bd Rplus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinBasisImagesBasisBdRplus.lean

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_5c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinMulBijectiveShiftsFiltrationVStatement
import Definitions.hex_ed.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDeRhamPlusActionMulOneStatement
import Definitions.hex_95.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDeRhamPlusBasisTensorLatticeFree
import Definitions.hex_44.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisLatticeBasisIndexedByBreuilKisinStatement
import Definitions.hex_ad.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordinatesEqOfEisensteinPowMulInverseMatrixStatement
import Definitions.hex_04.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentOfMutualSpanOfIndepStatement
import Definitions.hex_5d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinFiltrationSpanDeRhamLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
end


