-- Prove2me | Definitions.hex_d4.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFixedVectorFiltrationJumpBreuilKisin
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFixedVectorFiltrationJumpBreuilKisin
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:18:17.593651+00:00
-- url     : https://prove2.me/theorems/d48d0695-abd6-56e1-b635-670fdfeac27a
-- title:
--   Exists Fixed Vector Filtration Jump Breuil Kisin
-- statement:
--   Definitions and structural lemmas for Exists Fixed Vector Filtration Jump Breuil Kisin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFixedVectorFiltrationJumpBreuilKisin.lean

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_c2.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBcrisTensorLatticeToDeRhamMapStatement
import Definitions.hex_8b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoeffDeRhamPlusActionOnVTensorBdRStatement
import Definitions.hex_62.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisTensorLatticeToDeRhamEquivariantStatement
import Definitions.hex_5d.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDeRhamPlusActionConstantsGaloisCommStatement
import Definitions.hex_03.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHorizontalVectorOfBreuilKisinJumpStatement
import Definitions.hex_80.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCompletionFiltrationIffDeRhamFiltrationStatement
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


