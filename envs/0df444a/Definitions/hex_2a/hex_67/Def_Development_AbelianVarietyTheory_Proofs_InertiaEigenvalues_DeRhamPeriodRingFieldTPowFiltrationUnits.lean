-- Prove2me | Definitions.hex_2a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPeriodRingFieldTPowFiltrationUnits
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPeriodRingFieldTPowFiltrationUnits
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:13:26.086468+00:00
-- url     : https://prove2.me/theorems/2a679126-7690-548e-b82d-d4761dc2e71e
-- title:
--   De Rham Period Ring Field TPow Filtration Units
-- statement:
--   Definitions and structural lemmas for De Rham Period Ring Field TPow Filtration Units, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamPeriodRingFieldTPowFiltrationUnits.lean

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Theorems.hex_21.hex_be.Thm_GlobalTheory_Pst_isUnit_tB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
namespace GlobalTheory.PMon.BdRTied
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
def tu : P.R.BdRˣ := Units.map (P.ιB : P.R.B →* P.R.BdR) (isUnit_tB P).unit
variable {AI : LocAinf l P}
end GlobalTheory.PMon.BdRTied
namespace GlobalTheory.PMon
end GlobalTheory.PMon


