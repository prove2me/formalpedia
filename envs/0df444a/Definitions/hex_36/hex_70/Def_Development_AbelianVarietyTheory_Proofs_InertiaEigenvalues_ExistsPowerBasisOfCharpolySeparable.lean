-- Prove2me | Definitions.hex_36.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerBasisOfCharpolySeparable
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerBasisOfCharpolySeparable
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T20:50:42.393066+00:00
-- url     : https://prove2.me/theorems/3670e101-e3d6-46e5-913e-e2d04175b005
-- title:
--   Exists Power Basis Of Charpoly Separable
-- statement:
--   Definitions and structural lemmas for Exists Power Basis Of Charpoly Separable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowerBasisOfCharpolySeparable.lean

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Matrix MeasureTheory
namespace GlobalTheory.UnitLemma
open Polynomial
end GlobalTheory.UnitLemma


