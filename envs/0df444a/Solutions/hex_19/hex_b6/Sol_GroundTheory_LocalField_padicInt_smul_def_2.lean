-- Prove2me | solution 2 for GroundTheory.LocalField.padicInt_smul_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:54:02.34795+00:00
-- url     : https://prove2.me/submissions/97835c5c-87d4-4991-99ca-ae60f75a7dbe

import Mathlib
import Definitions.hex_0b.hex_99.Def_GroundTheory_LocalFields_PadicExp
import Definitions.hex_71.hex_39.Def_GroundTheory_LocalFields_PrincipalUnitsModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open ValuativeRel IsLocalRing Topology Filter
open scoped WithZero
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP 𝓀[K] p]
theorem solution (a : ℤ_[p]) (u : Additive (unitFiltrationUnits K 1)) :
    a • u = padicIntSMul p a u := by 
  rfl
