-- Prove2me | solution 2 for GroundTheory.Automorphic.Adele2.continuous_infComp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:35:14.842875+00:00
-- url     : https://prove2.me/submissions/6270ee45-1e06-44de-8e76-bef2a3a87d50

import Mathlib
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
open NumberField IsDedekindDomain MeasureTheory Measure Matrix GroundTheory.Global
  GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing ENNReal
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}
theorem solution (w : InfinitePlace K) :
    Continuous fun x : Fin 2 → 𝔸[K] => infComp w x := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold infComp; first | fun_prop | continuity | measurability | simp_all | aesop)
