-- Prove2me | solution 4 for GroundTheory.LocalField.finiteExtensionStructure_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:55:06.885071+00:00
-- url     : https://prove2.me/submissions/c8d0fc3b-fbef-4abe-8ca7-27bef0fd8fe8

import Mathlib
import Definitions.hex_45.hex_db.Def_GroundTheory_LocalFields_Interface
import Definitions.hex_0c.hex_c8.Def_GroundTheory_LocalFields_FiniteExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]
theorem solution :
    (finiteExtensionStructure K L).top =
      (spectralNormedField K L).toUniformSpace.toTopologicalSpace := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold finiteExtensionStructure; try unfold top; try unfold spectralNormedField; first | rfl | simp_all | ring | omega | grind | aesop)
