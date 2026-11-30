-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.centralUnif_zpow_mul_mem_centralSat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:22:11.819274+00:00
-- url     : https://prove2.me/submissions/969a86db-9997-4001-99f1-af57c5a9097c

import Mathlib
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Definitions.hex_27.hex_04.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviConv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal MeasureTheory Measure
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {m : ℕ}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {C : Set (GL (Fin m) F)} (j : ℤ) (g : GL (Fin m) F) :
    centralUnif F m ^ j * g ∈ centralSat m C ↔ g ∈ centralSat m C := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + j, by rwa [_root_.zpow_add, mul_assoc]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k - j, by rwa [← mul_assoc, ← _root_.zpow_add, sub_add_cancel]⟩
end GroundTheory.Automorphic.GodementJacquet
