-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.detPow_eq_cpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:41:43.905937+00:00
-- url     : https://prove2.me/submissions/24001c23-f1a3-49c2-b281-71e5bdf8c19e

import Mathlib
import Definitions.hex_68.hex_1d.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedTensor
import Definitions.hex_49.hex_88.Def_GroundTheory_AutomorphicForms_InductionParabolicLocal
import Definitions.hex_26.hex_ec.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedParabolic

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
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
omit [MeasurableSpace F] [BorelSpace F]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (g : GL (Fin n) F) (s : ℂ) :
    detPow g s = ((LocalField.modulus ((g : Matrix (Fin n) (Fin n) F).det) : ℝ) : ℂ) ^ s := rfl
end GroundTheory.Automorphic.GodementJacquet
