-- Prove2me | solution 2 for LateralTheory.EtaleTrace.LRingPf.pb_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:36:43.545553+00:00
-- url     : https://prove2.me/submissions/913b4faf-9b92-4c3a-b8e4-71e84e63eba6

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LRingPf
variable (l : ℕ) [Fact l.Prime]
theorem solution {Y X : Scheme.{0}} (f : Y ⟶ X) (n : ℤ) (x : Hl l (sch.obj X) n 0) :
    pb l f n ((1 : ℚ_[l]) ⊗ₜ x) = (1 : ℚ_[l]) ⊗ₜ pullHl l (sch.map f) n 0 x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
