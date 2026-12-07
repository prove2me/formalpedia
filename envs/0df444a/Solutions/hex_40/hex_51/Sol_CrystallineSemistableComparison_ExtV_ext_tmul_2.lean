-- Prove2me | solution 2 for CrystallineSemistableComparison.ExtV.ext_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:41:12.41754+00:00
-- url     : https://prove2.me/submissions/77cc1ce6-0a54-4b65-b30c-22ce3184465d

import Mathlib
import Definitions.hex_1e.hex_c9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PhiAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.ExtV
variable {p : ℕ} [Fact p.Prime] {T Q C : Type*} [AddCommGroup T] [Module ℤ_[p] T] [AddCommGroup Q] [CommRing C]
  (ρ : ℚ_[p] →+* C) (g : T →+ (Q →+ C))
variable {ρ g}
theorem solution (hg : ∀ (r : ℤ_[p]) (v : T) (f : Q), g (r • v) f = ρ (algebraMap ℤ_[p] ℚ_[p] r) * g v f)
    (z : ℚ_[p]) (v : T) (f : Q) : ext ρ g hg (z ⊗ₜ v) f = ρ z * g v f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
