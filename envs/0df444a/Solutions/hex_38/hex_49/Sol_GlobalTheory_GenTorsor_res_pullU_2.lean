-- Prove2me | solution 2 for GlobalTheory.GenTorsor.res_pullU
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:07:36.9055+00:00
-- url     : https://prove2.me/submissions/d7d179e0-707c-4fdf-895c-c5a2edb20037

import Mathlib
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_18.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsRepresentableOfCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenTorsor
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi
variable {X Y Z : Scheme.{0}}
theorem solution (a : Y ⟶ X) {U : X.Opens} {W : Y.Opens} (h : W ≤ a ⁻¹ᵁ U) (x : Γ(X, U)ˣ) :
    res h (pullU a U x) = pb a U W h x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
