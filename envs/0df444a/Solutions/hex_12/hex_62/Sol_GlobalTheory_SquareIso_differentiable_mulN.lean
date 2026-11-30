-- Prove2me | solution 1 for GlobalTheory.SquareIso.differentiable_mulN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:45:51.049556+00:00
-- url     : https://prove2.me/submissions/2627ef28-dcbe-4968-823f-63f432d6044f

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_08.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleIsomorphismLocalToGlobalStatement
import Definitions.hex_d6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationLocalFactorSystemStatement
import Definitions.hex_33.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareIsomorphism
import Theorems.hex_1a.hex_0f.Thm_GlobalTheory_FlatKernel_flatL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FlatKernel.flatL_apply



set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SquareIso
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.SquareIso
theorem _root_.solution (n : ℤ) : Differentiable ℂ (mulN (E := E) (g := g) n) := by
  have : mulN (E := E) (g := g) n = fun P => (P.1, (n : ℂ) • P.2) := by
    funext P; simp [mulN, Int.cast_smul_eq_zsmul]
  rw [this]
  fun_prop
end GlobalTheory.SquareIso
