-- Prove2me | Definitions.hex_7b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleIsomorphismLocalToGlobal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleIsomorphismLocalToGlobal
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:50:11.638404+00:00
-- url     : https://prove2.me/theorems/7be7401b-e564-4f71-af29-bc7b8f0557bb
-- title:
--   Bundle Isomorphism Local To Global
-- statement:
--   Definitions and structural lemmas for Bundle Isomorphism Local To Global, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BundleIsomorphismLocalToGlobal.lean

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_ac.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EntireApplyEqOfPeriodicOfSpanReal
import Definitions.hex_b1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormKernelHorizontal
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
namespace GlobalTheory.BundleIsoGlue
variable {g : ℕ}
def perHom (τ : Matrix (Fin g) (Fin g) ℂ) : Fl g →+ (Fin g → ℂ) where
  toFun := per τ
  map_zero' := by ext i; simp [per, Matrix.vecMul, dotProduct]
  map_add' x y := by
    ext i
    simp [per, Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
    ring
section Family
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {τ : E → Matrix (Fin g) (Fin g) ℂ}
  {j₁ j₂ : Fl g → Pt E g → ℂ}
end Family
end GlobalTheory.BundleIsoGlue


