-- Prove2me | solution 1 for GlobalTheory.BundleIsoGlue.normalise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:02:24.647293+00:00
-- url     : https://prove2.me/submissions/9fdea824-58c6-47c8-9565-44d5eb779ab2

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_ac.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EntireApplyEqOfPeriodicOfSpanReal
import Definitions.hex_b1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormKernelHorizontal
import Definitions.hex_7b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleIsomorphismLocalToGlobal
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
open GlobalTheory GlobalTheory.BundleIsoGlue
variable {g : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {τ : E → Matrix (Fin g) (Fin g) ℂ}
  {j₁ j₂ : Fl g → Pt E g → ℂ}
namespace GlobalTheory.BundleIsoGlue
theorem _root_.solution {U : Set E} {φ : Pt E g → ℂ} (h : IsBundleIso U τ (stdLat g) j₁ j₂ φ) :
    IsBundleIso U τ (stdLat g) j₁ j₂ (fun P => φ P / φ (zeroSec g P.1)) ∧
      ∀ b ∈ U, (fun P : Pt E g => φ P / φ (zeroSec g P.1)) (zeroSec g b) = 1 := by
  have hz : Set.MapsTo (fun P : Pt E g => zeroSec g P.1) (cov U g) (cov U g) :=
    fun P hP => ⟨hP.1, trivial⟩
  have hd : Differentiable ℂ (fun P : Pt E g => zeroSec g P.1) := by
    unfold zeroSec
    fun_prop
  have hd2 : DifferentiableOn ℂ (fun P : Pt E g => φ (zeroSec g P.1)) (cov U g) :=
    h.1.comp hd.differentiableOn hz
  have hd3 : DifferentiableOn ℂ (fun P : Pt E g => φ P / φ (zeroSec g P.1)) (cov U g) := by
    exact (h.1.mul (hd2.inv fun P hP => h.2.1 _ (hz hP))).congr fun P _ => by
      simp only [div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply]
  refine ⟨⟨hd3,
    fun P hP => div_ne_zero (h.2.1 P hP) (h.2.1 _ (hz hP)), fun l hl P hP => ?_⟩,
    fun b hb => div_self (h.2.1 _ ⟨hb, trivial⟩)⟩
  have e := h.2.2 l hl P hP
  change φ (transl τ l P) / φ (zeroSec g P.1) * j₁ l P = j₂ l P * (φ P / φ (zeroSec g P.1))
  rw [div_mul_eq_mul_div, e, mul_div_assoc]
end GlobalTheory.BundleIsoGlue
