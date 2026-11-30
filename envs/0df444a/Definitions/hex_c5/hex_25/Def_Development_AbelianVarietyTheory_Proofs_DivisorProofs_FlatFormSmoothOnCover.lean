-- Prove2me | Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:21:52.22915+00:00
-- url     : https://prove2.me/theorems/c525f046-b5c1-56c4-a467-57ee0d782f18
-- title:
--   Flat Form Smooth On Cover
-- statement:
--   Definitions and structural lemmas for Flat Form Smooth On Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormSmoothOnCover.lean

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
namespace GlobalTheory.FlatSmooth
theorem symp_apply {g : ℕ} (v : Fin 2 → Fl g) : symp g v = riem (v 0) (v 1) := rfl
def quadL (g : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (F →L[ℝ] Fl g) →ₗ[ℝ] ((F →L[ℝ] Fl g) →L[ℝ] (F [⋀^Fin 2]→L[ℝ] ℝ)) where
  toFun L := (symp g).fderivCompContinuousLinearMap L
  map_add' L L' := by
    ext dL v
    simp [Fin.sum_univ_two, symp_apply, riem, Function.update_apply, ← Finset.sum_add_distrib]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  map_smul' c L := by
    ext dL v
    simp [Fin.sum_univ_two, symp_apply, riem, Function.update_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
def quadCL (g : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    (F →L[ℝ] Fl g) →L[ℝ] ((F →L[ℝ] Fl g) →L[ℝ] (F [⋀^Fin 2]→L[ℝ] ℝ)) :=
  LinearMap.toContinuousLinearMap (quadL g F)
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
end GlobalTheory.FlatSmooth


