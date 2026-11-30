-- Prove2me | Definitions.hex_b8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapFlatDerivative
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapFlatDerivative
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:20:27.267803+00:00
-- url     : https://prove2.me/theorems/b83a7e58-8097-49b6-93c1-ae130a63e9a6
-- title:
--   Period Map Flat Derivative
-- statement:
--   Definitions and structural lemmas for Period Map Flat Derivative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodMapFlatDerivative.lean

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
namespace GlobalTheory.FlatVert
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
noncomputable def flatLin (τ : Matrix (Fin g) (Fin g) ℂ) : (Fin g → ℂ) →ₗ[ℝ] Fl g where
  toFun := flatOf τ
  map_add' z w := by
    have him : (fun i => ((z + w) i).im) = (fun i => (z i).im) + fun i => (w i).im := by
      ext; simp
    have hre : (fun i => ((z + w) i).re) = (fun i => (z i).re) + fun i => (w i).re := by
      ext; simp
    simp only [flatOf, him, hre, Matrix.add_vecMul]
    funext k
    rcases k with i | i <;> simp <;> ring
  map_smul' c z := by
    have him : (fun i => ((c • z) i).im) = c • fun i => (z i).im := by
      ext; simp
    have hre : (fun i => ((c • z) i).re) = c • fun i => (z i).re := by
      ext; simp
    simp only [flatOf, him, hre, Matrix.smul_vecMul, RingHom.id_apply]
    funext k
    rcases k with i | i <;> simp <;> ring
end GlobalTheory.FlatVert


