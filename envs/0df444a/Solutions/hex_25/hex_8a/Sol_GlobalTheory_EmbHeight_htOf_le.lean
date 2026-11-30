-- Prove2me | solution 1 for GlobalTheory.EmbHeight.htOf_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:20:02.868887+00:00
-- url     : https://prove2.me/submissions/9c2ac1c3-bc41-4a70-8c59-cc77e6b2610e

import Mathlib
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_02.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAdelicHeightOrthogonalEmbeddingLePow
import Theorems.hex_b0.hex_0b.Thm_GlobalTheory_AdelicU_inv_le_htOf
import Theorems.hex_3d.hex_ac.Thm_GlobalTheory_AdelicU_le_htOf
import Theorems.hex_90.hex_f1.Thm_GlobalTheory_AdelicU_one_le_htOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.EmbHeight
open scoped NNReal TensorProduct
open NumberField IsDedekindDomain GlobalTheory.AdelicU Formalism.UG
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
namespace GlobalTheory.EmbHeight
theorem _root_.solution {R : Type} [CommRing R] {N₁ : Matrix m m R → ℝ≥0} {N : Matrix n n R → ℝ≥0}
    {f : Matrix m m R → Matrix n n R} {c : ℝ≥0} (hc : 1 ≤ c)
    (hN : ∀ (x : Matrix m m R) (h : ℝ≥0), 1 ≤ h → N₁ x ≤ h → N (f x) ≤ c * h)
    (X : GL n R) (x : GL m R) (h1 : (X : Matrix n n R) = f x)
    (h2 : ((X⁻¹ : GL n R) : Matrix n n R) = f (x⁻¹ : GL m R)) : htOf N X ≤ c * htOf N₁ x := by
  have hx1 : 1 ≤ htOf N₁ x := one_le_htOf N₁ x
  have hc1 : 1 ≤ c * htOf N₁ x := one_le_mul_of_one_le_of_one_le hc hx1
  show max 1 (max (N (X : Matrix n n R)) (N ((X⁻¹ : GL n R) : Matrix n n R))) ≤ c * htOf N₁ x
  refine max_le hc1 (max_le ?_ ?_)
  · rw [h1]
    exact hN _ _ hx1 (le_htOf N₁ x)
  · rw [h2]
    exact hN _ _ hx1 (inv_le_htOf N₁ x)
end GlobalTheory.EmbHeight
