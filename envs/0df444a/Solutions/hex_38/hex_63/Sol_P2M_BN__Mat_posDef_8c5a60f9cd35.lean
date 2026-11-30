-- Prove2me | solution 1 for P2M_BN__Mat_posDef_8c5a60f9cd35
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:06:02.563928+00:00
-- url     : https://prove2.me/submissions/3e208b48-24cb-466b-b132-9888eb604707

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Theorems.hex_41.hex_5b.Thm_BN_posSemidef_vecMulVec_self_fin3
import Theorems.hex_f8.hex_12.Thm_P2M_BN___posDef_f3830e1e55b4

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) :
    (𝒦Mat t q γ).PosDef := by
  unfold 𝒦Mat
  refine PosDef.add_posSemidef (𝒜_posDef t q hq) ?_
  exact PosSemidef.smul (posSemidef_vecMulVec_self_fin3 _) (div_nonneg zero_le_one hγ.le)
end BN
