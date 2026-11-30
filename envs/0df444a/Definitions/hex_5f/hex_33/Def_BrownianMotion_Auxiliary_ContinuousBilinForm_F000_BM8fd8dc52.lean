-- Prove2me | Definitions.hex_5f.hex_33.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F000_BM8fd8dc52
-- name    : BrownianMotion_Auxiliary_ContinuousBilinForm_F000_BM8fd8dc52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:14:19.451024+00:00
-- url     : https://prove2.me/theorems/5f33f3b3-28f3-4c87-bf4b-5b726775a80f
-- title:
--   BrownianMotion definitions: Continuous Bilin Form
-- statement:
--   This module preserves the definitions and supporting declarations in the Continuous Bilin Form development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L24-L34

import Definitions.hex_d2.hex_11.Def_BrownianMotion_Auxiliary_LinearAlgebra_F000_BM8fd8dc52
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.SesquilinearForm.Star


/-!
# Continuous bilinear forms
-/

@[expose] public section

open Module
open scoped Matrix

namespace ContinuousBilinForm

variable {𝕜 E n : Type*} [NormedAddCommGroup E]

section RCLike

variable [RCLike 𝕜] [NormedSpace 𝕜 E]

variable (𝕜 E) in
/- The type of continuous bilinear forms. -/
abbrev _root_.ContinuousBilinForm := E →L[𝕜] E →L[𝕜] 𝕜
variable (f : ContinuousBilinForm 𝕜 E) (b : Basis n 𝕜 E)

/-- The underlying bilinear form of a continuous bilinear form -/
def toBilinForm : LinearMap.BilinForm 𝕜 E where
  toFun x := f x
  map_add' x y := by simp
  map_smul' m x := by simp
section IsSymm

variable {f}

variable (f)

end IsSymm

section Matrix

variable [Fintype n] [DecidableEq n]

section toMatrix

end toMatrix

section ofMatrix

variable (M : Matrix n n 𝕜) (b : Basis n 𝕜 E)

end ofMatrix

end Matrix

section IsPos

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ContinuousBilinForm ℝ E)
    (b : Basis n ℝ E)

variable [Fintype n] [DecidableEq n]

end Real

end IsPos

end RCLike

section Real

section NormedSpace

variable [NormedSpace ℝ E] (f : ContinuousBilinForm ℝ E) (b : Basis n ℝ E)

section IsPosSemidef

variable {f}

variable (f)

variable {f} [Fintype n] [DecidableEq n]

end IsPosSemidef

end NormedSpace

section InnerProductSpace

variable [InnerProductSpace ℝ E]

open scoped InnerProductSpace

variable [Fintype n] [DecidableEq n] (b : OrthonormalBasis n ℝ E)

end InnerProductSpace

end Real

section Diagonal

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]

section RCLike

variable [RCLike 𝕜] [∀ i, NormedSpace 𝕜 (E i)]
    (L : (i : ι) → ContinuousBilinForm 𝕜 (StrongDual 𝕜 (E i)))

end RCLike

section Real

variable [∀ i, NormedSpace ℝ (E i)] {L : (i : ι) → ContinuousBilinForm ℝ (StrongDual ℝ (E i))}

end Real

end Diagonal

end ContinuousBilinForm


