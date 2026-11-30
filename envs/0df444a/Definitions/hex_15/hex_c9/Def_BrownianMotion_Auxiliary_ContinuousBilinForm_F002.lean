-- Prove2me | Definitions.hex_15.hex_c9.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F002
-- name    : BrownianMotion_Auxiliary_ContinuousBilinForm_F002
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:27:56.605065+00:00
-- url     : https://prove2.me/theorems/15c944e1-6ead-5e38-bf91-d39351cb51e9
-- title:
--   BrownianMotion definitions: Continuous Bilin Form
-- statement:
--   This module preserves the definitions and supporting declarations in the Continuous Bilin Form development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L111-L113

import Definitions.hex_5f.hex_33.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F000_BM8fd8dc52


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

variable (f : ContinuousBilinForm 𝕜 E) (b : Basis n 𝕜 E)

section IsSymm

variable {f}

variable (f)

end IsSymm

section Matrix

variable [Fintype n] [DecidableEq n]

section toMatrix

/-- A continuous bilinear map on a finite dimensional space can be represented by a matrix. -/
noncomputable def toMatrix : Matrix n n 𝕜 :=
  LinearMap.BilinForm.toMatrix b f.toBilinForm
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


