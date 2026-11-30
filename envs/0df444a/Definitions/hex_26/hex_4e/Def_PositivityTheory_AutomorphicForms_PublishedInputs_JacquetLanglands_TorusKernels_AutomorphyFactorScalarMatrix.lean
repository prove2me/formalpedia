-- Prove2me | Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:23:59.20309+00:00
-- url     : https://prove2.me/theorems/264eb4e1-6bc7-45dc-bd78-2110747a4d23
-- title:
--   Automorphy Factor Scalar Matrix
-- statement:
--   Definitions and structural lemmas for Automorphy Factor Scalar Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/AutomorphyFactorScalarMatrix.lean

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate
namespace UpperTheory.Esk.KernelLevelTransform
open UpperTheory.Esk Classical
set_option linter.unusedSectionVars false
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
def tm (k : I → ℕ) (ω : D.Om) (w : X I) (p : X I × Gf) (g : GL (Fin 2) F) : ℂ :=
  D.ee ((D.rep ω)⁻¹ * (D.j g)⁻¹ * p.2) * (qq k p.1 (D.act g w) * D.J k g w)
def cst (k : I → ℕ) : ℝ := ∏ v, ((k v : ℝ) - 1) / (4 * Real.pi)
end UpperTheory.Esk.KernelLevelTransform
namespace UpperTheory.Esk.KernelLevelTransform
open UpperTheory.Esk
end UpperTheory.Esk.KernelLevelTransform


