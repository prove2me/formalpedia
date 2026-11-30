-- Prove2me | Definitions.hex_49.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StBoundedInverseCompact
-- name    : GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StBoundedInverseCompact
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-25T02:36:34.107545+00:00
-- url     : https://prove2.me/theorems/49ed9ce7-605c-5f1b-9cc3-868dbb5e9334
-- title:
--   St Bounded Inverse Compact
-- statement:
--   Definitions and structural lemmas for St Bounded Inverse Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/StBoundedInverseCompact.lean

import Mathlib
import Definitions.hex_21.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_SecondCountableTopologyArchUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField GroundTheory.Automorphic Module Matrix Topology MeasureTheory
open scoped Pointwise ComplexOrder ENNReal
noncomputable section
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
def BoundedInverseCompact.Statement (h : HermitianForm F E W) (v : Basis ι E W) : Prop :=
  ∀ (M : Majorant h v) (n : ℕ) (e : Fin n → W), Submodule.span E (Set.range e) = ⊤ → ∀ C : ℝ,
    IsCompact {g : archUnitary h v | ∀ a, M.len (invApply g (vecAt v (e a))) ≤ C}
end
end GroundTheory.Heights₂.Heights.FiniteCovolume


