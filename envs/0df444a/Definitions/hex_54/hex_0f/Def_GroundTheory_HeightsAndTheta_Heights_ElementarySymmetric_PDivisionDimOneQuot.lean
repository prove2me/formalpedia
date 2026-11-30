-- Prove2me | Definitions.hex_54.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOneQuot
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOneQuot
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:46:41.065367+00:00
-- url     : https://prove2.me/theorems/540f949d-1389-5b95-b7ca-a7249eddf70d
-- title:
--   PDivision Dim One Quot
-- statement:
--   Definitions and structural lemmas for PDivision Dim One Quot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean

import Mathlib
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.EffectiveHS
open Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
namespace DivisionDimOneQuot
abbrev coordFin1 : (Fin 1 → ℂ) ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
variable {U : Type} [TopologicalSpace U]
variable {X : EmbDatum 1} (Z : ZeroDatum X)
open scoped Classical in

def quot (X : EmbDatum 1) (s F : Fin X.A.n → X.U → ℂ) (m : ℕ) (j : Fin X.A.n) (x : X.U) : ℂ :=
  if x ∈ (X.A.chart j).source ∧ s j x = 0 then
    limUnder (𝓝[≠] x) (fun y => F j y / s j y ^ m)
  else F j x / s j x ^ m
def locQ (X : EmbDatum 1) (Q : ℂ → ℂ) (j c : Fin X.A.n) (x : X.U) : ℂ :=
  jac X.A j c x * X.L₂.g j c x * X.L.g j c x ^ (1 + 1) * Q (coordFin1 (X.A.chart c x))
end DivisionDimOneQuot
end
end GroundTheory.Heights₂.Heights.EffectiveHS


