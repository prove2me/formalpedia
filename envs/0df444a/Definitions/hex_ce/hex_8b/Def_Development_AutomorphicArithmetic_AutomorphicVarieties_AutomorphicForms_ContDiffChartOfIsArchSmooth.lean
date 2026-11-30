-- Prove2me | Definitions.hex_ce.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ContDiffChartOfIsArchSmooth
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ContDiffChartOfIsArchSmooth
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T22:08:23.183451+00:00
-- url     : https://prove2.me/theorems/ce8b683f-0526-4f31-9740-17cf15dc843c
-- title:
--   Cont Diff Chart Of Is Arch Smooth
-- statement:
--   Definitions and structural lemmas for Cont Diff Chart Of Is Arch Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ContDiffChartOfIsArchSmooth.lean

import Definitions.hex_d8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_SiegelHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V UpperTheory.V.Fb
open scoped ContDiff Topology
section
variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {a : ℕ}
noncomputable def toArch (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (a : ℕ) :
    TR.Lie E a →L[ℝ] ArchMatrix E a :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => matEq E a (Matrix.of X)
      map_add' := fun X Y => map_add (matEq E a) (Matrix.of X) (Matrix.of Y)
      map_smul' := fun c X => map_smul (matEq E a) c (Matrix.of X) }
end


