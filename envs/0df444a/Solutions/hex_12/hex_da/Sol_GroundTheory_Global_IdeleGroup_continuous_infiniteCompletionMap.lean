-- Prove2me | solution 1 for GroundTheory.Global.IdeleGroup.continuous_infiniteCompletionMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:48:13.020971+00:00
-- url     : https://prove2.me/submissions/4680f1a1-7f10-4148-9ea4-3483397239b6

import Mathlib
import Definitions.hex_2b.hex_0b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleHerbrand_Product
import Definitions.hex_cc.hex_8b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Decomposition
import Definitions.hex_73.hex_a8.Def_GroundTheory_GlobalFields_IdeleGroups_LocalHerbrandInfinite
import Definitions.hex_a2.hex_98.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleHerbrand_Places

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum GroundTheory.GroupCoh
  AdeleBaseChange SemiLocal
open scoped Pointwise NumberField.LiesOver
noncomputable section
open GroundTheory.Global.IdeleGroup
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
namespace GroundTheory.Global.IdeleGroup
theorem _root_.solution {M M' : Type*} [Field M] [NumberField M] [Field M']
    [NumberField M'] (τ : M ≃+* M') (w' : InfinitePlace M') :
    Continuous (infiniteCompletionMap τ w') := by
  let _ : Algebra M M' := (τ : M →+* M').toAlgebra
  exact NumberField.LiesOver.continuous_completionMap
end GroundTheory.Global.IdeleGroup
