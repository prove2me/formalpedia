-- Prove2me | Definitions.hex_c0.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_TensorActionLieRelations
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_TensorActionLieRelations
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:17:56.77235+00:00
-- url     : https://prove2.me/theorems/c01d775e-aaa3-5e84-9419-afc1ec53892f
-- title:
--   Tensor Action Lie Relations
-- statement:
--   Definitions and structural lemmas for Tensor Action Lie Relations, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/PRVComponents/TensorActionLieRelations.lean

import Definitions.hex_22.hex_60.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_HighestWeightDifferencesNat
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_29.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_KTypeIntDomStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
section Shift
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
def endomorphismFamilyShift (F : Fin n → Fin n → Module.End ℂ V) (t : Fin n → ℝ) : Fin n → Fin n → Module.End ℂ V :=
  fun a b => F a b + (if a = b then ((t a : ℝ) : ℂ) else 0) • (1 : Module.End ℂ V)
end Shift
section Dual
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def matrixFamilyDual (G : Fin n → Fin n → Matrix ι ι ℂ) : Fin n → Fin n → Matrix ι ι ℂ := fun a b => -(G a b)ᵀ
end Dual
section Tens
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]
end Tens
end ReciprocityTheory.ChartRestriction.DS.HW


