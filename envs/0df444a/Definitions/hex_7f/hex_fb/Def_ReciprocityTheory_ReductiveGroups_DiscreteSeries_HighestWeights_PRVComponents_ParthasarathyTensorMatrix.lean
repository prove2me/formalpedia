-- Prove2me | Definitions.hex_7f.hex_fb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_ParthasarathyTensorMatrix
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_ParthasarathyTensorMatrix
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:27:02.422671+00:00
-- url     : https://prove2.me/theorems/7ffb3e05-108e-52b1-b3f5-00c4e3465715
-- title:
--   Parthasarathy Tensor Matrix
-- statement:
--   Definitions and structural lemmas for Parthasarathy Tensor Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/PRVComponents/ParthasarathyTensorMatrix.lean

import Definitions.hex_c0.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_TensorActionLieRelations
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
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 Formalism.REAL
variable {n : ℕ} {ε : Fin n → Bool}
section Graph
variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P] [FiniteDimensional ℂ P]
  {M : Type*} [AddCommGroup M] [Module ℂ M]
def prodEndomorphismFamily (E : Fin n → Fin n → Module.End ℂ P) (F : Fin n → Fin n → Module.End ℂ M) :
    Fin n → Fin n → Module.End ℂ (P × M) :=
  fun a b => LinearMap.prodMap (E a b) (F a b)
end Graph
end ReciprocityTheory.ChartRestriction.DS.HW


