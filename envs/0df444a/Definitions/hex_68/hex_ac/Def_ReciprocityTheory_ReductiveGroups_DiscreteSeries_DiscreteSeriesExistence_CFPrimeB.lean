-- Prove2me | Definitions.hex_68.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeB
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeB
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T00:55:16.707251+00:00
-- url     : https://prove2.me/theorems/68ac74a4-7acc-4837-a874-726cb527846f
-- title:
--   CFPrime B
-- statement:
--   Definitions and structural lemmas for CFPrime B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/CFPrimeB.lean

import Definitions.hex_b3.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeA
import Definitions.hex_5c.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_LayerWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
def tcoef (φ : Module.Dual ℂ (Fock n)) : TensorProduct ℂ M (Fock n) →ₗ[ℂ] M :=
  (TensorProduct.rid ℂ M).toLinearMap ∘ₗ TensorProduct.map LinearMap.id φ
def zPlus (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) : Module.End ℂ M :=
  ∑ c ∈ plusIdx ε, E c c
section Vanish
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
end Vanish
end ReciprocityTheory.ChartRestriction.DS


