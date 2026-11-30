-- Prove2me | Definitions.hex_8c.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFock
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFock
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T14:59:54.680057+00:00
-- url     : https://prove2.me/theorems/8c2990b7-77a5-5c0e-82d8-959f4f23e407
-- title:
--   Low Fock
-- statement:
--   Definitions and structural lemmas for Low Fock, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/LowFock.lean

import Definitions.hex_f4.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DSymmHypsInhabited
import Definitions.hex_cf.hex_70.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockC
import Definitions.hex_2a.hex_37.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockD
import Definitions.hex_a8.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockE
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
variable {n : ℕ} {N : Type*} [AddCommGroup N] [Module ℂ N]
def sVec (ε : Fin n → Bool) : Fock n :=
  (((univ.filter fun x : Fin n × Fin n => ε x.1 = true ∧ ε x.2 = false ∧ x.2 < x.1).toList).map
    fun x => ExteriorAlgebra.ι ℂ (Pi.single x (1 : ℂ))).prod
end ReciprocityTheory.ChartRestriction.DS


