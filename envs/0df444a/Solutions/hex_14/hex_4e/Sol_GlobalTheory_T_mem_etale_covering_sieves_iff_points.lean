-- Prove2me | solution 1 for GlobalTheory.T.mem_etale_covering_sieves_iff_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:37:46.495892+00:00
-- url     : https://prove2.me/submissions/68540d16-b982-472c-896f-fe0119e12823

import Mathlib
import Definitions.hex_c7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleMemIffPoints
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_bb.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleMemIffPointsStatement
import Theorems.hex_82.hex_4a.Thm_GlobalTheory_etale_mem_iff_points


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (U : Scheme.{0}) (S : Sieve U), S ∈ Scheme.etaleTopology.{0} U ↔ ∀ u : U, ∃ (V : Scheme.{0}) (j : V ⟶ U) (v : V), Etale j ∧ j v = u ∧ S.arrows j := by
  first | (exact @GlobalTheory.etale_mem_iff_points) | (exact GlobalTheory.etale_mem_iff_points) | (intros; apply GlobalTheory.etale_mem_iff_points  <;> assumption)
end _root_.GlobalTheory.T
