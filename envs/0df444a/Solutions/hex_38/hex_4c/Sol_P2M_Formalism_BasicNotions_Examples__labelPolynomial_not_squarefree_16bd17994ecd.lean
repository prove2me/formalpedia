-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__labelPolynomial_not_squarefree_16bd17994ecd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:33:45.876948+00:00
-- url     : https://prove2.me/submissions/26795c19-5cc5-4dc6-9fee-77795332334d

import Definitions.hex_b1.hex_12.Def_Formalism_LocalRingCardinality_DataJet
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_7c.hex_a7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitsPowSurjective
import Definitions.hex_92.hex_ae.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsTameGen
import Definitions.hex_2c.hex_2c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleNewtypesIdempotentZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.BasicNotions NumberField IsDedekindDomain Polynomial
attribute [local instance] Classical.propDecidable
variable (r g : ℕ)
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution [Fact g.Prime] (hr : 2 ≤ r) : ¬ Squarefree (lab0 r g) := fun h =>
  not_isUnit_X_add_C (1 : ZMod g) (h _ (by rw [← pow_two]; exact pow_dvd_pow _ hr))
end Formalism.BasicNotions.Examples₂
