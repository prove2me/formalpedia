-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.isotypic_stable_under_operators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:16:21.239171+00:00
-- url     : https://prove2.me/submissions/56d442c1-84ac-4e6e-8f18-83f140af0cbb

import Theorems.hex_c0.hex_6b.Thm_P2M_UpperTheory_Reformulated_B_Qf30_isotypic_stable_under_operators__671215eaa027
import Definitions.hex_b3.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorFixedMem
import Definitions.hex_3e.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsotypicStableUnderOperators
import Definitions.hex_f9.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LagrangeProjectorPreservesStable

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
omit [CharZero K]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (E : GLOps n K V) (mu : Fin n → ℤ) (a b : Fin n) {x : V} (hx : x ∈ isoSub E mu) :
    E a b x ∈ isoSub E mu := by
  first | exact P2M_UpperTheory_Reformulated_B_Qf30_isotypic_stable_under_operators__671215eaa027 .. | (apply P2M_UpperTheory_Reformulated_B_Qf30_isotypic_stable_under_operators__671215eaa027 <;> assumption) | (intros; apply P2M_UpperTheory_Reformulated_B_Qf30_isotypic_stable_under_operators__671215eaa027 <;> assumption) | (apply @P2M_UpperTheory_Reformulated_B_Qf30_isotypic_stable_under_operators__671215eaa027 <;> assumption) | (intros; apply @P2M_UpperTheory_Reformulated_B_Qf30_isotypic_stable_under_operators__671215eaa027 <;> assumption) | (apply @P2M_UpperTheory_Reformulated_B_Qf30_isotypic_stable_under_operators__671215eaa027 <;> first | assumption | infer_instance) | exact @P2M_UpperTheory_Reformulated_B_Qf30_isotypic_stable_under_operators__671215eaa027 n K V ‹_› ‹_› ‹_› E mu a b x hx | exact @P2M_UpperTheory_Reformulated_B_Qf30_isotypic_stable_under_operators__671215eaa027 n K V ‹_› ‹_› ‹_› E mu a b x | exact @P2M_UpperTheory_Reformulated_B_Qf30_isotypic_stable_under_operators__671215eaa027 n K V ‹_› ‹_› ‹_› E mu a b | exact @P2M_UpperTheory_Reformulated_B_Qf30_isotypic_stable_under_operators__671215eaa027 n K V ‹_› ‹_› ‹_› E mu a | exact @P2M_UpperTheory_Reformulated_B_Qf30_isotypic_stable_under_operators__671215eaa027 n K V ‹_› ‹_› ‹_› E mu | exact @P2M_UpperTheory_Reformulated_B_Qf30_isotypic_stable_under_operators__671215eaa027 n K V ‹_› ‹_› ‹_› E | exact @P2M_UpperTheory_Reformulated_B_Qf30_isotypic_stable_under_operators__671215eaa027 n K V ‹_› ‹_› ‹_› | exact @P2M_UpperTheory_Reformulated_B_Qf30_isotypic_stable_under_operators__671215eaa027 n K V ‹_› ‹_› | exact @P2M_UpperTheory_Reformulated_B_Qf30_isotypic_stable_under_operators__671215eaa027 n K V ‹_› | exact @P2M_UpperTheory_Reformulated_B_Qf30_isotypic_stable_under_operators__671215eaa027 n K V | exact @P2M_UpperTheory_Reformulated_B_Qf30_isotypic_stable_under_operators__671215eaa027 n K | exact @P2M_UpperTheory_Reformulated_B_Qf30_isotypic_stable_under_operators__671215eaa027 n
end Formalism.MainNotions.G.GLWeightTheory
