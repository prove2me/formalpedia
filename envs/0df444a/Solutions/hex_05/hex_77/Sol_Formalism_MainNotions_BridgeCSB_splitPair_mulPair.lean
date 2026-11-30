-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSB.splitPair_mulPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:43:38.305028+00:00
-- url     : https://prove2.me/submissions/c3915d6c-8712-402a-b53b-2c82035f4f59

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Theorems.hex_7c.hex_04.Thm_Formalism_MainNotions_BridgeCSB_hPart_mul
import Theorems.hex_0b.hex_2d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_nset_iff
import Theorems.hex_94.hex_62.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_block


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
namespace Formalism.MainNotions.BridgeCSB
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {p : Mt k r × Mt k r} (h1 : Matrix.of p.1 ∈ UWset k r z)
    (h2 : Matrix.of p.2 ∈ Nset k r) : splitP (mulP p) = p := by
  have e1 : hPart (mulP p) = p.1 := hPart_mul (uw_block h1) ((nset_iff _).1 h2).2
  unfold splitP
  rw [e1]
  refine Prod.ext rfl ?_
  show (Matrix.of (dag p.1) * (Matrix.of p.1 * Matrix.of p.2) : Matrix _ _ ℂ) = Matrix.of p.2
  rw [← Matrix.mul_assoc]
  have := dag_mul_self h1.1
  rw [show Matrix.of (dag p.1) * Matrix.of p.1 = (1 : Matrix _ _ ℂ) from this, Matrix.one_mul]
end Formalism.MainNotions.BridgeCSB
