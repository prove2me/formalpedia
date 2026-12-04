-- Prove2me | solution 1 for Formalism.L2.KerInert.Ent.geP_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:16:50.189653+00:00
-- url     : https://prove2.me/submissions/89d2dada-3662-4dc8-b438-8624b07d6ef0

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_55.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RestEntOf
import Definitions.hex_ce.hex_1c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AdmissibleThirdOfSecondEleventh

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.L2.PairingIndexBounds.PowerSeriesNecessity Finset
attribute [local instance] Formalism.L2.G.Pend.wittFractionAlgebraCp
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Ent
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.Ent
theorem _root_.solution {τ : Type} {a b : MvPolynomial τ ℂ_[p]} (ha : GeP a) (hb : GeP b) : GeP (a * b) := by
  classical
  intro n
  rw [MvPolynomial.coeff_mul]
  exact Subring.sum_mem _ fun xy _ => Subring.mul_mem _ (ha _) (hb _)
end Formalism.L2.KerInert.Ent
