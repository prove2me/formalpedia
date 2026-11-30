-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.CData.qq_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:24:03.640053+00:00
-- url     : https://prove2.me/submissions/d303059f-9708-4201-b059-5afa7c714343

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
open Formalism.MainNotions.BridgeLemma.CData
variable (X : CData)
namespace Formalism.MainNotions.BridgeLemma.CData
theorem _root_.solution {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) : (∀ v, q0At X.I v = X.qq) ∧ X.qq ^ 2 ≤ X.I.n := by
  obtain ⟨p, q, hpq, hq⟩ := hX.1.2.1
  have h1 : ∀ v, q0At X.I v = min p q := fun v => by
    unfold q0At; rw [(hpq v).1, (hpq v).2]
  have h2 : X.qq = min p q := by
    unfold qq
    rw [show (fun v => q0At X.I v) = fun _ => min p q from funext h1]
    exact Finset.sup_const Finset.univ_nonempty _
  refine ⟨fun v => by rw [h1 v, h2], ?_⟩
  rw [h2]
  exact le_trans (Nat.pow_le_pow_left (min_le_right _ _) 2) hq
end Formalism.MainNotions.BridgeLemma.CData
