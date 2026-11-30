-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjGauge.inV_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:21:36.249312+00:00
-- url     : https://prove2.me/submissions/603a5951-d76e-403b-9446-b677cd15452a

import Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
import Definitions.hex_89.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_PsOfIntS
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.SelfConjGauge
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
variable {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.SelfConjGauge
theorem _root_.solution (j : Fin 2) {ι : Type} (s : Finset ι) (f : ι → PowerSeries C) :
    inV j (∑ k ∈ s, f k) = ∑ k ∈ s, inV j (f k) := by
  unfold inV
  have hS : PowerSeries.HasSubst (MvPowerSeries.X j : MvPowerSeries (Fin 2) C) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (MvPowerSeries.constantCoeff_X j)
  rw [← PowerSeries.coe_substAlgHom hS, map_sum]
end Formalism.L2.FormalSeriesBounds.SelfConjGauge
