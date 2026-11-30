-- Prove2me | Definitions.hex_cd.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NShear
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NShear
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:23:50.716048+00:00
-- url     : https://prove2.me/theorems/cd25fd3a-7932-4098-9293-fba598da6f50
-- title:
--   NShear
-- statement:
--   Definitions and structural lemmas for NShear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NShear.lean

import Definitions.hex_3e.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
import Definitions.hex_b6.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerShearHaar_MeasurePreservingOfCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants MeasureTheory
noncomputable section
namespace WlocSk.NB
variable {k r : ℕ}
def rk : CI k r → ℕ
  | Sum.inl p => r - p.1.1.val
  | Sum.inr (Sum.inl q) => r - q.1.val
  | Sum.inr (Sum.inr _) => r + 1
def dlt (m₀ : Mx k r) (x : CI k r → ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  (cF x)ᴴ * ((bF m₀)ᴴ * (bB m₀ * cE x + bC m₀ * cF x))
def shG (m₀ : Mx k r) (x : CI k r → ℂ) : CI k r → ℂ
  | Sum.inl p => ∑ c, if p.1.1 < c then bA m₀ p.1.1 c * cA x c p.1.2 else 0
  | Sum.inr (Sum.inl q) => (∑ c, if q.1 < c then bA m₀ q.1 c * cB x c q.2 else 0) + bB m₀ q.1 q.2
  | Sum.inr (Sum.inr p) => (dlt m₀ x p.1.1 p.1.2 - star (dlt m₀ x p.1.2 p.1.1)) / 2
def shH (m₀ : Mx k r) (x : CI k r → ℂ) : Fin r → ℝ := fun a => (dlt m₀ x a a).im
end WlocSk.NB


