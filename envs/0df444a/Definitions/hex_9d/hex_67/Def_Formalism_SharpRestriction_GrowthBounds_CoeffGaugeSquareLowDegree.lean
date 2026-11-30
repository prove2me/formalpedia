-- Prove2me | Definitions.hex_9d.hex_67.Def_Formalism_SharpRestriction_GrowthBounds_CoeffGaugeSquareLowDegree
-- name    : Formalism_SharpRestriction_GrowthBounds_CoeffGaugeSquareLowDegree
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T00:00:52.158619+00:00
-- url     : https://prove2.me/theorems/9d675ebb-f522-50ab-abf3-84282ef47ae1
-- title:
--   Coeff Gauge Square Low Degree
-- statement:
--   Definitions and structural lemmas for Coeff Gauge Square Low Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffGaugeSquareLowDegree.lean

import Definitions.hex_11.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentitySelfConjOfTwo
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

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
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
namespace SelfConjCharts
open MvPowerSeries
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
def Kd (r : ℕ) (f : MvPowerSeries (Fin 2) C) : Prop := ∀ i j, j < r → coeff (ee i j) f = 0
def zdeg (e : Fin 2 × κ →₀ ℕ) : ℕ := ∑ i, e (1, i)
def rho (F : MvPowerSeries κ C) : MvPowerSeries (Fin 2 × κ) C :=
  subst (fun x : κ => (X ((0 : Fin 2), x) : MvPowerSeries (Fin 2 × κ) C)) F
def h2 (X : RawChart C d I κ) : MvPowerSeries (Fin 2 × κ) C :=
  X.h + ∑ i, MvPowerSeries.X ((1 : Fin 2), i) * rho (X.sg (Pi.single i 1))
end SelfConjCharts
open SelfConjCharts MvPowerSeries
end Formalism.L2.FormalSeriesBounds


