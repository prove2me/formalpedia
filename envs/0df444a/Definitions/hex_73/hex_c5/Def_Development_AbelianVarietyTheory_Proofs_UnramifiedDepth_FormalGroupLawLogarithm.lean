-- Prove2me | Definitions.hex_73.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FormalGroupLawLogarithm
-- name    : Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FormalGroupLawLogarithm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:49:38.390052+00:00
-- url     : https://prove2.me/theorems/73c53af6-bdae-432d-a9ec-8d5c25def097
-- title:
--   Formal Group Law Logarithm
-- statement:
--   Definitions and structural lemmas for Formal Group Law Logarithm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/FormalGroupLawLogarithm.lean

import Mathlib
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_fe.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_PderivSecondEvFirstPointEqZero
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
namespace GlobalTheory.LawLog
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
def twoVars (k : Type) [CommRing k] (d : ℕ) : Fin 2 × Fin d → MvPowerSeries (Fin d ⊕ Fin d) k :=
  fun q => X (if q.1 = 0 then Sum.inl q.2 else Sum.inr q.2)
def oneVar (k : Type) [CommRing k] (d : ℕ) : Fin 1 × Fin d → MvPowerSeries (Fin d) k :=
  fun q => X q.2
variable {k : Type} [CommRing k] {d : ℕ}
def sndEmb (d : ℕ) : Fin 1 × Fin d ↪ Fin d :=
  ⟨Prod.snd, fun _ _ h => Prod.ext (Subsingleton.elim _ _) h⟩
end GlobalTheory.LawLog


