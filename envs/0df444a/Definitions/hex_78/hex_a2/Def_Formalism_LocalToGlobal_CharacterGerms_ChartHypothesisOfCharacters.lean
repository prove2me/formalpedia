-- Prove2me | Definitions.hex_78.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_ChartHypothesisOfCharacters
-- name    : Formalism_LocalToGlobal_CharacterGerms_ChartHypothesisOfCharacters
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T08:09:17.506056+00:00
-- url     : https://prove2.me/theorems/78a2bc5e-6d45-5898-835f-b04e0f6e00ec
-- title:
--   Chart Hypothesis Of Characters
-- statement:
--   Definitions and structural lemmas for Chart Hypothesis Of Characters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ChartHypothesisOfCharacters.lean

import Definitions.hex_15.hex_1e.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantCoeffPderivUncurry
import Definitions.hex_21.hex_d3.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSingleSubstOfLowDegree
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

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
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace ChG
open VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ}
  {I : Fin 2 → Type} [∀ g, Fintype (I g)]
def lin {Y : FBChart C V O dd} (p : PairData Y d I) (g : Fin 2) (i : Fin dd) : MvPowerSeries (I g) C :=
  ∑ c', p.u g c' i • (MvPowerSeries.X c' : MvPowerSeries (I g) C)
end ChG
section Chart
open Formalism.L2.Pj NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)]
end Chart
end Formalism.L2.FormalSeriesBounds


