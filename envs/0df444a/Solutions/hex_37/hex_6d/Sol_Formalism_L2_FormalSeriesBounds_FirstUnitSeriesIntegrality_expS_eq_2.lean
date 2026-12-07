-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.expS_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:55:10.846387+00:00
-- url     : https://prove2.me/submissions/07e6b760-7a76-43ad-a5a5-86feb31422f7

import Definitions.hex_5b.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalOfNondegenerateOfUnitSeriesIntegral
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C]
theorem solution {n dd : ℕ} (f : PS C n dd) : FB.expS C f = ex f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
