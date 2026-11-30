-- Prove2me | solution 1 for Formalism.BasicNotions.DGamMink.padicValNat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:47:50.169899+00:00
-- url     : https://prove2.me/submissions/92e7d29d-4550-496f-9759-a03eaabdd8e7

import Definitions.hex_d9.hex_08.Def_Formalism_LocalRingCardinality_DataMink
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_0d.hex_76.Def_Formalism_FlagUnipotentLattices_CardSubmodulesAndLinearEquivBounds
import Definitions.hex_57.hex_ac.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_MinkowskiNumberDvdFactorial
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Theorems.hex_6e.hex_2c.Thm_Formalism_BasicNotions_padicValNat_minkM
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions
open Formalism.HermitianLatticeCounting.S6 (minkowskiM minkowskiExp)
namespace Formalism.BasicNotions
namespace DGamMink
theorem _root_.solution {D : D7} (h : DGamMink D) (hD : DGamDef D) (u : D.what₂.Word) (p : ℕ) (hp : p.Prime) :
    padicValNat p (D.mem u).C.DGam =
      ∑ i ∈ Finset.range (2 * D.R.f * D.R.N D.R.m + 1), 2 * D.R.f * D.R.N D.R.m / (p ^ i * (p - 1)) := by
  rw [h.mem hD u]; exact padicValNat_minkM _ p hp
end DGamMink
end Formalism.BasicNotions
