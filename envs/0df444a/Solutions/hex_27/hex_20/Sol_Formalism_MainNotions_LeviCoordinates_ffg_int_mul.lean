-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.ffg_int_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:13:28.128203+00:00
-- url     : https://prove2.me/submissions/ca3c2fc8-df92-4e29-9d70-a8a7c6d9d88d

import Definitions.hex_be.hex_f5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FfHasInfChar
import Definitions.hex_fc.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FfgZeroOfInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexOrder
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
variable {n : ℕ} {ε : Fin n → Bool}
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {u v : Formalism.REAL.UJ ε → ℂ} (hu : MemLp u 2 (Formalism.REAL.muG ε)) (hv : MemLp v 2 (Formalism.REAL.muG ε)) :
    Integrable (fun g => u g * star (v g)) (Formalism.REAL.muG ε) := by
  first
  | exact hu.integrable_mul hv.star
  | exact MemLp.integrable_mul hu hv.star
  | exact hu.integrable_mul hv.star (by norm_num)
end Formalism.MainNotions.LeviCoordinates
