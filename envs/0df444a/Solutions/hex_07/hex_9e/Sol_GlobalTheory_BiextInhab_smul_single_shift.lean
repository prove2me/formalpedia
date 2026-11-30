-- Prove2me | solution 1 for GlobalTheory.BiextInhab.smul_single_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:55:07.011134+00:00
-- url     : https://prove2.me/submissions/13768fcb-57e9-4ab8-92dc-e94060cfbeda

import Mathlib
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_b1.hex_12.Def_Formalism_LocalRingCardinality_DataJet
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BiextInhab
open MvPowerSeries Formalism.FG.SolveVAux
variable {K : Type} [Field K] {l d : ℕ}
namespace GlobalTheory.BiextInhab
theorem _root_.solution (j : ZMod d) (e : ℕ) :
    (l ^ 2) • (Finsupp.single (j - 2 - ((2 * e : ℕ) : ZMod d)) (l ^ (2 * e)) : ZMod d →₀ ℕ)
      = Finsupp.single (j - ((2 * (e + 1) : ℕ) : ZMod d)) (l ^ (2 * (e + 1))) := by
  rw [Finsupp.smul_single, smul_eq_mul, ← pow_add]
  congr 1
  · push_cast
    ring
  · congr 1
    ring
end GlobalTheory.BiextInhab
