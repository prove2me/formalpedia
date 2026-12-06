-- Prove2me | solution 1 for GlobalTheory.HeckeUOps.ofChar_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:44:06.669671+00:00
-- url     : https://prove2.me/submissions/4378dd47-0541-4b9e-9c4d-278bf6da1106

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_3b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhaseNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions IsDedekindDomain NumberField Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
open GlobalTheory GlobalTheory.HeckeUOps
variable {D : D7}
namespace GlobalTheory.HeckeUOps
theorem _root_.solution (N : ℕ) (χ : HChar D.host.E) (n) (hu hi hc hn hp hr) (x) :
    (ofChar N χ n hu hi hc hn hp hr).f x = χ.1 (finIdl D x) := rfl
end GlobalTheory.HeckeUOps
