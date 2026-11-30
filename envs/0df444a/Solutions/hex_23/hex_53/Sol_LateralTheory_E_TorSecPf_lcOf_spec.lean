-- Prove2me | solution 1 for LateralTheory.E.TorSecPf.lcOf_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:59:40.321603+00:00
-- url     : https://prove2.me/submissions/1f726480-8fcd-44ea-b400-79d7c7ff91f7

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_14.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_TorSecPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf
open LateralTheory LateralTheory.E LateralTheory.E.TorSecPf
variable {q : ℕ} [NeZero q] {R : Type} [CommRing R] {δ : ZMod q → R}
namespace LateralTheory.E.TorSecPf
theorem _root_.solution (hδ : CompleteOrthogonalIdempotents δ) (p : PrimeSpectrum R) : δ (lcOf hδ p) ∉ p.asIdeal :=
  Classical.choose_spec (exists_not_mem hδ p)
end LateralTheory.E.TorSecPf
