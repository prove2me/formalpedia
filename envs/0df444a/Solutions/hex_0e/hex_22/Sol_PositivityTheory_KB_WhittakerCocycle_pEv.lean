-- Prove2me | solution 1 for PositivityTheory.KB.WhittakerCocycle.pEv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:22:28.748429+00:00
-- url     : https://prove2.me/submissions/c2ef9613-5843-4cef-80bf-7327de718672

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_19.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_EvEqLc
import Theorems.hex_64.hex_87.Thm_PositivityTheory_KB_WhittakerCocycle_ev_eq_lc
import Theorems.hex_b8.hex_b9.Thm_PositivityTheory_KB_WhittakerCocycle_lc_dC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.WhittakerCocycle
namespace PositivityTheory.KB.WhittakerCocycle
theorem _root_.solution {G : Type} [Group G] {k : ℕ} (b : (Fin (k + 1) → G) → ℝ) (hb : Inv (MonoidHom.id G) b)
    (z : Chn G (k + 1)) (hz : IsCyc z) : ev (MonoidHom.id G) (dC b) 1 z = 0 := by
  rw [ev_eq_lc, lc_dC b hb, LinearMap.comp_apply]
  unfold IsCyc at hz
  rw [hz, map_zero]
end PositivityTheory.KB.WhittakerCocycle
