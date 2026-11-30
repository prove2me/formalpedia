-- Prove2me | solution 1 for PositivityTheory.KB.AffineStabilizerVanishing.ev_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:24:48.013679+00:00
-- url     : https://prove2.me/submissions/bab127db-1061-4cf1-9693-bc7857140a71

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_43.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_MapPartialProd
import Theorems.hex_3c.hex_e4.Thm_PositivityTheory_KB_AffineStabilizerVanishing_ev_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
variable {G H K Y : Type} [Group G] [Group H] [Group K] [MulAction H Y]
namespace PositivityTheory.KB.AffineStabilizerVanishing
theorem _root_.solution (ρ : G →* H) {m : ℕ} (F : (Fin (m + 1) → Y) → ℝ) (y : Y) (c : ℝ) (z : Chn G m) :
    ev ρ F y (c • z) = c * ev ρ F y z := by
  rw [ev_eq, ev_eq, map_smul, smul_eq_mul]
end PositivityTheory.KB.AffineStabilizerVanishing
