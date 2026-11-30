-- Prove2me | solution 1 for LateralTheory.E.LCSplitPf.LCSplit_of_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:54:16.389121+00:00
-- url     : https://prove2.me/submissions/75b11328-90a5-4ed0-8939-07da03c1b744

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LCSplitPf
open LateralTheory.E.t_E1Cut
namespace LateralTheory.E.LCSplitPf
theorem _root_.solution (hF : FinEtSection) (hI : Idem) (hT : Torsor) : LCSplit := by
  intro q _ S _ hS f g hfg φ
  obtain ⟨ε, hε, hφ⟩ := hI q _ φ
  obtain ⟨C, _, _, hEt, hFin, hSurj, hsec⟩ := hT q S f g hfg φ ε hε hφ
  exact hsec (hF S C hS hSurj)
end LateralTheory.E.LCSplitPf
