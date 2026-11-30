-- Prove2me | solution 1 for LateralTheory.E.MVPf.MVSpc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:03:45.482069+00:00
-- url     : https://prove2.me/submissions/0d7473c7-8e4e-405e-8a6e-0d63a5756f90

import Definitions.hex_08.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_PullInjOfIso
import Definitions.hex_92.hex_14.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainShortExactSequenceHolds
import Definitions.hex_b4.hex_02.Def_Development_EtaleCohomology_EtaleSheaves_MVSpcPf
import Theorems.hex_ff.hex_de.Thm_LateralTheory_E_MVSpcPf_chase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.E.MVSpcPf
namespace LateralTheory.E.MVPf
theorem _root_.solution (hS : Ses) : LateralTheory.E.MVPf.MVSpc := by
  intro _ R _ F U V E f g hc n hd x hxf hxg
  obtain ⟨w, hw⟩ := hS R f g hc
  have hI : ∀ k, Injective ((res R F).X k) := fun k => by unfold res; infer_instance
  exact chase hI _ _ _ _ w hw n hd x hxf hxg
end LateralTheory.E.MVPf
