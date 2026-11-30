-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.PurPf.bij_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:37:44.826212+00:00
-- url     : https://prove2.me/submissions/adc6055d-c14b-4145-aa3e-61ed2a38c6ca

import Definitions.hex_d7.hex_86.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGysinPf
import Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity
open LateralTheory.CohomologicalPurity.PurPf
namespace LateralTheory.CohomologicalPurity.PurPf
theorem _root_.solution {A B C : Type*} [AddZeroClass A] [AddZeroClass B] [AddZeroClass C] {f : B →+ C} {g : A →+ B}
    (hf : Function.Bijective f) (hg : Function.Bijective g) : Function.Bijective (f.comp g) := by
  rw [AddMonoidHom.coe_comp]; exact hf.comp hg
end LateralTheory.CohomologicalPurity.PurPf
