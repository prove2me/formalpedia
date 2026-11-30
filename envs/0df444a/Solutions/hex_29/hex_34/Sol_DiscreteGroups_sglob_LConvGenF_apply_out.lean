-- Prove2me | solution 1 for DiscreteGroups.sglob.LConvGenF.apply_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:44:07.951467+00:00
-- url     : https://prove2.me/submissions/5faefd9e-48dc-4328-a30f-48c50355a923

import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_6e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WhittakerFunctionalTorusValuationBound
import Definitions.hex_f8.hex_02.Def_Development_DiscreteGroups_GlobalIrreducibility_MulMemBall
import Theorems.hex_8c.hex_89.Thm_DiscreteGroups_sglob_LConvGenF_out_eq_add
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.SplitWeil ValuativeRel
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenF
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace DiscreteGroups.sglob.LConvGenF
theorem _root_.solution {M : Type} {s t : kˣ} (g : k → M) (hg : ∀ b, ∀ h ∈ ball s, g (b + h) = g b)
    (x : ↥(ball t)) (q : Q s t) (hq : q = QuotientAddGroup.mk x) :
    g ((Quotient.out q : ↥(ball t)) : k) = g x := by
  obtain ⟨h, hh, he⟩ := out_eq_add x q hq
  rw [he, hg _ _ hh]
end DiscreteGroups.sglob.LConvGenF
