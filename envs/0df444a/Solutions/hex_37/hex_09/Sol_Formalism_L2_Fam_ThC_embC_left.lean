-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.embC_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:17:13.13457+00:00
-- url     : https://prove2.me/submissions/28259abc-643f-43f6-ae31-9f99904bc368

import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
import Definitions.hex_7e.hex_71.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCP
import Theorems.hex_37.hex_a8.Thm_Formalism_L2_Fam_ThC_embRel_mul
import Theorems.hex_e7.hex_68.Thm_Formalism_L2_Fam_ThC_embC_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.Inhab Formalism.BasicNotions.Examples₂
variable {D : D7}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (hU : EmbU D) (hR : EmbRat D) {A B : HSp D} {ι : B.V →ₗ[D.host.E] A.V} (h : EmbCond A B ι)
    {γ : GA D B} (hγ : γ ∈ GQ B) : ∃ γ' ∈ GQ A, EmbRel A B ι γ' γ ∧ ∀ x, embC h (γ * x) = γ' * embC h x := by
  obtain ⟨γ', a, b⟩ := hR A B ι h.1 γ hγ
  exact ⟨γ', a, b, fun x => hU A B ι h.1 _ _ _ (embC_spec h _) (embRel_mul b (embC_spec h x))⟩
end Formalism.L2.Fam.ThC
